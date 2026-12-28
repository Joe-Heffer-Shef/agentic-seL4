(*
 * What the C monitor and seL4 can carry out of what the model allows. Agentic_Refinement.thy
 * and the proofs about the C code (proofs/refinement/) both use it.
 *)

theory Agentic_Limits
  imports Agentic_Flow_Bridge Agentic_Authority
begin

text \<open>The events that are requests to the monitor. Agents and tool servers cause the others.\<close>

definition by_monitor :: "sys_event \<Rightarrow> bool" where
  "by_monitor e \<equiv> case e of Ask _ \<Rightarrow> True | Go _ \<Rightarrow> False | Serve _ _ \<Rightarrow> False"

section \<open>What seL4 can carry out\<close>

text \<open>
  The model has no limits and lets a domain copy a capability. The C monitor and seL4 have
  limits and no copies, so a step has to match only if it fits. The limits are:
  the domains that exist, the objects that boot has prepared for each, the labels that have
  a bit, the slots of one domain, the largest badge, and how many endpoint capabilities
  can be live at once.
\<close>

record limits =
  l_doms   :: "pd_id set"
  l_reach  :: "pd_id \<Rightarrow> obj_id set"
  l_labels :: label
  l_slots  :: nat
  l_badge  :: nat
  l_pool   :: nat

definition badged :: "sys \<Rightarrow> slot set" where
  "badged s \<equiv> {(p, k). \<exists>c. y_caps s p k = Some c \<and> k_badge c \<noteq> None}"

definition has_room :: "limits \<Rightarrow> sys \<Rightarrow> pd_id \<Rightarrow> obj_id \<Rightarrow> bool" where
  "has_room m s p x \<equiv> p \<in> l_doms m \<and> x \<in> l_reach m p \<and> y_next s p \<le> l_slots m"

text \<open>The hardware has no mapping that allows writing and not reading.\<close>

definition mappable :: "right set \<Rightarrow> bool" where
  "mappable R \<equiv> Write \<in> R \<longrightarrow> Read \<in> R"

text \<open>
  No request issues Grant, so passing a capability on is always refused. An attempt to copy
  is refused on seL4. In the model that is a copy with no rights, so only other copies are
  left out here.
\<close>

fun fits :: "config \<Rightarrow> limits \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event \<Rightarrow> sys \<Rightarrow> bool" where
  "fits g m prog (Ask (SGrant p x R)) s \<longleftrightarrow> has_room m s p x \<and> Grant \<notin> R \<and> mappable R"
| "fits g m prog (Ask (SMint p x R b)) s \<longleftrightarrow> has_room m s p x \<and> Grant \<notin> R \<and> Read \<notin> R \<and>
     b \<le> l_badge m \<and> card (badged s) < l_pool m"
| "fits g m prog (Ask (SDeclassify p x b)) s \<longleftrightarrow> has_room m s p x \<and>
     b \<le> l_badge m \<and> card (badged s) < l_pool m"
| "fits g m prog (Ask (SNarrow k R)) s \<longleftrightarrow>
     (\<forall>c. kcap_at s k = Some c \<and> is_mem g (k_obj c) \<longrightarrow> mappable R)"
| "fits g m prog (Ask (STaint p l)) s \<longleftrightarrow> p \<in> l_doms m \<and> l \<subseteq> l_labels m"
| "fits g m prog (Ask (SRevoke k)) s \<longleftrightarrow> True"
| "fits g m prog (Serve x server) s \<longleftrightarrow> True"
| "fits g m prog (Go p) s \<longleftrightarrow>
     (\<forall>k R. prog p (y_seen s p) (y_taint s p) (y_caps s p) = DCopy k R \<longrightarrow> R = {})"

fun run_fits :: "config \<Rightarrow> limits \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event list \<Rightarrow> sys \<Rightarrow> bool" where
  "run_fits g m prog [] s \<longleftrightarrow> True"
| "run_fits g m prog (e # es) s \<longleftrightarrow> fits g m prog e s \<and> run_fits g m prog es (ystep g prog e s)"

text \<open>
  Whether a run fits does not depend on any data, because an agent on seL4 has no way to copy a
  capability. So it is enough to ask it of one run.
\<close>

lemma fits_plain: "fits g m prog (Ask r) s \<Longrightarrow> plain_request r"
  by (cases r) (simp_all add: plain_request_def)

lemma fits_same:
  assumes "same_auth s t" "never_copies prog" "fits g m prog e s"
  shows "fits g m prog e t"
proof (cases e)
  case (Ask r)
  have "badged s = badged t" "has_room m s = has_room m t"
    using assms(1) by (simp_all add: badged_def has_room_def same_auth_def fun_eq_iff)
  then show ?thesis using assms(3) same_auth_reads(5)[OF assms(1)] unfolding Ask by (cases r) simp_all
next
  case (Go p)
  then show ?thesis using assms(2) by (simp add: never_copies_def)
qed simp

lemma run_fits_same:
  assumes "same_auth s t" "plain g s" "plain g t" "never_copies prog" "run_fits g m prog es s"
  shows "run_fits g m prog es t"
  using assms
proof (induction es arbitrary: s t)
  case (Cons e es)
  have e: "fits g m prog e s" using Cons.prems(5) by simp
  have "plain g (ystep g prog e u)" if "plain g u" for u
    by (rule plain_step[OF that Cons.prems(4)]) (use e fits_plain in blast)
  then show ?case
    using Cons.IH[OF same_auth_step[OF Cons.prems(1-4)]] Cons.prems fits_same[OF Cons.prems(1,4) e] by simp
qed simp

lemma run_fits_requests: "run_fits g m prog es s \<Longrightarrow> Ask r \<in> set es \<Longrightarrow> plain_request r"
  by (induction es arbitrary: s) (auto dest: fits_plain)

end
