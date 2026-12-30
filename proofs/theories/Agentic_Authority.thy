(*
 * What the domains hold does not depend on any data.
 *
 * On seL4 a domain cannot copy a capability, and no request gives out the right to pass one on.
 * What each domain holds then follows from the supervisor's requests alone. THM-11 uses this: if
 * one run of the monitor stays within its limits, so does any run with other secrets.
 *)

theory Agentic_Authority
  imports Agentic_Flow_System
begin

definition same_auth :: "sys \<Rightarrow> sys \<Rightarrow> bool" where
  "same_auth s t \<equiv> y_taint s = y_taint t \<and> y_caps s = y_caps t \<and> y_next s = y_next t \<and> y_badges s = y_badges t"

lemma same_auth_refl [simp]: "same_auth s s"
  by (simp add: same_auth_def)

lemma same_auth_sym: "same_auth s t \<Longrightarrow> same_auth t s"
  by (simp add: same_auth_def)

lemma same_auth_trans: "same_auth s t \<Longrightarrow> same_auth t u \<Longrightarrow> same_auth s u"
  by (simp add: same_auth_def)

section \<open>A request looks at nothing but what is held\<close>

lemma same_auth_reads:
  assumes "same_auth s t"
  shows "client g s = client g t" "holds s = holds t" "unsafe g s = unsafe g t"
    "holds_selected g s = holds_selected g t" "kcap_at s = kcap_at t"
  using assms by (simp_all add: same_auth_def client_def holds_def unsafe_def holds_selected_def kcap_at_def fun_eq_iff)

lemma same_auth_settle: "same_auth s t \<Longrightarrow> same_auth (settle g s0 s) (settle g t0 t)"
  by (simp add: same_auth_def)

lemma same_auth_raise: "same_auth s t \<Longrightarrow> same_auth (raise g p l s) (raise g p l t)"
  by (simp add: raise_def same_auth_def)

lemma same_auth_add: "same_auth s t \<Longrightarrow> same_auth (add_kcap p c s) (add_kcap p c t)"
  by (simp add: add_kcap_def same_auth_def)

lemma same_auth_changes:
  assumes "same_auth s t"
  shows "same_auth (take_back g x p s) (take_back g x p t)" "same_auth (use_kbadge x b s) (use_kbadge x b t)"
    "same_auth (drop_below k s) (drop_below k t)" "same_auth (set_kcap k c s) (set_kcap k c t)"
  using assms by (simp_all add: take_back_def use_kbadge_def drop_below_def set_kcap_def same_auth_def)

lemma same_auth_leave:
  assumes "same_auth s s'" "same_auth t t'"
  shows "same_auth (leave g s t) (leave g s' t')"
proof -
  have "unserved g s t = unserved g s' t'"
    using same_auth_reads(1)[OF assms(1)] same_auth_reads(1)[OF assms(2)]
    by (simp add: unserved_def lost_server_def fun_eq_iff)
  then have "same_auth (strip g s t) (strip g s' t')" using assms(2) by (simp add: strip_def same_auth_def)
  then show ?thesis unfolding leave_def by (rule same_auth_settle)
qed

lemma same_auth_sup:
  assumes "same_auth s t"
  shows "same_auth (sup_step g r s) (sup_step g r t)"
proof -
  note same = same_auth_reads[OF assms]
  have badges: "y_badges s = y_badges t" using assms by (simp add: same_auth_def)
  have "same_auth (sup_raw g r s) (sup_raw g r t)"
  proof (cases r)
    case (SGrant p x R)
    have issue: "same_auth (issue_kcap g p c u) (issue_kcap g p c v)" if "same_auth u v" for c u v
      using that by (simp add: issue_kcap_def same_auth_add same_auth_raise)
    let ?u = "\<lambda>s. if g_kind g x = Some Buffer \<and> R \<inter> {Read, Write} \<noteq> {} \<and> g_server g x \<noteq> Some p
      then take_back g x p s else s"
    have u: "same_auth (?u s) (?u t)" using assms same_auth_changes(1)[OF assms] by (simp only: split: if_split) blast
    show ?thesis unfolding SGrant sup_raw.simps Let_def same_auth_reads(3)[OF u]
      using assms issue[OF u] u by (simp split del: if_split) (simp split: if_split)
  next
    case (SMint p x R b)
    have "same_auth (mint_kcap g p c u) (mint_kcap g p c v)" if "same_auth u v" for c u v
      using that by (simp add: mint_kcap_def same_auth_add same_auth_raise)
    then show ?thesis unfolding SMint sup_raw.simps using assms by (simp add: same badges same_auth_changes(2))
  next
    case (SDeclassify p x b)
    then show ?thesis using assms by (simp add: same badges same_auth_changes(2) same_auth_add)
  next
    case (SNarrow k R)
    then show ?thesis using assms
      by (simp add: same same_auth_settle same_auth_changes(3,4) split: option.split)
  next
    case (SRevoke k)
    then show ?thesis using assms
      by (simp add: same same_auth_settle same_auth_changes(3,4) split: option.split)
  next
    case (STaint p l)
    then show ?thesis using assms by (simp add: same_auth_raise)
  qed
  then show ?thesis unfolding sup_step_def by (rule same_auth_leave[OF assms])
qed

section \<open>Domains and tool servers change nothing that is held\<close>

text \<open>
  Whoever can read memory or call a tool already carries its label, so using a capability taints
  nobody. Nobody has the right to pass one on.
\<close>

definition labelled :: "config \<Rightarrow> sys \<Rightarrow> bool" where
  "labelled g s \<equiv> \<forall>p k c. y_caps s p k = Some c \<longrightarrow> Grant \<notin> k_rights c \<and>
     (Read \<in> k_rights c \<and> is_mem g (k_obj c) \<longrightarrow> g_label g (k_obj c) \<subseteq> y_taint s p)"

definition plain :: "config \<Rightarrow> sys \<Rightarrow> bool" where
  "plain g s \<equiv> labelled g s \<and> (\<forall>L. callers_ok g L s)"

lemma labelledD:
  assumes "labelled g s" "y_caps s p k = Some c"
  shows "Grant \<notin> k_rights c" "Read \<in> k_rights c \<Longrightarrow> is_mem g (k_obj c) \<Longrightarrow> g_label g (k_obj c) \<subseteq> y_taint s p"
  using assms unfolding labelled_def by blast+

lemma plain_boot: "plain g (yboot d r)"
  by (simp add: plain_def callers_boot labelled_def) (simp add: yboot_def)

definition plain_request :: "sup_request \<Rightarrow> bool" where
  "plain_request r \<equiv> case r of SGrant _ _ R \<Rightarrow> Grant \<notin> R | SMint _ _ R _ \<Rightarrow> Grant \<notin> R \<and> Read \<notin> R | _ \<Rightarrow> True"

definition never_copies :: "(pd_id \<Rightarrow> program) \<Rightarrow> bool" where
  "never_copies prog \<equiv> \<forall>p h l cs k R. prog p h l cs = DCopy k R \<longrightarrow> R = {}"

lemma raise_idle: "l \<subseteq> y_taint s p \<Longrightarrow> raise g p l s = s"
  by (simp add: raise_def)

lemma raises_idle: "(\<And>p. p \<in> set ps \<Longrightarrow> l \<subseteq> y_taint s p) \<Longrightarrow> fold (\<lambda>p. raise g p l) ps s = s"
  by (induction ps) (simp_all add: raise_idle)

lemma plain_call:
  assumes "plain g s" "y_caps s p k = Some c" "Call \<in> k_rights c" "g_kind g (k_obj c) = Some Tool"
  shows "g_label g (k_obj c) \<subseteq> y_taint s p"
  using assms callersD[of g "y_taint s p" s p k c] unfolding plain_def by blast

lemma plain_wait:
  assumes "plain g s" "(b, p, d) \<in> set (y_calls s x)"
  shows "g_label g x \<subseteq> y_taint s p"
  using assms waitingD[OF callers_waiting, of g "y_taint s p" s b p d x] unfolding plain_def by blast

lemma same_auth_tell [simp]: "same_auth (tell P a s) t = same_auth s t"
  by (simp add: same_auth_def tell_def)

lemma same_auth_put [simp]: "same_auth (put x d s) t = same_auth s t"
  by (simp add: same_auth_def put_def)

lemma same_auth_data [simp]:
  "same_auth (s\<lparr>y_mem := m\<rparr>) t = same_auth s t" "same_auth (s\<lparr>y_recv := v\<rparr>) t = same_auth s t"
  "same_auth (s\<lparr>y_queue := q\<rparr>) t = same_auth s t" "same_auth (s\<lparr>y_calls := q\<rparr>) t = same_auth s t"
  by (simp_all add: same_auth_def)

lemma same_auth_idle: "same_auth u s \<Longrightarrow> l \<subseteq> y_taint s p \<Longrightarrow> same_auth (raise g p l u) s"
  by (simp add: raise_def same_auth_def)

lemma dom_raw_auth:
  assumes s: "plain g s" and copy: "\<And>k R. a = DCopy k R \<Longrightarrow> R = {}"
  shows "same_auth (dom_raw g p a s) s"
proof (cases a)
  case (DRead k)
  have "g_label g (k_obj c) \<subseteq> y_taint s p" if "y_caps s p k = Some c" "Read \<in> k_rights c" "is_mem g (k_obj c)" for c
    using s that labelledD(2) unfolding plain_def by blast
  then show ?thesis unfolding DRead by (simp add: Let_def same_auth_idle split: option.split)
next
  case (DWrite k d)
  then show ?thesis by (auto simp: Let_def split: option.split)
next
  case (DCall k d hold)
  then show ?thesis using plain_call[OF s, of p k]
    by (auto simp: Let_def intro!: same_auth_idle split: option.split)
next
  case (DCopy k R)
  then show ?thesis using copy by (simp split: option.split)
next
  case (DGive k v q)
  have "Grant \<notin> k_rights c" if "y_caps s p v = Some c" for c using s that labelledD(1) unfolding plain_def by blast
  then show ?thesis unfolding DGive by (auto split: option.split)
qed simp

lemma srv_raw_auth:
  assumes s: "plain g s"
  shows "same_auth (srv_raw g x a s) s"
proof (cases a)
  case VReply
  let ?ps = "map (fst \<circ> snd) (y_calls s x)"
  have "g_label g x \<subseteq> y_taint s p" if "p \<in> set ?ps" for p using that plain_wait[OF s] by fastforce
  then have "fold (\<lambda>p. raise g p (g_label g x)) ?ps u = u" if "y_taint u = y_taint s" for u
    using that by (intro raises_idle) simp
  then show ?thesis unfolding VReply srv_raw.simps Let_def by (simp add: tell_def same_auth_def)
next
  case (VAnswer b)
  show ?thesis
  proof (cases "find (\<lambda>(b', _, _). b' = b) (y_calls s x)")
    case (Some m)
    then have "m \<in> set (y_calls s x)" by (metis find_Some_iff nth_mem)
    then have "g_label g x \<subseteq> y_taint s (fst (snd m))" using plain_wait[OF s, of "fst m" "fst (snd m)" "snd (snd m)" x] by simp
    then show ?thesis unfolding VAnswer by (simp add: Some Let_def same_auth_idle)
  qed (simp add: VAnswer)
next
  case (VAccept b)
  then show ?thesis by (simp add: same_auth_def split: option.split)
qed simp_all

lemma same_auth_leave_idle: "same_auth t s \<Longrightarrow> same_auth (leave g s t) s"
  using same_auth_reads(1)[of t s g]
  by (simp add: leave_def strip_def unserved_def lost_server_def same_auth_def option.map_ident)

lemma ystep_auth:
  assumes "plain g s" "never_copies prog" "\<And>r. e \<noteq> Ask r"
  shows "same_auth (ystep g prog e s) s"
proof (cases e)
  case (Go p)
  then show ?thesis using dom_raw_auth[OF assms(1)] assms(2) unfolding never_copies_def
    by (simp add: dom_step_def same_auth_leave_idle)
next
  case (Serve x server)
  then show ?thesis by (simp add: srv_step_def same_auth_leave_idle srv_raw_auth[OF assms(1)])
qed (use assms(3) in simp)

section \<open>Every step keeps this so\<close>

lemma labelled_less:
  assumes s: "labelled g s" and less: "shrinks s t" and up: "\<And>p. y_taint s p \<subseteq> y_taint t p"
  shows "labelled g t"
  unfolding labelled_def
proof (intro allI impI)
  fix p k c
  assume "y_caps t p k = Some c"
  then obtain d where d: "y_caps s p k = Some d" "kfewer d c" using shrinksE[OF less] by blast
  then have "k_obj c = k_obj d" "k_rights c \<subseteq> k_rights d" by (simp_all add: kfewer_def)
  then show "Grant \<notin> k_rights c \<and> (Read \<in> k_rights c \<and> is_mem g (k_obj c) \<longrightarrow> g_label g (k_obj c) \<subseteq> y_taint t p)"
    using s d(1) up[of p] unfolding labelled_def by (metis subset_iff)
qed

lemma labelled_same: "labelled g s \<Longrightarrow> same_auth t s \<Longrightarrow> labelled g t"
  by (simp add: labelled_def same_auth_def)

lemma labelled_settle [simp]: "labelled g (settle g' s t) = labelled g t"
  by (simp add: labelled_def)

lemma raise_shrinks: "shrinks s (raise g p l s)"
  unfolding raise_def by (auto simp: shrinks_def kfewer_def cut_kcap_rights(1) subset_iff)
     (use cut_kcap_rights(1) in blast)?

lemma raise_grows: "y_taint s q \<subseteq> y_taint (raise g p l s) q"
  by (simp add: raise_def)

lemma raise_reaches: "p \<noteq> monitor_pd \<Longrightarrow> l \<subseteq> y_taint (raise g p l s) p"
  by (simp add: raise_def)

lemma labelled_add:
  assumes s: "labelled g s" and p: "p \<noteq> monitor_pd" and c: "Grant \<notin> k_rights c"
    and r: "Read \<in> k_rights c \<Longrightarrow> is_mem g (k_obj c) \<Longrightarrow> l = g_label g (k_obj c)"
  shows "labelled g (raise g p l (add_kcap p c s))"
  unfolding labelled_def
proof (intro allI impI)
  let ?t = "raise g p l (add_kcap p c s)"
  fix q k c'
  assume "y_caps ?t q k = Some c'"
  then obtain d where d: "y_caps (add_kcap p c s) q k = Some d" "kfewer d c'"
    using shrinksE[OF raise_shrinks] by blast
  then have less: "k_obj c' = k_obj d" "k_rights c' \<subseteq> k_rights d" by (simp_all add: kfewer_def)
  have up: "y_taint s q \<subseteq> y_taint ?t q" using raise_grows[of "add_kcap p c s" q] by (simp add: add_kcap_def)
  show "Grant \<notin> k_rights c' \<and> (Read \<in> k_rights c' \<and> is_mem g (k_obj c') \<longrightarrow> g_label g (k_obj c') \<subseteq> y_taint ?t q)"
  proof (cases "q = p \<and> k = y_next s p")
    case True
    then have "d = c" using d(1) by (simp add: add_kcap_def)
    then show ?thesis using less c r raise_reaches[OF p, of l g "add_kcap p c s"] True by auto
  next
    case False
    then have "y_caps s q k = Some d" using d(1) by (auto simp: add_kcap_def split: if_splits)
    then show ?thesis using s less up unfolding labelled_def by (metis subset_iff)
  qed
qed

lemma labelled_add_quiet:
  assumes "labelled g s" "p \<noteq> monitor_pd" "Grant \<notin> k_rights c" "Read \<notin> k_rights c"
  shows "labelled g (add_kcap p c s)"
  using labelled_add[OF assms(1-3), of "{}"] assms(4) by (simp add: raise_def)

lemma labelled_sup:
  assumes s: "labelled g s" and r: "plain_request r"
  shows "labelled g (sup_step g r s)"
proof -
  have "labelled g (sup_raw g r s)"
  proof (cases r)
    case (SGrant p x R)
    have t: "labelled g (take_back g x p s)"
      by (rule labelled_less[OF s take_back_shrinks]) (simp add: take_back_def)
    have "labelled g (issue_kcap g p \<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = None, k_line = []\<rparr> u)"
      if "labelled g u" "p \<noteq> monitor_pd" for u
      using that r unfolding issue_kcap_def by (auto intro!: labelled_add labelled_add_quiet simp: SGrant plain_request_def)
    then show ?thesis using s t by (simp add: SGrant Let_def)
  next
    case (SMint p x R b)
    have u: "labelled g (use_kbadge x b s)" using s by (simp add: labelled_def use_kbadge_def)
    then have "labelled g (mint_kcap g p \<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = Some b, k_line = []\<rparr> (use_kbadge x b s))"
      if "p \<noteq> monitor_pd"
      using that r unfolding mint_kcap_def by (auto intro!: labelled_add labelled_add_quiet simp: SMint plain_request_def)
    then show ?thesis using s u by (simp add: SMint)
  next
    case (SDeclassify p x b)
    have u: "labelled g (use_kbadge x b s)" using s by (simp add: labelled_def use_kbadge_def)
    then show ?thesis using s by (auto simp: SDeclassify intro!: labelled_add_quiet)
  next
    case (SNarrow k R)
    have "labelled g (drop_below k (set_kcap k (Some (c\<lparr>k_rights := k_rights c \<inter> R, k_issued := R\<rparr>)) s))"
      if "kcap_at s k = Some c" for c
      by (rule labelled_less[OF s])
        (use that in \<open>auto simp: shrinks_def kfewer_def drop_below_def set_kcap_def kcap_at_def split: option.splits if_splits\<close>)
    then show ?thesis using s by (simp add: SNarrow split: option.split)
  next
    case (SRevoke k)
    have "labelled g (drop_below k (set_kcap k None s))"
      by (rule labelled_less[OF s])
        (auto simp: shrinks_def kfewer_def drop_below_def set_kcap_def split: option.splits if_splits)
    then show ?thesis using s by (simp add: SRevoke split: option.split)
  next
    case (STaint p l)
    then show ?thesis using labelled_less[OF s raise_shrinks raise_grows] by simp
  qed
  moreover have "labelled g (leave g s t)" if "labelled g t" for t
    unfolding leave_def labelled_settle by (rule labelled_less[OF that strip_shrinks]) simp
  ultimately show ?thesis by (simp add: sup_step_def)
qed

lemma plain_step:
  assumes s: "plain g s" and prog: "never_copies prog" and e: "\<And>r. e = Ask r \<Longrightarrow> plain_request r"
  shows "plain g (ystep g prog e s)"
proof -
  have "labelled g (ystep g prog e s)"
  proof (cases "\<exists>r. e = Ask r")
    case True
    then show ?thesis using labelled_sup e s unfolding plain_def by auto
  next
    case False
    then show ?thesis using labelled_same ystep_auth[OF s prog] s unfolding plain_def by blast
  qed
  then show ?thesis using s callers_ok_step unfolding plain_def by blast
qed

lemma same_auth_step:
  assumes "same_auth s t" "plain g s" "plain g t" "never_copies prog"
  shows "same_auth (ystep g prog e s) (ystep g prog e t)"
proof (cases "\<exists>r. e = Ask r")
  case True
  then show ?thesis using same_auth_sup[OF assms(1)] by auto
next
  case False
  then have "same_auth (ystep g prog e s) s" "same_auth (ystep g prog e t) t"
    using ystep_auth assms(2-4) by blast+
  then show ?thesis using assms(1) same_auth_sym same_auth_trans by blast
qed

lemma same_auth_run:
  assumes "same_auth s t" "plain g s" "plain g t" "never_copies prog" "\<And>r. Ask r \<in> set es \<Longrightarrow> plain_request r"
  shows "same_auth (yrun g prog es s) (yrun g prog es t)"
  using assms
proof (induction es arbitrary: s t)
  case (Cons e es)
  have "plain g (ystep g prog e u)" if "plain g u" for u
    using plain_step[OF that Cons.prems(4)] Cons.prems(5) by simp
  then show ?case using Cons same_auth_step[OF Cons.prems(1-4)] by (simp add: yrun_def)
qed (simp add: yrun_def)

lemma same_auth_boot: "same_auth (yboot d r) (yboot d' r')"
  by (simp add: same_auth_def yboot_def)

text \<open>Whatever the secrets are, every domain ends with the same taint and the same capabilities.\<close>

theorem authority_ignores_data:
  assumes "never_copies prog" "\<And>r. Ask r \<in> set es \<Longrightarrow> plain_request r"
  shows "same_auth (yrun g prog es (yboot d r)) (yrun g prog es (yboot d' r'))"
  by (rule same_auth_run[OF same_auth_boot plain_boot plain_boot assms])

end
