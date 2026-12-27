(*
 * SKELETON. THM-11: what an implementation has to show, and what it gets in return.
 *
 * An implementation is compared with the reference semantics only. Agentic_Flow_Bridge.thy
 * proves that the reference semantics follow the flow system, so the confidentiality
 * theorems reach the implementation with no second comparison.
 *
 * No proof about the C code exists yet, so its behaviour is a locale parameter and its
 * refinement proofs are locale assumptions. They are not sorries: they become
 * proof obligations when the locale is interpreted for the C monitor, using l4v
 * and AutoCorres. THM-11 is not stated until that interpretation exists.
 *)

theory Agentic_Refinement
  imports Agentic_seL4.Agentic_Flow_Bridge Agentic_seL4.Agentic_Confidentiality Agentic_seL4.Agentic_Authority
begin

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

section \<open>What an implementation has to show\<close>

text \<open>
  The state 'c has to be that of the C monitor, the kernel and the tool servers, and rel says
  which model states it can stand for. It is a relation and not a function because the model
  numbers capabilities in the order in which they were issued, which the C state does not hold.

  Isabelle cannot check the choice of 'c. If it contained a copy of the model, all of this
  would hold for any code. The parameters taint, held, runs and received say what the
  conclusion means outside the model. Whoever interprets the locale has to define
  them from the C monitor, the kernel and the tool servers.

  A model that has just booted has no entry for a domain that serves nothing, so rel has to
  treat a missing domain as one with no taint and no capabilities.

  A step is a relation, since a platform call can end in more than one way and AutoCorres gives the
  outcomes of C code as a set. All of them have to be included. An empty relation is ruled out,
  because everything would hold of it.

  An implementation also takes steps that the model does not have, such as a change of thread or
  the parts of a system call. These are silent: the model's state stays as it is. A write to a shared
  buffer cannot be split like this, because its client can read the buffer half-way through.

  A platform call can fail. The monitor then stops the domain for good and the model no longer
  describes the state, so a step has to match only if all its calls work. What is left after a
  failure is safe: no domain that can run has write or call on an object that its taint
  rules out. That needs the monitor to be able to stop a domain when something else has failed.
\<close>

definition by_monitor :: "sys_event \<Rightarrow> bool" where
  "by_monitor e \<equiv> case e of Ask _ \<Rightarrow> True | Go _ \<Rightarrow> False | Serve _ _ \<Rightarrow> False"

definition cstep :: "(sys_event \<Rightarrow> 'c \<Rightarrow> 'c \<Rightarrow> bool) \<Rightarrow> (sys_event \<Rightarrow> 'c \<Rightarrow> 'c \<Rightarrow> bool) \<Rightarrow> sys_event \<Rightarrow> 'c \<Rightarrow> 'c \<Rightarrow> bool" where
  "cstep monitor outside e \<equiv> if by_monitor e then monitor e else outside e"

text \<open>A run with these events, where P holds at every request that the monitor handles.\<close>

primrec crun :: "('c \<Rightarrow> 'c \<Rightarrow> bool) \<Rightarrow> (sys_event \<Rightarrow> 'c \<Rightarrow> 'c \<Rightarrow> bool) \<Rightarrow> (sys_event \<Rightarrow> 'c \<Rightarrow> 'c \<Rightarrow> bool) \<Rightarrow>
    sys_event list \<Rightarrow> 'c \<Rightarrow> 'c \<Rightarrow> bool" where
  "crun silent move P [] c c' \<longleftrightarrow> silent\<^sup>*\<^sup>* c c'"
| "crun silent move P (e # es) c c' \<longleftrightarrow> (\<exists>a b. silent\<^sup>*\<^sup>* c a \<and> move e a b \<and>
     (by_monitor e \<longrightarrow> P e a b) \<and> crun silent move P es b c')"

locale monitor_implementation =
  fixes g :: config
    and lim :: limits
    and init :: "'d \<Rightarrow> 'c \<Rightarrow> bool"                 \<comment> \<open>boot, given the secret data\<close>
    and boot :: "'d \<Rightarrow> monitored"                 \<comment> \<open>the same in the model\<close>
    and monitor :: "sys_event \<Rightarrow> 'c \<Rightarrow> 'c \<Rightarrow> bool"  \<comment> \<open>core.c and the platform layer\<close>
    and outside :: "(pd_id \<Rightarrow> program) \<Rightarrow> sys_event \<Rightarrow> 'c \<Rightarrow> 'c \<Rightarrow> bool"
      \<comment> \<open>the kernel, agents and tool servers\<close>
    and silent :: "'c \<Rightarrow> 'c \<Rightarrow> bool"              \<comment> \<open>steps that the model does not have\<close>
    and works :: "sys_event \<Rightarrow> 'c \<Rightarrow> 'c \<Rightarrow> bool"    \<comment> \<open>every platform call in the step succeeds\<close>
    and stops :: "sys_event \<Rightarrow> 'c \<Rightarrow> 'c \<Rightarrow> bool"    \<comment> \<open>a domain whose change fails in the step is suspended\<close>
    and rel :: "'c \<Rightarrow> monitored \<Rightarrow> bool"
    and safe :: "'c \<Rightarrow> bool"                       \<comment> \<open>an invariant that failures keep\<close>
    and taint :: "'c \<Rightarrow> pd_id \<Rightarrow> label"
    and held :: "'c \<Rightarrow> pd_id \<Rightarrow> nat \<Rightarrow> (obj_id \<times> right set) option"  \<comment> \<open>what the kernel allows\<close>
    and runs :: "'c \<Rightarrow> pd_id \<Rightarrow> bool"
    and seen :: "'c \<Rightarrow> pd_id \<Rightarrow> obs list"          \<comment> \<open>all that a domain has been told or has read\<close>
    and received :: "'c \<Rightarrow> obj_id \<Rightarrow> string list"  \<comment> \<open>what a tool has acted on\<close>
  assumes tight: "tight_config g"
    and boot_booted: "booted (fst (boot d))"
    and boot_badges: "unused_badges (fst (boot d))"
    and boot_seen: "snd (boot d) = (\<lambda>_. [])"
    and boot_cfg: "cfg (fst (boot d)) = g"
    and init_some: "\<exists>c. init d c"
    and init_rel: "init d c \<Longrightarrow> rel c (boot d)"
    \<comment> \<open>To be proved about core.c, assuming that platform calls do as platform.h says.\<close>
    and monitor_some: "\<lbrakk> safe c; by_monitor e \<rbrakk> \<Longrightarrow> \<exists>c'. monitor e c c'"
    and monitor_step: "\<lbrakk> rel c m; by_monitor e; fits g lim prog e (see_run m); monitor e c c'; works e c c' \<rbrakk>
      \<Longrightarrow> rel c' (rstep prog e m)"
    and monitor_safe: "\<lbrakk> safe c; by_monitor e; monitor e c c'; stops e c c' \<rbrakk> \<Longrightarrow> safe c'"
    \<comment> \<open>About code that core.c does not contain.\<close>
    and outside_some: "\<lbrakk> safe c; \<not> by_monitor e \<rbrakk> \<Longrightarrow> \<exists>c'. outside prog e c c'"
    and outside_step: "\<lbrakk> rel c m; \<not> by_monitor e; fits g lim prog e (see_run m); outside prog e c c' \<rbrakk>
      \<Longrightarrow> rel c' (rstep prog e m)"
    and outside_safe: "\<lbrakk> safe c; \<not> by_monitor e; outside prog e c c' \<rbrakk> \<Longrightarrow> safe c'"
    and silent_step: "\<lbrakk> rel c m; silent c c' \<rbrakk> \<Longrightarrow> rel c' m"
    and silent_safe: "\<lbrakk> safe c; silent c c' \<rbrakk> \<Longrightarrow> safe c'"
    and rel_safe: "rel c m \<Longrightarrow> safe c"
    and safe_held: "\<lbrakk> safe c; runs c p; held c p k = Some (x, R); outbound R \<rbrakk>
      \<Longrightarrow> clears (g_clear g x) (taint c p)"
    and rel_taint: "rel c m \<Longrightarrow> taint c p = y_taint (see_run m) p"
    and rel_held: "rel c m \<Longrightarrow>
      held c p k = map_option (\<lambda>a. (k_obj a, k_rights a)) (y_caps (see_run m) p k)"
    and rel_seen: "rel c m \<Longrightarrow> seen c p = y_seen (see_run m) p"
    and rel_received: "rel c m \<Longrightarrow> received c x = y_recv (see_run m) x"
begin

abbreviation ends :: "(sys_event \<Rightarrow> 'c \<Rightarrow> 'c \<Rightarrow> bool) \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event list \<Rightarrow> 'd \<Rightarrow> 'c \<Rightarrow> bool" where
  "ends P prog es d c \<equiv> \<exists>a. init d a \<and> crun silent (cstep monitor (outside prog)) P es a c"

lemma step_some: "safe c \<Longrightarrow> \<exists>c'. cstep monitor (outside prog) e c c'"
  by (simp add: cstep_def monitor_some outside_some)

lemma boot_linked: "linked (fst (boot d)) (snd (boot d))"
  unfolding boot_seen by (rule booted_linked(1)[OF boot_booted boot_badges])

lemma boot_see: "see_run (boot d) =
    yboot (obj_field (fst (boot d)) '''' o_contents) (obj_field (fst (boot d)) '''' o_response)"
  unfolding boot_seen by (rule booted_linked(2)[OF boot_booted boot_badges])

lemma silent_rel: "silent\<^sup>*\<^sup>* c c' \<Longrightarrow> rel c m \<Longrightarrow> rel c' m"
  by (induction rule: rtranclp_induct) (auto intro: silent_step)

lemma silent_run_safe: "silent\<^sup>*\<^sup>* c c' \<Longrightarrow> safe c \<Longrightarrow> safe c'"
  by (induction rule: rtranclp_induct) (auto intro: silent_safe)

lemma crun_simulates:
  assumes "rel c m" "linked (fst m) (snd m)" "cfg (fst m) = g"
    and "run_fits g lim prog es (see_run m)" "crun silent (cstep monitor (outside prog)) works es c c'"
  shows "rel c' (rrun prog es m)"
  using assms
proof (induction es arbitrary: c m)
  case Nil
  then show ?case using silent_rel by (simp add: rrun_def)
next
  case (Cons e es)
  obtain s h where m: "m = (s, h)" by (cases m)
  have L: "linked s h" and g: "cfg s = g" using Cons.prems(2,3) by (simp_all add: m)
  obtain a b where a: "silent\<^sup>*\<^sup>* c a" and b: "cstep monitor (outside prog) e a b" "by_monitor e \<Longrightarrow> works e a b"
    and rest: "crun silent (cstep monitor (outside prog)) works es b c'"
    using Cons.prems(5) by auto
  have a_rel: "rel a m" by (rule silent_rel[OF a Cons.prems(1)])
  have fit: "fits g lim prog e (see_run m)" using Cons.prems(4) by simp
  have "rel b (rstep prog e m)"
  proof (cases "by_monitor e")
    case True
    then show ?thesis using monitor_step[OF a_rel True fit _ b(2)[OF True]] b(1) by (simp add: cstep_def)
  next
    case False
    then show ?thesis using outside_step[OF a_rel False fit] b(1) by (simp add: cstep_def)
  qed
  moreover have "run_fits g lim prog es (see_run (rstep prog e m))"
    using Cons.prems(4) rstep_see(1)[OF L, of prog e] by (simp add: m g)
  ultimately have "rel c' (rrun prog es (rstep prog e m))"
    using Cons.IH rest rstep_linked[OF L, of prog e] rstep_see(3)[OF L, of prog e] by (simp add: m g)
  then show ?case by (simp add: rrun_def)
qed

lemma crun_safe: "crun silent (cstep monitor (outside prog)) stops es c c' \<Longrightarrow> safe c \<Longrightarrow> safe c'"
proof (induction es arbitrary: c)
  case Nil
  then show ?case using silent_run_safe by simp
next
  case (Cons e es)
  obtain a b where a: "silent\<^sup>*\<^sup>* c a" and b: "cstep monitor (outside prog) e a b" "by_monitor e \<Longrightarrow> stops e a b"
    and rest: "crun silent (cstep monitor (outside prog)) stops es b c'"
    using Cons.prems(1) by auto
  have a_safe: "safe a" by (rule silent_run_safe[OF a Cons.prems(2)])
  have "safe b"
  proof (cases "by_monitor e")
    case True
    then show ?thesis using monitor_safe[OF a_safe True _ b(2)[OF True]] b(1) by (simp add: cstep_def)
  next
    case False
    then show ?thesis using outside_safe[OF a_safe False] b(1) by (simp add: cstep_def)
  qed
  then show ?case by (rule Cons.IH[OF rest])
qed

text \<open>
  THM-11, and the top of the skeleton, for runs from boot.

  \<^item> While every step fits and works, what the kernel and the monitor hold is what some model
    state says, and the capability invariants I2 to I6 hold there.
  \<^item> Even after failures, and for requests that do not fit, no domain that can run holds write
    or call on an object that its taint rules out.
  \<^item> While every step fits and works, neither an external service nor a domain that is not tainted
    above it learns more about the secrets than the sanitisers released, whatever programs the
    agents and the tool servers run. Every domain ends with the same taint and the same rights,
    whatever the secrets are. Only the first run is assumed to fit.

  Nothing is claimed about what a failure tells anyone. A tool server can choose not to answer a
  clean-up, and others may notice that its client stays stopped. That is a covert channel of at
  most one bit for each request that waits for a server.
\<close>

theorem monitor_refinement:
  shows "\<lbrakk> run_fits g lim prog es (see_run (boot d)); ends works prog es d c \<rbrakk> \<Longrightarrow>
      \<exists>m. (\<forall>p. taint c p = y_taint (see_run m) p) \<and>
        (\<forall>p k. held c p k = map_option (\<lambda>a. (k_obj a, k_rights a)) (y_caps (see_run m) p k)) \<and>
        inv_cdt_revocable (fst m) \<and> inv_badge_unique (fst m) \<and> inv_rights_derived (fst m) \<and>
        inv_flow_admissible (fst m) \<and> inv_taint_monotonic (fst (boot d)) (fst m)"
    and "\<lbrakk> ends stops prog es d c; runs c p; held c p k = Some (x, R); outbound R \<rbrakk>
      \<Longrightarrow> clears (g_clear g x) (taint c p)"
    and "\<lbrakk> never_copies prog; run_fits g lim prog es (see_run (boot d));
          ends works prog es d c; ends works prog es d' c' \<rbrakk>
      \<Longrightarrow> taint c = taint c' \<and> held c = held c'"
    and "\<lbrakk> never_copies prog; run_fits g lim prog es (see_run (boot d));
          ends works prog es d c; ends works prog es d' c';
          ylow g L (see_run (boot d)) (see_run (boot d'));
          releases g L prog es (see_run (boot d)) = releases g L prog es (see_run (boot d')) \<rbrakk>
      \<Longrightarrow> (\<forall>x. g_label g x \<subseteq> L \<longrightarrow> received c x = received c' x) \<and> (\<forall>p. taint c p \<subseteq> L \<longrightarrow> seen c p = seen c' p)"
proof -
  have sim: "rel e (rrun prog es (boot v))"
    if "run_fits g lim prog es (see_run (boot v))" "ends works prog es v e" for v e
    using that(2) crun_simulates[OF init_rel boot_linked boot_cfg that(1)] by blast
  have see: "see_run (rrun prog es (boot v)) = yrun g prog es (see_run (boot v))" for v
    using rrun_see(1)[OF boot_linked] boot_cfg by simp
  have steps: "steps (fst (boot d)) (fst (rrun prog es (boot d)))" by (rule rrun_steps)
  then have r: "reachable (fst (rrun prog es (boot d)))" using boot_booted unfolding reachable_def by blast
  show "\<exists>m. (\<forall>p. taint c p = y_taint (see_run m) p) \<and>
        (\<forall>p k. held c p k = map_option (\<lambda>a. (k_obj a, k_rights a)) (y_caps (see_run m) p k)) \<and>
        inv_cdt_revocable (fst m) \<and> inv_badge_unique (fst m) \<and> inv_rights_derived (fst m) \<and>
        inv_flow_admissible (fst m) \<and> inv_taint_monotonic (fst (boot d)) (fst m)"
    if fit: "run_fits g lim prog es (see_run (boot d))" "ends works prog es d c"
    using rel_taint[OF sim[OF fit]] rel_held[OF sim[OF fit]] cdt_revocability[OF r] badge_uniqueness[OF r]
      rights_monotonic[OF r] flow_admissibility[OF r] taint_monotonic[OF steps] by blast
  show "clears (g_clear g x) (taint c p)"
    if "ends stops prog es d c" "runs c p" "held c p k = Some (x, R)" "outbound R"
    using that(1) safe_held[OF _ that(2-4)] crun_safe rel_safe[OF init_rel] by blast
  have auth: "same_auth (see_run (boot d)) (see_run (boot d'))" unfolding boot_see by (rule same_auth_boot)
  have plain: "plain g (see_run (boot v))" for v unfolding boot_see by (rule plain_boot)
  have fit': "run_fits g lim prog es (see_run (boot d'))"
    if "never_copies prog" "run_fits g lim prog es (see_run (boot d))"
    by (rule run_fits_same[OF auth plain plain that])
  show "taint c = taint c' \<and> held c = held c'"
    if prog: "never_copies prog" and fit: "run_fits g lim prog es (see_run (boot d))"
      and c: "ends works prog es d c" and c': "ends works prog es d' c'"
  proof -
    have "same_auth (see_run (rrun prog es (boot d))) (see_run (rrun prog es (boot d')))"
      unfolding see by (rule same_auth_run[OF auth plain plain prog run_fits_requests[OF fit]])
    then show ?thesis using rel_taint[OF sim[OF fit c]] rel_taint[OF sim[OF fit'[OF prog fit] c']]
        rel_held[OF sim[OF fit c]] rel_held[OF sim[OF fit'[OF prog fit] c']]
      by (simp add: same_auth_def fun_eq_iff)
  qed
  show "(\<forall>x. g_label g x \<subseteq> L \<longrightarrow> received c x = received c' x) \<and> (\<forall>p. taint c p \<subseteq> L \<longrightarrow> seen c p = seen c' p)"
    if prog: "never_copies prog" and fit: "run_fits g lim prog es (see_run (boot d))"
      and c: "ends works prog es d c" and c': "ends works prog es d' c'"
      and low: "ylow g L (see_run (boot d)) (see_run (boot d'))"
      and same: "releases g L prog es (see_run (boot d)) = releases g L prog es (see_run (boot d'))"
  proof -
    note rel = sim[OF fit c] sim[OF fit'[OF prog fit] c']
    have ok: "sys_ok g (see_run (boot v))" for v
      using linkedD(3)[OF boot_linked[of v]] by (simp add: boot_cfg)
    have callers: "callers_ok g L (see_run (boot d))" unfolding boot_see by (rule callers_boot)
    have end_low: "ylow g L (see_run (rrun prog es (boot d))) (see_run (rrun prog es (boot d')))"
      unfolding see by (rule dynamic_confidentiality[OF tight ok ok low callers same])
    have "received c x = received c' x" if "g_label g x \<subseteq> L" for x
      using ylow_objD[OF end_low, of x] that by (simp add: yobj_view_def rel_received[OF rel(1)] rel_received[OF rel(2)])
    moreover have "seen c p = seen c' p" if "taint c p \<subseteq> L" for p
      using ylow_dom(3)[OF end_low, of p] that by (simp add: rel_taint[OF rel(1)] rel_seen[OF rel(1)] rel_seen[OF rel(2)])
    ultimately show ?thesis by blast
  qed
qed

end

section \<open>The assumptions can be met\<close>

text \<open>
  The reference semantics implement themselves, booted with the objects of the example
  system. The hypotheses of the theorem hold as well, for two different secrets and the
  limits of the C monitor. This says nothing about whether the C code meets the assumptions.
\<close>

definition x_object :: obj_state where
  "x_object \<equiv> \<lparr>o_name = '''', o_kind = Tool, o_label = {}, o_clearance = Some {}, o_external = False,
    o_contents = '''', o_response = '''', o_answer = \<lambda>r _. r, o_server = None, o_sink = None, o_filter = \<lambda>_. True, o_selected_by = {},
    o_mapped = {}, o_badges = {}, o_queue = [], o_inflight = [], o_received = []\<rparr>"

definition x_objects :: "string \<Rightarrow> obj_state list" where
  "x_objects v \<equiv> [x_object\<lparr>o_name := ''vault'', o_kind := Store, o_label := {''cred''},
      o_clearance := Some {''cred''}, o_contents := v\<rparr>,
    x_object\<lparr>o_name := ''net''\<rparr>,
    x_object\<lparr>o_name := ''san'', o_kind := Sanitiser, o_clearance := None, o_sink := Some ''net'',
      o_filter := \<lambda>d. d = ''report''\<rparr>]"

definition x_boot :: "string \<Rightarrow> monitored" where
  "x_boot v \<equiv> (fold (\<lambda>ob s. the (add_object ob s)) (x_objects v) init_state, \<lambda>_. [])"

lemma x_booted: "booted (fst (x_boot v))"
proof -
  let ?a = "x_objects v ! 0" and ?b = "x_objects v ! 1" and ?c = "x_objects v ! 2"
  let ?s1 = "the (add_object ?a init_state)"
  let ?s2 = "the (add_object ?b ?s1)"
  let ?s3 = "the (add_object ?c ?s2)"
  have "add_object ?a init_state = Some ?s1" "add_object ?b ?s1 = Some ?s2" "add_object ?c ?s2 = Some ?s3"
    by (simp_all add: x_objects_def x_object_def add_object_def init_state_def use_slot_def Let_def)
  then have "booted ?s3" by (blast intro: booted_init booted_add)
  then show ?thesis by (simp add: x_boot_def x_objects_def)
qed

lemma x_boot_objects:
  "m_objects (fst (x_boot v)) = [''vault'' \<mapsto> x_objects v ! 0, ''net'' \<mapsto> x_objects v ! 1, ''san'' \<mapsto> x_objects v ! 2]"
  by (simp add: x_boot_def x_objects_def x_object_def add_object_def init_state_def use_slot_def Let_def fun_eq_iff)

lemma x_boot_cfg: "cfg (fst (x_boot v)) = x_config"
  by (simp add: cfg_def x_config_def x_boot_objects obj_field_def sink_of_def eff_clearance_def
      x_objects_def x_object_def fun_eq_iff)

lemma x_boot_badges: "unused_badges (fst (x_boot v))"
  by (simp add: unused_badges_def x_boot_objects x_objects_def x_object_def)

lemma x_boot_see: "see_run (x_boot v) = yboot (x_data v) (\<lambda>_. '''')"
proof -
  have "obj_field (fst (x_boot v)) '''' o_contents = x_data v"
    "obj_field (fst (x_boot v)) '''' o_response = (\<lambda>_. '''')"
    by (simp_all add: obj_field_def x_boot_objects x_objects_def x_object_def x_data_def fun_eq_iff)
  moreover have "snd (x_boot v) = (\<lambda>_. [])" by (simp add: x_boot_def)
  ultimately show ?thesis using booted_linked(2)[OF x_booted x_boot_badges] by simp
qed

definition x_limits :: limits where
  "x_limits \<equiv> \<lparr>l_doms = {''agent''}, l_reach = \<lambda>_. {''vault'', ''net'', ''san''}, l_labels = {''cred''},
    l_slots = 64, l_badge = 255, l_pool = 64\<rparr>"

lemma x_badged:
  "badged (x_state v l Map.empty n h net b b') = {}"
  "badged (x_state v l x_caps2 n h net b b') = {(''agent'', 1)}"
  by (auto simp: badged_def x_state_def x_lost_def x_vault_def split: if_splits)

lemma x_fits: "run_fits x_config x_limits x_agent (x_before @ [Go ''agent'']) (see_run (x_boot v))"
  unfolding x_boot_see x_before_def append.simps run_fits.simps x0 x1 x2 x3 x4 x5 x6
  by (simp add: has_room_def mappable_def x_badged del: One_nat_def, simp add: x_limits_def x_state_def x_agent_def)

definition x_good :: "monitored \<Rightarrow> bool" where
  "x_good m \<equiv> linked (fst m) (snd m) \<and> cfg (fst m) = x_config"

lemma x_good_step: "x_good m \<Longrightarrow> x_good (rstep prog e m)"
  by (cases m) (simp add: x_good_def rstep_linked rstep_see(3))

lemma x_good_boot: "x_good (x_boot v)"
proof -
  have "snd (x_boot v) = (\<lambda>_. [])" by (simp add: x_boot_def)
  then show ?thesis
    using booted_linked(1)[OF x_booted x_boot_badges] by (simp only: x_good_def x_boot_cfg simp_thms)
qed

lemma x_good_held:
  assumes "x_good m" "map_option (\<lambda>a. (k_obj a, k_rights a)) (y_caps (see_run m) p k) = Some (x, R)" "outbound R"
  shows "clears (g_clear x_config x) (y_taint (see_run m) p)"
proof -
  have "caps_ok x_config (see_run m)" using assms(1) linkedD(3) by (force simp: x_good_def sys_ok_def)
  then show ?thesis using assms(2,3) unfolding caps_ok_def by auto
qed

definition x_step :: "(pd_id \<Rightarrow> program) \<Rightarrow> sys_event \<Rightarrow> monitored \<Rightarrow> monitored \<Rightarrow> bool" where
  "x_step prog e m m' \<equiv> m' = rstep prog e m"

lemma x_run_exists: "crun (=) (cstep (x_step prog) (x_step prog)) (\<lambda>_ _ _. True) es m (rrun prog es m)"
proof (induction es arbitrary: m)
  case (Cons e es)
  have "cstep (x_step prog) (x_step prog) e m (rstep prog e m)" by (simp add: cstep_def x_step_def)
  then show ?case using Cons.IH[of "rstep prog e m"] unfolding crun.simps rrun_def fold.simps comp_apply by blast
qed (simp add: rrun_def)

lemma monitor_refinement_nonvacuous:
  shows "monitor_implementation x_config x_limits (\<lambda>v c. c = x_boot v) x_boot (x_step prog) x_step (=)
      (\<lambda>_ _ _. True) (\<lambda>_ _ _. True) (\<lambda>c m. c = m \<and> x_good m) x_good (\<lambda>c. y_taint (see_run c))
      (\<lambda>c p k. map_option (\<lambda>a. (k_obj a, k_rights a)) (y_caps (see_run c) p k)) (\<lambda>_ _. True)
      (\<lambda>c. y_seen (see_run c)) (\<lambda>c. y_recv (see_run c))"
    and "crun (=) (cstep (x_step prog) (x_step prog)) (\<lambda>_ _ _. True) es (x_boot v) (rrun prog es (x_boot v))"
    and "never_copies x_agent"
    and "run_fits x_config x_limits x_agent (x_before @ [Go ''agent'']) (see_run (x_boot v))"
    and "ylow x_config {} (see_run (x_boot ''0'')) (see_run (x_boot ''1''))"
    and "x_boot ''0'' \<noteq> x_boot ''1''" "g_label x_config ''net'' \<subseteq> {}"
    and "releases x_config {} x_agent (x_before @ [Go ''agent'']) (see_run (x_boot ''0'')) =
      releases x_config {} x_agent (x_before @ [Go ''agent'']) (see_run (x_boot ''1''))"
proof -
  have any: "rstep prog e m = rstep prog' e m" if "by_monitor e" for prog' e m
    using that by (cases m; cases e) (simp_all add: by_monitor_def)
  show "monitor_implementation x_config x_limits (\<lambda>v c. c = x_boot v) x_boot (x_step prog) x_step (=)
      (\<lambda>_ _ _. True) (\<lambda>_ _ _. True) (\<lambda>c m. c = m \<and> x_good m) x_good (\<lambda>c. y_taint (see_run c))
      (\<lambda>c p k. map_option (\<lambda>a. (k_obj a, k_rights a)) (y_caps (see_run c) p k)) (\<lambda>_ _. True)
      (\<lambda>c. y_seen (see_run c)) (\<lambda>c. y_recv (see_run c))"
  proof (unfold_locales, goal_cases)
    case (9 c m e prog' c')
    then show ?case using any x_good_step unfolding x_step_def by metis
  next
    case (17 c p k x R)
    then show ?case by (blast intro: x_good_held)
  qed (simp_all only: x_tight x_booted x_boot_badges x_boot_cfg x_good_boot x_good_step x_step_def simp_thms, simp_all add: x_boot_def)
  show "crun (=) (cstep (x_step prog) (x_step prog)) (\<lambda>_ _ _. True) es (x_boot v) (rrun prog es (x_boot v))"
    by (rule x_run_exists)
  show "never_copies x_agent" by (simp add: never_copies_def x_agent_def)
  show "run_fits x_config x_limits x_agent (x_before @ [Go ''agent'']) (see_run (x_boot v))" by (rule x_fits)
  note w = dynamic_confidentiality_nonvacuous
  show "ylow x_config {} (see_run (x_boot ''0'')) (see_run (x_boot ''1''))"
    unfolding x_boot_see using w(1) by blast
  show "x_boot ''0'' \<noteq> x_boot ''1''"
  proof
    assume "x_boot ''0'' = x_boot ''1''"
    then have "see_run (x_boot ''0'') = see_run (x_boot ''1'')" by simp
    then show False unfolding x_boot_see using w(1) by blast
  qed
  show "g_label x_config ''net'' \<subseteq> {}" by (simp add: x_config_def)
  show "releases x_config {} x_agent (x_before @ [Go ''agent'']) (see_run (x_boot ''0'')) =
      releases x_config {} x_agent (x_before @ [Go ''agent'']) (see_run (x_boot ''1''))"
    unfolding x_boot_see by (rule w(3))
qed

end
