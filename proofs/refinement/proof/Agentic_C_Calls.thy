(*
 * The platform state of Agentic_C_Plat.thy as Agentic_Kernel_View.thy has it, and what a request can do to
 * it: the effect of some list of platform calls, if none of them fails.
 *)

theory Agentic_C_Calls
  imports Agentic_seL4.Agentic_Kernel_View Agentic_C_Relation
begin

setup \<open>Cached_Theory_Simproc.init_thy\<close>

definition shown_of :: "plat_state \<Rightarrow> 32 word shown" where
  "shown_of ps = \<lparr>s_running = plat_running ps, s_grants = plat_caps ps, s_access = plat_access ps,
    s_contents = plat_contents ps, s_queue = plat_queue ps, s_inflight = plat_inflight ps\<rparr>"

text \<open>\<open>plat_effect\<close> says what \<open>Agentic_C_Plat.thy\<close> says.\<close>

lemma shown_of_calls:
  "shown_of (plat_do_suspend d ps) = plat_effect (Plat_Suspend d) (shown_of ps)"
  "shown_of (plat_do_resume d ps) = plat_effect (Plat_Resume d) (shown_of ps)"
  "shown_of (plat_do_install d k x r b ps) = plat_effect (Plat_Install d k x r b) (shown_of ps)"
  "shown_of (plat_do_revoke d k ps) = plat_effect (Plat_Revoke d k) (shown_of ps)"
  "shown_of (plat_do_set_rights d k r ps) = plat_effect (Plat_Narrow d k r) (shown_of ps)"
  "shown_of (plat_do_set_rights d k r ps) = plat_effect (Plat_Cut_Off d k r) (shown_of ps)"
  "shown_of (plat_do_map d x r ps) = plat_effect (Plat_Map d x r) (shown_of ps)"
  "shown_of (plat_do_unmap d x ps) = plat_effect (Plat_Unmap d x) (shown_of ps)"
  "shown_of (plat_do_wipe x ps) = plat_effect (Plat_Wipe x) (shown_of ps)"
  "shown_of (plat_do_ask_server x b drain abort ps) = plat_effect (Plat_Ask_Server x (unat b) drain abort) (shown_of ps)"
  by (simp_all add: shown_of_def plat_do_suspend_def plat_do_resume_def plat_do_install_def plat_do_revoke_def plat_do_set_rights_def
      plat_do_map_def plat_do_unmap_def plat_do_wipe_def plat_do_ask_server_def plat_set_cap_def set_grant_def set_rights_def
      set_access_def without_badge_def)

definition by_calls :: "plat_state \<Rightarrow> plat_state \<Rightarrow> bool" where
  "by_calls ps ps' \<longleftrightarrow> (plat_ok ps \<longrightarrow> (\<exists>cs. shown_of ps' = fold plat_effect cs (shown_of ps)))"

lemma by_calls_refl [simp]: "by_calls ps ps"
  unfolding by_calls_def by (metis fold_simps(1))

lemma by_calls_trans:
  assumes "by_calls ps ps'" "by_calls ps' ps''" "plat_ok ps' = plat_ok ps"
  shows "by_calls ps ps''"
  unfolding by_calls_def
proof
  assume "plat_ok ps"
  then obtain cs ds where "shown_of ps' = fold plat_effect cs (shown_of ps)" "shown_of ps'' = fold plat_effect ds (shown_of ps')"
    using assms unfolding by_calls_def by blast
  then have "shown_of ps'' = fold plat_effect (cs @ ds) (shown_of ps)" by simp
  then show "\<exists>cs. shown_of ps'' = fold plat_effect cs (shown_of ps)" by blast
qed

lemma by_one_call:
  assumes "(v, t) \<in> plat_outcome ps ps' failed" "\<exists>c. shown_of ps' = plat_effect c (shown_of ps)"
  shows "by_calls ps t"
  unfolding by_calls_def
proof
  assume "plat_ok ps"
  then have "t = ps'" using assms(1) by (simp add: plat_outcome_def)
  then obtain c where "shown_of t = fold plat_effect [c] (shown_of ps)" using assms(2) by auto
  then show "\<exists>cs. shown_of t = fold plat_effect cs (shown_of ps)" by blast
qed

lemma by_plat_call:
  "(v, t) \<in> plat_outcome ps (plat_do_suspend d ps) F \<Longrightarrow> by_calls ps t"
  "(v, t) \<in> plat_outcome ps (plat_do_resume d ps) F \<Longrightarrow> by_calls ps t"
  "(v, t) \<in> plat_outcome ps (plat_do_install d k x r b ps) F \<Longrightarrow> by_calls ps t"
  "(v, t) \<in> plat_outcome ps (plat_do_revoke d k ps) F \<Longrightarrow> by_calls ps t"
  "(v, t) \<in> plat_outcome ps (plat_do_set_rights d k r ps) F \<Longrightarrow> by_calls ps t"
  "(v, t) \<in> plat_outcome ps (plat_do_map d x r ps) F \<Longrightarrow> by_calls ps t"
  "(v, t) \<in> plat_outcome ps (plat_do_unmap d x ps) F \<Longrightarrow> by_calls ps t"
  "(v, t) \<in> plat_outcome ps (plat_do_wipe x ps) F \<Longrightarrow> by_calls ps t"
  "(v, t) \<in> plat_outcome ps (plat_do_ask_server x b drain abort ps) F \<Longrightarrow> by_calls ps t"
  by (erule by_one_call, rule exI, rule shown_of_calls)+

end
