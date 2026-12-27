(*
 * Whole runs of the C monitor. Agentic_Refinement.thy's assumptions hold of core.c, given what
 * Agentic_C_Plat.thy says about platform calls and Agentic_C_Outside.thy about everything else.
 *)

theory Agentic_C_Runs
  imports Agentic_seL4.Agentic_Refinement Agentic_C_Boot Agentic_C_Outside
begin

setup \<open>Cached_Theory_Simproc.init_thy\<close>

section \<open>Runs\<close>

text \<open>
  What a system is made of: the names that stand for the numbers in the C code, where the monitor's memory
  is, the number of domains, the table of objects that start-up passes to @{const agentic_set_up'}, the memory at
  that point, and how the tools and the sanitisers behave.
\<close>

record system =
  i_names :: c_cfg
  i_mon :: "agentic_monitor_C ptr"
  i_pds :: "32 word"
  i_rows :: "agentic_object_setup_C ptr"
  i_count :: "32 word"
  i_labels :: "8 word"
  i_mem :: lifted_globals
  i_tools :: tools

text \<open>The same system in the model: its configuration, its state after boot, and what fits the C monitor's limits.\<close>

definition config_of :: "system \<Rightarrow> Agentic_Flow_System.config" where
  "config_of i = c_config (i_names i) (i_labels i) (row (i_mem i) (i_rows i)) (unat (i_count i)) (i_tools i)"

definition model_of :: "system \<Rightarrow> secrets \<Rightarrow> monitored" where
  "model_of i v = (c_boot (i_names i) (i_labels i) (row (i_mem i) (i_rows i)) (unat (i_count i)) (i_tools i) v, \<lambda>_. [])"

definition limits_of :: "system \<Rightarrow> nat \<Rightarrow> limits" where
  "limits_of i pool = c_limits (i_names i) (i_pds i) (i_count i) pool"

text \<open>
  The monitor's memory is zero, the table is well formed, and the monitor accepts it. \<open>v\<close> is the secret data.
\<close>

definition boots :: "system \<Rightarrow> secrets \<Rightarrow> c_state \<Rightarrow> bool" where
  "boots i v c \<longleftrightarrow> zeroed (i_names i) (i_mon i) (i_mem i) \<and> rows_ok (i_mem i) (i_rows i) (i_count i) \<and>
    c_starts (i_names i) (i_mon i) (i_pds i) (i_rows i) (i_count i) (i_labels i) (i_mem i) v c"

text \<open>
  The system boots and ends in \<open>c\<close> after these events, and \<open>P\<close> holds at every request. The agents run
  \<open>prog\<close>. Any number of steps that the model does not have can come between the events.
\<close>

definition c_run :: "system \<Rightarrow> (sys_event \<Rightarrow> c_state \<Rightarrow> c_state \<Rightarrow> bool) \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event list \<Rightarrow>
    secrets \<Rightarrow> c_state \<Rightarrow> bool" where
  "c_run i P prog es v c \<longleftrightarrow> (\<exists>a. boots i v a \<and>
    crun (c_silent (i_mon i)) (cstep (c_step (i_names i) (i_mon i)) (c_outside (config_of i) (i_names i) (i_mon i) prog)) P es a c)"

text \<open>Every platform call in the step succeeds, or nothing is asked of them.\<close>

definition c_works :: "sys_event \<Rightarrow> c_state \<Rightarrow> c_state \<Rightarrow> bool" where
  "c_works e c c' \<longleftrightarrow> plat_ok (c_plat c)"

definition c_any :: "sys_event \<Rightarrow> c_state \<Rightarrow> c_state \<Rightarrow> bool" where
  "c_any e c c' \<longleftrightarrow> True"

section \<open>The C monitor is an implementation\<close>

lemma starts_accepted:
  assumes "mon_valid s m" "rows_ok s rows n" "c_starts cf m pds rows n labels s v c"
  shows "all_accepted m (table_calls labels pds (row s rows) n) (c_init m s)"
proof -
  obtain r t where t: "can_end (agentic_set_up' m pds rows n labels) s r t" "r \<noteq> 0"
    using assms(3) unfolding c_starts_def by blast
  have "r \<noteq> 0 \<longrightarrow> all_accepted m (table_calls labels pds (row s rows) n) (c_init m s)"
    by (rule can_endD[OF _ t(1)], rule runs_to_weaken[OF agentic_set_up'_does[OF assms(1,2)]])
      (auto simp: Let_def split: exception_or_result_splits)
  then show ?thesis using t(2) by blast
qed

text \<open>
  The result about failures needs no condition on platform calls, because \<open>c_starts\<close> asks that a domain
  can always be suspended.
\<close>

theorem c_implements:
  assumes start: "boots i v0 c0"
  shows "monitor_implementation (config_of i) (limits_of i pool)
    (c_starts (i_names i) (i_mon i) (i_pds i) (i_rows i) (i_count i) (i_labels i) (i_mem i)) (model_of i)
    (c_step (i_names i) (i_mon i)) (c_outside (config_of i) (i_names i) (i_mon i)) (c_silent (i_mon i)) c_works c_any
    (c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i)) (c_safe (config_of i) (i_names i) (i_mon i))
    (c_taint (i_names i) (i_mon i)) (c_held (i_names i) (i_mon i)) (c_runs (i_names i) (i_mon i)) c_seen c_recv"
proof -
  let ?cf = "i_names i" and ?m = "i_mon i" and ?s = "i_mem i" and ?rows = "i_rows i" and ?n = "i_count i"
  have z: "zeroed ?cf ?m ?s" and rows: "rows_ok ?s ?rows ?n"
    and c: "c_starts ?cf ?m (i_pds i) ?rows ?n (i_labels i) ?s v0 c0"
    using start unfolding boots_def by blast+
  have cf: "c_cfg_ok ?cf" and mv: "mon_valid ?s ?m" using z unfolding zeroed_def by blast+
  note acc = starts_accepted[OF mv rows c]
  have n: "unat ?n \<le> 32" using accepted_tables[OF z acc] unfolding holds_rows_def by blast
  show ?thesis
    unfolding config_of_def limits_of_def
  proof (unfold_locales, unfold model_of_def fst_conv snd_conv c_works_def)
    fix c e
    assume "c_safe (c_config ?cf (i_labels i) (row ?s ?rows) (unat ?n) (i_tools i)) ?cf ?m c" "by_monitor e"
    then show "\<exists>c'. c_step ?cf ?m e c c'" by (rule c_monitor_some)
  qed ((rule c_boot_objects(1)[OF cf n] c_boot_badges[OF cf n] refl c_config_any[OF cf n] c_starts_some[OF z rows acc]
      c_starts_rel[OF z rows] c_monitor_step c_monitor_safe c_outside_some c_outside_step c_outside_safe
      c_silent_step c_silent_safe c_rel_is_safe c_safe_held c_rel_taint c_rel_held c_rel_seen c_rel_received; assumption)+)
qed

lemma c_run_ends:
  assumes "c_run i P prog es v c"
  obtains a where "boots i v a" and "\<exists>a. c_starts (i_names i) (i_mon i) (i_pds i) (i_rows i) (i_count i) (i_labels i) (i_mem i) v a \<and>
    crun (c_silent (i_mon i)) (cstep (c_step (i_names i) (i_mon i)) (c_outside (config_of i) (i_names i) (i_mon i) prog)) P es a c"
  using assms unfolding c_run_def boots_def by blast

theorem c_run_rel:
  assumes fits: "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v))" and run: "c_run i c_works prog es v c"
  shows "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c (rrun prog es (model_of i v))"
proof -
  obtain a where a: "boots i v a" and ends: "\<exists>a. c_starts (i_names i) (i_mon i) (i_pds i) (i_rows i) (i_count i) (i_labels i) (i_mem i) v a \<and>
    crun (c_silent (i_mon i)) (cstep (c_step (i_names i) (i_mon i)) (c_outside (config_of i) (i_names i) (i_mon i) prog)) c_works es a c"
    by (rule c_run_ends[OF run])
  show ?thesis by (rule monitor_implementation.run_rel[OF c_implements[OF a] fits ends])
qed

section \<open>Runs exist\<close>

text \<open>If every platform call can succeed at boot, there is a run with any events in which they all do.\<close>

lemma c_works_kept:
  assumes "cstep (c_step cf m) (c_outside g cf m prog) e c c'" "plat_ok (c_plat c)"
  shows "plat_ok (c_plat c')"
proof (cases "by_monitor e")
  case True
  then have "c_step cf m e c c'" using assms(1) by (simp add: cstep_def)
  then consider "c' = c" | r rep t where "can_end (request_call m r) (c_mem c) rep t" "c' = c\<lparr>c_mem := t\<rparr>"
    unfolding c_step_def by (auto split: if_splits)
  then show ?thesis using assms(2) can_end_fixed unfolding fixed_def by cases auto
next
  case False
  then have "data_only c c'" using assms(1) c_outside_data by (simp add: cstep_def)
  then show ?thesis using assms(2) unfolding data_only_def by auto
qed

theorem c_run_some:
  assumes a: "boots i v a" "plat_ok (c_plat a)"
  shows "\<exists>c. c_run i c_works prog es v c"
proof -
  let ?step = "cstep (c_step (i_names i) (i_mon i)) (c_outside (config_of i) (i_names i) (i_mon i) prog)"
  note imp = c_implements[OF a(1)]
  have "\<exists>c. crun (c_silent (i_mon i)) ?step c_works es b c"
    if "c_safe (config_of i) (i_names i) (i_mon i) b" "plat_ok (c_plat b)" for b
    using that
  proof (induction es arbitrary: b)
    case (Cons e es)
    obtain b' where b': "?step e b b'" using monitor_implementation.step_some[OF imp Cons.prems(1)] by blast
    have "c_safe (config_of i) (i_names i) (i_mon i) b'"
      using b' c_monitor_safe[OF Cons.prems(1)] c_outside_safe[OF Cons.prems(1)] unfolding cstep_def by (auto split: if_splits)
    then obtain c where "crun (c_silent (i_mon i)) ?step c_works es b' c"
      using Cons.IH c_works_kept[OF b' Cons.prems(2)] by blast
    then show ?case using b' Cons.prems(2) unfolding crun.simps c_works_def by blast
  qed auto
  moreover have "c_safe (config_of i) (i_names i) (i_mon i) a"
    using c_rel_is_safe monitor_implementation.init_rel[OF imp] a(1) unfolding boots_def by blast
  ultimately show ?thesis using a unfolding c_run_def by blast
qed

lemma crun_weaken:
  assumes "\<And>e a b. P e a b \<Longrightarrow> Q e a b"
  shows "crun silent move P es a c \<Longrightarrow> crun silent move Q es a c"
  by (induction es arbitrary: a) (auto intro: assms)

lemma c_run_any: "c_run i c_works prog es v c \<Longrightarrow> c_run i c_any prog es v c"
  unfolding c_run_def using crun_weaken[of c_works c_any] by (auto simp: c_any_def)

section \<open>What a domain can use\<close>

text \<open>
  The object and rights that a domain can use with a slot. A domain that is suspended can use none.
\<close>

definition c_usable :: "system \<Rightarrow> c_state \<Rightarrow> pd_id \<Rightarrow> nat \<Rightarrow> (obj_id \<times> right set) option" where
  "c_usable i c p k = (if c_runs (i_names i) (i_mon i) c p then c_held (i_names i) (i_mon i) c p k else None)"

text \<open>If the state matches one of the model, no domain is suspended.\<close>

lemma c_rel_runs:
  assumes rel: "c_rel g cf m np no c x" and held: "c_held cf m c p k = Some y"
  shows "c_runs cf m c p"
proof -
  obtain st where st: "op_state_rel cf m {} {} (c_mem c) st" "c_cfg_ok cf" "pd_cnt (c_mem c) m \<le> 16" by (rule c_relD[OF rel])
  show ?thesis
  proof (cases rule: c_pd_cases[OF st(2,3), of p])
    case 1
    then show ?thesis using held by (simp add: c_held_def)
  next
    case (2 pd)
    obtain ap where "pd_rel cf (c_plat c) (pd \<in> {}) pd (get_c_pd (c_mem c) m pd) ap"
      by (rule op_state_rel_pd[OF st(1) 2(1)])
    then show ?thesis using 2(3) unfolding c_runs_def pd_rel_def by simp
  qed
qed

end
