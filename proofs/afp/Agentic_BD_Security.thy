(*
 * The run bound behind THM-08 as an instance of the AFP's Abstract_BD_Security.
 *
 * The session Agentic_seL4 imports no library but HOL. This theory needs the AFP, so it is a
 * session of its own, and no registered theorem depends on it. docs/spec/proofs.md has the
 * conditions for the import.
 *)

theory Agentic_BD_Security
  imports Agentic_seL4.Agentic_Declassification Bounded_Deducibility_Security.Abstract_BD_Security
begin

text \<open>
  A trace is a state to start from and a schedule. The configuration, the observer and the
  domains' programs are fixed. A schedule has the tool servers' programs in it.

  \<^item> A trace is valid if its start satisfies the two invariants that every run from boot keeps.
  \<^item> The secret is the starting state, with the schedule and what the sanitisers released to the
    observer.
  \<^item> The observation is the schedule and what the observer sees after each event.
  \<^item> The bound lets the starting state be any other state of the system that looks the same at the
    start and from which the sanitisers release the same.
  \<^item> The trigger limits the traces to those in which only domains and tools above the observer act.

  Whether a sanitiser's filter is wise stays an assumption (C4). The bound says what was released,
  not that releasing it was right.
\<close>

type_synonym high_trace = "sys \<times> sys_event list"
type_synonym high_secret = "sys \<times> sys_event list \<times> (obj_id \<times> string) option list"

definition valid_trace :: "config \<Rightarrow> label \<Rightarrow> high_trace \<Rightarrow> bool" where
  "valid_trace g L \<equiv> \<lambda>(s, es). sys_ok g s \<and> callers_ok g L s"

definition secret_of :: "config \<Rightarrow> label \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> high_trace \<Rightarrow> high_secret" where
  "secret_of g L prog \<equiv> \<lambda>(s, es). (s, es, releases g L prog es s)"

definition observed where
  "observed g L prog \<equiv> \<lambda>(s, es). (es, low_views g L prog es s)"

definition release_bound :: "config \<Rightarrow> label \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> high_secret \<Rightarrow> high_secret \<Rightarrow> bool" where
  "release_bound g L prog \<equiv> \<lambda>(s, es, rs) (t, es', rs').
     es' = es \<and> rs' = rs \<and> sys_ok g t \<and> ylow g L s t \<and> releases g L prog es t = rs'"

global_interpretation sanitiser: Abstract_BD_Security
  where validSystemTrace = "valid_trace g L"
    and V = "secret_of g L prog"
    and O = "observed g L prog"
    and B = "release_bound g L prog"
    and TT = "\<lambda>(s, es). only_high g L prog es s"
  for g L prog .

theorem sanitiser_bd_secure:
  assumes "tight_config g"
  shows "sanitiser.secure g L prog"
  unfolding sanitiser.secure_def
proof (intro allI impI, elim conjE)
  fix tr v v'
  assume valid: "valid_trace g L tr" and high: "case tr of (s, es) \<Rightarrow> only_high g L prog es s"
    and bound: "release_bound g L prog v v'" and v: "secret_of g L prog tr = v"
  obtain s es where tr: "tr = (s, es)" by (cases tr)
  have s: "sys_ok g s" "callers_ok g L s" "only_high g L prog es s"
    using valid high by (simp_all add: tr valid_trace_def)
  obtain t es' rs where v': "v' = (t, es', rs)" by (cases v')
  have eq: "es' = es" "rs = releases g L prog es s" and t: "sys_ok g t" and low: "ylow g L s t"
    and same: "releases g L prog es s = releases g L prog es t"
    using bound unfolding v[symmetric] v' tr release_bound_def secret_of_def by simp_all
  have "observed g L prog (t, es) = observed g L prog tr"
    using high_run_bounded[OF assms s(1) t low s(2,3) same] by (simp add: observed_def tr)
  moreover have "valid_trace g L (t, es)" using t callers_ylow[OF s(2) low] by (simp add: valid_trace_def)
  moreover have "secret_of g L prog (t, es) = v'" using same by (simp add: v' eq secret_of_def)
  ultimately show "\<exists>tr1. valid_trace g L tr1 \<and> observed g L prog tr1 = observed g L prog tr \<and>
      secret_of g L prog tr1 = v'" by blast
qed

section \<open>Non-vacuity\<close>

text \<open>
  In the example system the tainted agent reports through the sanitiser. The report is released, the
  observer sees a change, and the bound still relates two different secrets.
\<close>

lemma sanitiser_bd_secure_nonvacuous:
  fixes v
  defines "s \<equiv> \<lambda>v. yrun x_config x_agent x_before (yboot (x_data v) (\<lambda>_. ''''))" and "es \<equiv> [Go ''agent'']"
  shows "tight_config x_config" and "valid_trace x_config {} (s v, es)"
    and "only_high x_config {} x_agent es (s v)"
    and "releases x_config {} x_agent es (s v) = [Some (''net'', ''report'')]"
    and "release_bound x_config {} x_agent (secret_of x_config {} x_agent (s ''0'', es))
           (secret_of x_config {} x_agent (s ''1'', es))"
    and "s ''0'' \<noteq> s ''1''"
    and "\<not> ylow x_config {} (s v) (yrun x_config x_agent es (s v))"
proof -
  note example = sanitised_declassification_nonvacuous
  show "tight_config x_config" by (rule x_tight)
  show "valid_trace x_config {} (s v, es)" using example(1,2)[of v] by (simp add: valid_trace_def s_def)
  show "only_high x_config {} x_agent es (s v)" using example(4)[of v] by (simp add: es_def s_def)
  have rel: "releases x_config {} x_agent es (s v) = [Some (''net'', ''report'')]" for v
    unfolding s_def es_def x_run releases.simps x_last by (simp add: visible_def x_config_def)
  then show "releases x_config {} x_agent es (s v) = [Some (''net'', ''report'')]" .
  have "ylow x_config {} (s ''0'') (s ''1'')"
    unfolding s_def x_run
    by (auto simp: ylow_def ydom_view_def yobj_view_def x_state_def x_config_def fun_eq_iff)
  then show "release_bound x_config {} x_agent (secret_of x_config {} x_agent (s ''0'', es))
      (secret_of x_config {} x_agent (s ''1'', es))"
    using example(1)[of "''1''"] rel by (simp add: release_bound_def secret_of_def s_def)
  have "y_mem (s ''0'') ''vault'' \<noteq> y_mem (s ''1'') ''vault''" unfolding s_def x_run by (simp add: x_state_def)
  then show "s ''0'' \<noteq> s ''1''" by metis
  show "\<not> ylow x_config {} (s v) (yrun x_config x_agent es (s v))"
    using example(5)[of v] by (simp add: s_def es_def yrun_def)
qed

end
