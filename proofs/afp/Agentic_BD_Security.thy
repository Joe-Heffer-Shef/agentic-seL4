(*
 * THM-09, and the run bound behind THM-08, as instances of the AFP's Abstract_BD_Security.
 *
 * The session Agentic_seL4 imports no library but HOL. This theory needs the AFP, so it is a
 * session of its own, and no registered theorem depends on it. docs/spec/proofs.md has the
 * conditions for the import.
 *)

theory Agentic_BD_Security
  imports Agentic_seL4.Agentic_Confidentiality Bounded_Deducibility_Security.Abstract_BD_Security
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
  \<^item> The trigger allows every trace, so a run may have supervisor requests and actions by any domain
    or tool. A second instance allows only those in which domains and tools above the observer act.

  Whether a sanitiser's filter is wise stays an assumption (C4). The bound says what was released,
  not that releasing it was right.
\<close>

type_synonym run_trace = "sys \<times> sys_event list"
type_synonym run_secret = "sys \<times> sys_event list \<times> (obj_id \<times> string) option list"

definition valid_trace :: "config \<Rightarrow> label \<Rightarrow> run_trace \<Rightarrow> bool" where
  "valid_trace g L \<equiv> \<lambda>(s, es). sys_ok g s \<and> callers_ok g L s"

definition secret_of :: "config \<Rightarrow> label \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> run_trace \<Rightarrow> run_secret" where
  "secret_of g L prog \<equiv> \<lambda>(s, es). (s, es, releases g L prog es s)"

definition observed where
  "observed g L prog \<equiv> \<lambda>(s, es). (es, low_views g L prog es s)"

definition release_bound :: "config \<Rightarrow> label \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> run_secret \<Rightarrow> run_secret \<Rightarrow> bool" where
  "release_bound g L prog \<equiv> \<lambda>(s, es, rs) (t, es', rs').
     es' = es \<and> rs' = rs \<and> sys_ok g t \<and> ylow g L s t \<and> releases g L prog es t = rs'"

section \<open>Every run\<close>

text \<open>
  THM-09 compares the ends of two runs. An observer sees every state on the way, so it is applied
  to each prefix of the run.
\<close>

lemma releases_take: "releases g L prog (take n es) s = take n (releases g L prog es s)"
proof (induction es arbitrary: n s)
  case (Cons e es)
  then show ?case by (cases n) simp_all
qed simp

lemma run_bounded:
  assumes "tight_config g" "sys_ok g s" "sys_ok g t" "ylow g L s t" "callers_ok g L s"
    and same: "releases g L prog es s = releases g L prog es t"
  shows "low_views g L prog es s = low_views g L prog es t"
proof -
  have "ylow g L (yrun g prog (take n es) s) (yrun g prog (take n es) t)" for n
    by (rule dynamic_confidentiality[OF assms(1-5)]) (simp add: releases_take same)
  then show ?thesis by (simp add: low_views_def low_view_eq del: upt_Suc)
qed

global_interpretation any_run: Abstract_BD_Security
  where validSystemTrace = "valid_trace g L"
    and V = "secret_of g L prog"
    and O = "observed g L prog"
    and B = "release_bound g L prog"
    and TT = "\<lambda>_. True"
  for g L prog .

theorem any_run_bd_secure:
  assumes "tight_config g"
  shows "any_run.secure g L prog"
  unfolding any_run.secure_def
proof (intro allI impI, elim conjE)
  fix tr v v'
  assume valid: "valid_trace g L tr" and bound: "release_bound g L prog v v'" and v: "secret_of g L prog tr = v"
  obtain s es where tr: "tr = (s, es)" by (cases tr)
  have s: "sys_ok g s" "callers_ok g L s" using valid by (simp_all add: tr valid_trace_def)
  obtain t es' rs where v': "v' = (t, es', rs)" by (cases v')
  have eq: "es' = es" "rs = releases g L prog es s" and t: "sys_ok g t" and low: "ylow g L s t"
    and same: "releases g L prog es s = releases g L prog es t"
    using bound unfolding v[symmetric] v' tr release_bound_def secret_of_def by simp_all
  have "observed g L prog (t, es) = observed g L prog tr"
    using run_bounded[OF assms s(1) t low s(2) same] by (simp add: observed_def tr)
  moreover have "valid_trace g L (t, es)" using t callers_ylow[OF s(2) low] by (simp add: valid_trace_def)
  moreover have "secret_of g L prog (t, es) = v'" using same by (simp add: v' eq secret_of_def)
  ultimately show "\<exists>tr1. valid_trace g L tr1 \<and> observed g L prog tr1 = observed g L prog tr \<and>
      secret_of g L prog tr1 = v'" by blast
qed

section \<open>Runs of domains above the observer\<close>

text \<open>
  The run bound behind THM-08. Only the trigger differs, and it allows fewer traces, so this is a
  special case.
\<close>

global_interpretation sanitiser: Abstract_BD_Security
  where validSystemTrace = "valid_trace g L"
    and V = "secret_of g L prog"
    and O = "observed g L prog"
    and B = "release_bound g L prog"
    and TT = "\<lambda>(s, es). only_high g L prog es s"
  for g L prog .

corollary sanitiser_bd_secure:
  assumes "tight_config g"
  shows "sanitiser.secure g L prog"
  using any_run_bd_secure[OF assms] unfolding any_run.secure_def sanitiser.secure_def by blast

section \<open>Non-vacuity\<close>

text \<open>
  A whole run of the example system from boot. The supervisor grants, mints and declassifies. The
  agent acts while the observer can see it, reads a secret, and then reports through the sanitiser.
  The report is released, the observer sees a change, and the bound relates two different secrets.
\<close>

lemma any_run_bd_secure_nonvacuous:
  fixes v
  defines "s \<equiv> \<lambda>v. yboot (x_data v) (\<lambda>_. '''')" and "es \<equiv> x_before @ [Go ''agent'']"
  shows "tight_config x_config" and "valid_trace x_config {} (s v, es)"
    and "Ask (SGrant ''agent'' ''vault'' {Read}) \<in> set es"
    and "es ! 1 = Go ''agent''" and "y_taint (yrun x_config x_agent (take 1 es) (s v)) ''agent'' \<subseteq> {}"
    and "releases x_config {} x_agent es (s v) = [None, None, None, None, None, None, Some (''net'', ''report'')]"
    and "release_bound x_config {} x_agent (secret_of x_config {} x_agent (s ''0'', es))
           (secret_of x_config {} x_agent (s ''1'', es))"
    and "s ''0'' \<noteq> s ''1''"
    and "\<not> ylow x_config {} (yrun x_config x_agent x_before (s v)) (yrun x_config x_agent es (s v))"
proof -
  note example = dynamic_confidentiality_nonvacuous
  show "tight_config x_config" by (rule x_tight)
  show "valid_trace x_config {} (s v, es)" by (simp add: valid_trace_def s_def sys_ok_boot callers_boot)
  show "Ask (SGrant ''agent'' ''vault'' {Read}) \<in> set es" "es ! 1 = Go ''agent''"
    by (simp_all add: es_def x_before_def)
  have "yrun x_config x_agent (take 1 es) (s v) = x_state v {} x_caps1 2 [] [] {7} {}"
    unfolding s_def x0 x1[symmetric] by (simp add: es_def x_before_def yrun_def del: ystep.simps)
  then show "y_taint (yrun x_config x_agent (take 1 es) (s v)) ''agent'' \<subseteq> {}" by (simp add: x_state_def)
  show "releases x_config {} x_agent es (s v) = [None, None, None, None, None, None, Some (''net'', ''report'')]"
    unfolding s_def es_def x_before_def append.simps releases.simps x0 x1 x2 x3 x4 x5 x6 x_last
    by (simp add: release_def visible_def x_step_defs)
  show "release_bound x_config {} x_agent (secret_of x_config {} x_agent (s ''0'', es))
      (secret_of x_config {} x_agent (s ''1'', es))"
    using example(1,3) by (simp add: release_bound_def secret_of_def s_def es_def)
  show "s ''0'' \<noteq> s ''1''" using example(1) by (simp add: s_def)
  show "\<not> ylow x_config {} (yrun x_config x_agent x_before (s v)) (yrun x_config x_agent es (s v))"
    using sanitised_declassification_nonvacuous(5)[of v] by (simp add: s_def es_def yrun_def del: ystep.simps)
qed

text \<open>
  For the special case, the run starts after the supervisor's last request.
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
