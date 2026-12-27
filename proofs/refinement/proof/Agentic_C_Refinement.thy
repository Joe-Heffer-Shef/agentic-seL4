(*
 * THM-11, THM-16 and THM-17: what is proved about whole runs of the C monitor. The definitions in
 * Agentic_C_Plat.thy and Agentic_C_Outside.thy are assumptions about the platform layer, seL4, the
 * agents and the tool servers.
 *)

theory Agentic_C_Refinement
  imports Agentic_C_Example
begin

setup \<open>Cached_Theory_Simproc.init_thy\<close>

hide_const (open) com.Call

section \<open>THM-11: the C monitor does what the model does\<close>

text \<open>The taint, capabilities and observations of every domain, and what each tool has acted on, are those of \<open>y\<close>.\<close>

definition c_shows :: "system \<Rightarrow> c_state \<Rightarrow> sys \<Rightarrow> bool" where
  "c_shows i c y \<longleftrightarrow> (\<forall>p. c_taint (i_names i) (i_mon i) c p = y_taint y p) \<and>
    (\<forall>p k. c_held (i_names i) (i_mon i) c p k = map_option (\<lambda>a. (k_obj a, k_rights a)) (y_caps y p k)) \<and>
    (\<forall>p. c_seen c p = y_seen y p) \<and> (\<forall>x. c_recv c x = y_recv y x)"

text \<open>I2 to I6, for a state that the model reaches from \<open>s\<close>.\<close>

definition model_invariants :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "model_invariants s t \<longleftrightarrow> inv_cdt_revocable t \<and> inv_badge_unique t \<and> inv_rights_derived t \<and> inv_flow_admissible t \<and>
    inv_taint_monotonic s t"

text \<open>
  \<open>c\<close> is any state that the C monitor can reach from boot with these events, if each fits its limits and every
  platform call succeeds. The model that takes the same steps shows the same, and its invariants hold.
  The definitions of \<open>Agentic_C_Outside.thy\<close> are assumptions about seL4, the agents and the tool servers.
\<close>

theorem c_monitor_refinement:
  fixes i :: system and prog :: "pd_id \<Rightarrow> program" and es :: "sys_event list" and v :: secrets and c :: c_state and pool :: nat
  assumes "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v))"
    and "c_run i c_works prog es v c"
  shows "c_shows i c (see_run (rrun prog es (model_of i v)))"
    and "model_invariants (fst (model_of i v)) (fst (rrun prog es (model_of i v)))"
proof -
  note rel = c_run_rel[OF assms]
  show "c_shows i c (see_run (rrun prog es (model_of i v)))"
    unfolding c_shows_def using c_rel_taint[OF rel] c_rel_held[OF rel] c_rel_seen[OF rel] c_rel_received[OF rel] by blast
  obtain a where a: "boots i v a" by (rule c_run_ends[OF assms(2)])
  have steps: "steps (fst (model_of i v)) (fst (rrun prog es (model_of i v)))" by (rule rrun_steps)
  then have r: "reachable (fst (rrun prog es (model_of i v)))"
    using monitor_implementation.boot_booted[OF c_implements[OF a]] unfolding reachable_def by blast
  show "model_invariants (fst (model_of i v)) (fst (rrun prog es (model_of i v)))"
    unfolding model_invariants_def
    using cdt_revocability[OF r] badge_uniqueness[OF r] rights_monotonic[OF r] flow_admissibility[OF r] taint_monotonic[OF steps] by blast
qed

section \<open>THM-16: no failure opens a way out\<close>

text \<open>
  This is about every run, whatever is asked for and whichever platform calls fail. No domain can write to or
  call an object that its taint rules out.
\<close>

theorem c_monitor_confined:
  fixes i :: system and prog :: "pd_id \<Rightarrow> program" and es :: "sys_event list" and v :: secrets and c :: c_state
    and p :: pd_id and k :: nat and x :: obj_id and R :: "right set"
  assumes "c_run i c_any prog es v c"
    and "c_usable i c p k = Some (x, R)"
    and "outbound R"
  shows "clears (g_clear (config_of i) x) (c_taint (i_names i) (i_mon i) c p)"
proof -
  obtain a where a: "boots i v a" and ends: "\<exists>a. c_starts (i_names i) (i_mon i) (i_pds i) (i_rows i) (i_count i) (i_labels i) (i_mem i) v a \<and>
    crun (c_silent (i_mon i)) (cstep (c_step (i_names i) (i_mon i)) (c_outside (config_of i) (i_names i) (i_mon i) prog)) c_any es a c"
    by (rule c_run_ends[OF assms(1)])
  have run: "c_runs (i_names i) (i_mon i) c p" and held: "c_held (i_names i) (i_mon i) c p k = Some (x, R)"
    using assms(2) unfolding c_usable_def by (auto split: if_splits)
  show ?thesis
    by (rule c_safe_held[OF monitor_implementation.run_safe[OF c_implements[OF a] ends] run held assms(3)])
qed

section \<open>THM-17: nothing leaks except through a sanitiser\<close>

text \<open>
  All that can be seen at \<open>L\<close>: the contents and messages of each object whose label is within \<open>L\<close>, and
  the taint, capabilities and observations of each domain whose taint is.
\<close>

definition c_low :: "system \<Rightarrow> label \<Rightarrow> c_state \<Rightarrow>
    (obj_id \<Rightarrow> (string \<times> string list \<times> string \<times> message list \<times> message list) option) \<times>
    (pd_id \<Rightarrow> (label \<times> (nat \<Rightarrow> (obj_id \<times> right set) option) \<times> obs list) option)" where
  "c_low i L c = (c_view (config_of i) (i_names i) (i_mon i) c L,
    \<lambda>p. if c_taint (i_names i) (i_mon i) c p \<subseteq> L
      then Some (c_taint (i_names i) (i_mon i) c p, c_held (i_names i) (i_mon i) c p, c_seen c p) else None)"

text \<open>
  Two runs with the same events, in systems that differ only in their secret data. The table is one that the
  confidentiality theorems allow, both runs fit the limits, and every platform call succeeds.
  If the data within \<open>L\<close> are the same at boot, and the sanitisers release the same to what is within \<open>L\<close>, then
  all that can be seen at \<open>L\<close> is the same at the end. What a failure tells anyone is not covered.
\<close>

theorem c_monitor_confidentiality:
  fixes i :: system and prog :: "pd_id \<Rightarrow> program" and es :: "sys_event list" and v v' :: secrets and c c' :: c_state
    and L :: label and pool :: nat
  assumes "tight_config (config_of i)"
    and "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v))"
    and "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v'))"
    and "c_run i c_works prog es v c"
    and "c_run i c_works prog es v' c'"
    and "ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v'))"
    and "releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))"
  shows "c_low i L c = c_low i L c'"
proof -
  note rel = c_run_rel[OF assms(2,4)] and rel' = c_run_rel[OF assms(3,5)]
  obtain a where a: "boots i v a" by (rule c_run_ends[OF assms(4)])
  note low = monitor_implementation.run_low[OF c_implements[OF a] assms(1,6,7)]
  let ?x = "see_run (rrun prog es (model_of i v))" and ?y = "see_run (rrun prog es (model_of i v'))"
  have "yobj_view (config_of i) L ?x = yobj_view (config_of i) L ?y" using low unfolding ylow_def by blast
  moreover have "(if y_taint ?x p \<subseteq> L then Some (y_taint ?x p, \<lambda>k. map_option (\<lambda>a. (k_obj a, k_rights a)) (y_caps ?x p k), y_seen ?x p) else None) =
      (if y_taint ?y p \<subseteq> L then Some (y_taint ?y p, \<lambda>k. map_option (\<lambda>a. (k_obj a, k_rights a)) (y_caps ?y p k), y_seen ?y p) else None)" for p
  proof (cases "y_taint ?x p \<subseteq> L")
    case True
    show ?thesis unfolding ylow_dom[OF low True] ..
  next
    case False
    then have "\<not> y_taint ?y p \<subseteq> L" using ylow_high[OF low] by blast
    then show ?thesis unfolding if_not_P[OF False] by (rule if_not_P[symmetric])
  qed
  ultimately show ?thesis
    unfolding c_low_def c_view_see[OF rel] c_view_see[OF rel'] c_rel_taint[OF rel] c_rel_taint[OF rel']
      c_rel_held[OF rel, abs_def] c_rel_held[OF rel', abs_def] c_rel_seen[OF rel] c_rel_seen[OF rel']
    by (simp only:)
qed

text \<open>
  This needs no condition on labels. If no agent tries to copy a capability, every domain ends with the same taint
  and the same capabilities, whatever the secret data are, and it is enough that one of the runs fits.
\<close>

theorem c_monitor_same_authority:
  assumes "never_copies prog" and "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v))"
    and "c_run i c_works prog es v c" and "c_run i c_works prog es v' c'"
  shows "c_taint (i_names i) (i_mon i) c = c_taint (i_names i) (i_mon i) c' \<and> c_held (i_names i) (i_mon i) c = c_held (i_names i) (i_mon i) c'"
proof (rule c_run_ends[OF assms(3)], rule c_run_ends[OF assms(4)])
  fix a a'
  assume a: "boots i v a" and ends: "\<exists>a. c_starts (i_names i) (i_mon i) (i_pds i) (i_rows i) (i_count i) (i_labels i) (i_mem i) v a \<and>
      crun (c_silent (i_mon i)) (cstep (c_step (i_names i) (i_mon i)) (c_outside (config_of i) (i_names i) (i_mon i) prog)) c_works es a c"
    and ends': "\<exists>a. c_starts (i_names i) (i_mon i) (i_pds i) (i_rows i) (i_count i) (i_labels i) (i_mem i) v' a \<and>
      crun (c_silent (i_mon i)) (cstep (c_step (i_names i) (i_mon i)) (c_outside (config_of i) (i_names i) (i_mon i) prog)) c_works es a c'"
  show ?thesis by (rule monitor_implementation.monitor_refinement(3)[OF c_implements[OF a] assms(1,2) ends ends'])
qed

section \<open>The conditions can be met\<close>

text \<open>\<open>d1\<close> reads the secret, and tells the sanitiser something. The run fits the limits and every platform call succeeds.\<close>

theorem c_monitor_refinement_nonvacuous:
  "\<exists>i pool prog es v c p x. run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    c_run i c_works prog es v c \<and> Data [v_contents v x] \<in> set (c_seen c p) \<and> v_contents v x \<noteq> '''' \<and>
    c_taint (i_names i) (i_mon i) c p \<noteq> {}"
proof -
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  obtain c where c: "c_run (w_sys 2) c_works (w_reports id) (w_events False) (w_data ''0'') c" using w_run by blast
  have "v_contents (w_data ''0'') ''o'' = ''0''" "i_names (w_sys 2) = w_cfg" "i_mon (w_sys 2) = w_mon"
    by (simp_all add: w_data_def w_sys_def)
  then show ?thesis using w_reports_fit[OF n, of id "''0''"] c w_reports_c(1,2)[OF n c] unfolding w_sys_see[OF n, symmetric]
    by (intro exI[of _ "w_sys 2"] exI[of _ 1] exI[of _ "w_reports id"] exI[of _ "w_events False"] exI[of _ "w_data ''0''"] exI[of _ c]
        exI[of _ "''d1''"] exI[of _ "''o''"]) (simp del: fst_conv)
qed

theorem c_monitor_confined_nonvacuous:
  "\<exists>i prog es v c p k x R. c_run i c_any prog es v c \<and> c_usable i c p k = Some (x, R) \<and> outbound R \<and>
    c_taint (i_names i) (i_mon i) c p \<noteq> {}"
proof -
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  obtain c where c: "c_run (w_sys 2) c_works (w_reports id) (w_events False) (w_data ''0'') c" using w_run by blast
  have i: "i_names (w_sys 2) = w_cfg" "i_mon (w_sys 2) = w_mon" by (simp_all add: w_sys_def)
  have "c_taint (i_names (w_sys 2)) (i_mon (w_sys 2)) c ''d1'' \<noteq> {}" using w_reports_c(1)[OF n c] by (simp add: i)
  moreover have "outbound {Call}" by (simp add: outbound_def)
  ultimately show ?thesis using c_run_any[OF c] w_reports_c(5)[OF n c, of 2] by blast
qed

lemma w_tight: "tight_config (w_config False)"
  unfolding tight_config_def open_sanitisers_def covering_buffers_def by (auto simp: w_config_def split: if_splits)

lemma w_boot_low: "ylow (w_config t) {} (w_boot d) (w_boot d')"
  unfolding w_boot_def by (rule ylow_boot) (auto simp: w_config_def split: if_splits)

theorem c_monitor_confidentiality_nonvacuous:
  "\<exists>i L pool prog es v v' c c' p. tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    c_run i c_works prog es v c \<and> c_run i c_works prog es v' c' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v')) \<and>
    c_seen c p \<noteq> c_seen c' p"
proof -
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  let ?p = "w_reports (\<lambda>_. ''done'')" and ?es = "w_events False"
  obtain c where c: "c_run (w_sys 2) c_works ?p ?es (w_data ''0'') c" using w_run by blast
  obtain c' where c': "c_run (w_sys 2) c_works ?p ?es (w_data ''1'') c'" using w_run by blast
  show ?thesis
    by (intro exI[of _ "w_sys 2"] exI[of _ "{}"] exI[of _ 1] exI[of _ ?p] exI[of _ ?es] exI[of _ "w_data ''0''"] exI[of _ "w_data ''1''"]
        exI[of _ c] exI[of _ c'] exI[of _ "''d1''"])
      (unfold w_sys_see[OF n] w_reports_releases, intro conjI w_tight w_reports_fit[OF n] c c' w_boot_low refl,
        simp add: w_reports_c(2)[OF n c] w_reports_c(2)[OF n c'])
qed

end
