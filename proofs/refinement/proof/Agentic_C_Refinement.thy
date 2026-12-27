(*
 * THM-11 for the C monitor: Agentic_Refinement.thy's assumptions hold of core.c, given what
 * Agentic_C_Plat.thy says about platform calls and Agentic_C_Outside.thy about everything else.
 *)

theory Agentic_C_Refinement
  imports Agentic_seL4.Agentic_Refinement Agentic_C_Boot Agentic_C_Outside
begin

setup \<open>Cached_Theory_Simproc.init_thy\<close>

section \<open>The C monitor is an implementation\<close>

text \<open>
  Every platform call in the step succeeds. The result about failures needs no such condition
  (\<open>stops\<close> is always true), because \<open>c_starts\<close> asks that a domain can always be suspended.
\<close>

definition c_works :: "sys_event \<Rightarrow> c_state \<Rightarrow> c_state \<Rightarrow> bool" where
  "c_works e c c' \<longleftrightarrow> plat_ok (c_plat c)"

theorem c_implements:
  fixes cf m pds rows n labels s T pool
  defines "g \<equiv> c_config cf labels (row s rows) (unat n) T"
  assumes start: "zeroed cf m s" and rows: "rows_ok s rows n"
    and acc: "all_accepted m (table_calls labels pds (row s rows) n) (c_init m s)"
    and tight: "tight_config g"
  shows "monitor_implementation g (c_limits cf pds n pool) (c_starts cf m pds rows n labels s)
    (\<lambda>v. (c_boot cf labels (row s rows) (unat n) T v, \<lambda>_. [])) (c_step cf m) (c_outside g cf m) (c_silent m)
    c_works (\<lambda>_ _ _. True) (c_rel g cf m pds n) (c_safe g cf m) (c_taint cf m) (c_held cf m) (c_runs cf m) c_seen c_recv"
proof -
  have cf: "c_cfg_ok cf" using start unfolding zeroed_def by blast
  have n: "unat n \<le> 32" using accepted_tables[OF start acc] unfolding holds_rows_def by blast
  show ?thesis
    unfolding g_def
  proof (unfold_locales, unfold fst_conv snd_conv c_works_def)
    show "tight_config (c_config cf labels (row s rows) (unat n) T)" using tight unfolding g_def .
  next
    fix c e assume "c_safe (c_config cf labels (row s rows) (unat n) T) cf m c" "by_monitor e"
    then show "\<exists>c'. c_step cf m e c c'" by (rule c_monitor_some)
  qed ((rule c_boot_objects(1)[OF cf n] c_boot_badges[OF cf n] refl c_config_any[OF cf n] c_starts_some[OF start rows acc]
      c_starts_rel[OF start rows] c_monitor_step c_monitor_safe c_outside_some c_outside_step c_outside_safe
      c_silent_step c_silent_safe c_rel_is_safe c_safe_held c_rel_taint c_rel_held c_rel_seen c_rel_received; assumption)+)
qed

section \<open>The main theorem\<close>

text \<open>
  A run of the C monitor from boot, with these events and these secret data, in which \<open>P\<close> holds at
  every request. Any number of steps that the model does not have can come between the events.
\<close>

definition c_run :: "c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> agentic_object_setup_C ptr \<Rightarrow> 32 word \<Rightarrow> 8 word \<Rightarrow>
    lifted_globals \<Rightarrow> tools \<Rightarrow> (sys_event \<Rightarrow> c_state \<Rightarrow> c_state \<Rightarrow> bool) \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event list \<Rightarrow>
    secrets \<Rightarrow> c_state \<Rightarrow> bool" where
  "c_run cf m pds rows n labels s T P prog es v c \<longleftrightarrow> (\<exists>a. c_starts cf m pds rows n labels s v a \<and>
    crun (c_silent m) (cstep (c_step cf m) (c_outside (c_config cf labels (row s rows) (unat n) T) cf m prog)) P es a c)"

text \<open>
  THM-11. The monitor is set up from a table that it accepts, and whose configuration is one that the
  confidentiality theorems allow (\<open>tight_config\<close>). \<open>T\<close> says how the tools answer and what the sanitisers let
  through. \<open>v\<close> and \<open>v'\<close> are secret data.

  \<^item> While every step fits the limits and every platform call succeeds, the taint and the capabilities of every
    domain are those of a model state in which I2 to I6 hold.
  \<^item> In every run, whatever fails and whatever is asked for, no domain that can run holds write or call on an
    object that its taint rules out.
  \<^item> Every domain ends with the same taint and the same capabilities, whatever the secret data are.
  \<^item> If two runs start with the same data within \<open>L\<close> and the sanitisers release the same, then every tool within
    \<open>L\<close> has acted on the same, and every domain whose taint is within \<open>L\<close> has been told the same.

  The last two are about runs that fit, in which every platform call succeeds. What a failure tells anyone is
  not covered. The definitions of \<open>Agentic_C_Outside.thy\<close> are assumptions about seL4, the agents and the tool
  servers.
\<close>

theorem c_monitor_refinement:
  fixes cf m pds rows n labels s T pool
  defines "g \<equiv> c_config cf labels (row s rows) (unat n) T" and "lim \<equiv> c_limits cf pds n pool"
    and "model \<equiv> \<lambda>v. (c_boot cf labels (row s rows) (unat n) T v, \<lambda>_. []) :: monitored"
    and "ends_in \<equiv> c_run cf m pds rows n labels s T"
  assumes start: "zeroed cf m s" and rows: "rows_ok s rows n"
    and acc: "all_accepted m (table_calls labels pds (row s rows) n) (c_init m s)"
    and tight: "tight_config g"
  shows "\<lbrakk> run_fits g lim prog es (see_run (model v)); ends_in c_works prog es v c \<rbrakk> \<Longrightarrow>
      \<exists>x. (\<forall>p. c_taint cf m c p = y_taint (see_run x) p) \<and>
        (\<forall>p k. c_held cf m c p k = map_option (\<lambda>a. (k_obj a, k_rights a)) (y_caps (see_run x) p k)) \<and>
        inv_cdt_revocable (fst x) \<and> inv_badge_unique (fst x) \<and> inv_rights_derived (fst x) \<and>
        inv_flow_admissible (fst x) \<and> inv_taint_monotonic (fst (model v)) (fst x)"
    and "\<lbrakk> ends_in (\<lambda>_ _ _. True) prog es v c; c_runs cf m c p; c_held cf m c p k = Some (y, R); outbound R \<rbrakk>
      \<Longrightarrow> clears (g_clear g y) (c_taint cf m c p)"
    and "\<lbrakk> never_copies prog; run_fits g lim prog es (see_run (model v)); ends_in c_works prog es v c; ends_in c_works prog es v' c' \<rbrakk>
      \<Longrightarrow> c_taint cf m c = c_taint cf m c' \<and> c_held cf m c = c_held cf m c'"
    and "\<lbrakk> never_copies prog; run_fits g lim prog es (see_run (model v)); ends_in c_works prog es v c; ends_in c_works prog es v' c';
          ylow g L (see_run (model v)) (see_run (model v'));
          releases g L prog es (see_run (model v)) = releases g L prog es (see_run (model v')) \<rbrakk>
      \<Longrightarrow> (\<forall>y. g_label g y \<subseteq> L \<longrightarrow> c_recv c y = c_recv c' y) \<and> (\<forall>p. c_taint cf m c p \<subseteq> L \<longrightarrow> c_seen c p = c_seen c' p)"
  unfolding g_def lim_def model_def ends_in_def c_run_def
  by (rule monitor_implementation.monitor_refinement[OF c_implements[OF start rows acc tight[unfolded g_def], where pool = pool]]; assumption)+

section \<open>The assumptions can be met\<close>

text \<open>
  The table of @{thm [source] set_up_witness} has a buffer that carries a label, served by the domain
  \<open>d1\<close>, and a sanitiser. The supervisor gives \<open>d1\<close> the right to read the buffer, and \<open>d1\<close> reads it. The run
  fits the limits, and the domain ends with the secret, whatever it is.
\<close>

definition w_reader :: "pd_id \<Rightarrow> program" where
  "w_reader p seen l caps = DRead 1"

definition w_events :: "sys_event list" where
  "w_events = [Ask (SGrant ''d1'' ''o'' {Read}), Go ''d1'']"

lemma w_config:
  fixes T
  defines "g \<equiv> c_config w_cfg 1 (row t_state t_rows) 2 T"
  shows "g_kind g ''o'' = Some Buffer" "g_label g ''o'' = {''l''}" "g_server g ''o'' = Some ''d1''"
    and "g_kind g x \<noteq> Some Tool"
proof -
  let ?z = "\<lparr>v_contents = \<lambda>_. '''', v_response = \<lambda>_. ''''\<rparr>"
  let ?b = "c_boot w_cfg 1 (row t_state t_rows) 2 T ?z"
  have o: "c_obj_name w_cfg (of_nat 0) = ''o''" and d: "c_pd_name w_cfg 1 = ''d1''" by (simp_all add: w_cfg_def)
  have l: "bits_to_label (c_lbl_name w_cfg) 1 = {''l''}"
    by (auto simp: bits_to_label_def w_cfg_def)
  obtain M where M: "m_objects ?b ''o'' = Some (described w_cfg 1 T ?z 0 (row t_state t_rows 0)\<lparr>o_mapped := M\<rparr>)"
    using c_boot_objects(3)[OF w_cfg_ok _, of 2 0 1 "row t_state t_rows" T ?z] unfolding o by auto
  show "g_kind g ''o'' = Some Buffer" "g_label g ''o'' = {''l''}" "g_server g ''o'' = Some ''d1''"
    unfolding g_def c_config_def cfg_some(1,2,4)[OF M] using t_table(3) l d
    by (simp_all add: described_def Let_def row_label_def to_server_def)
  show "g_kind g x \<noteq> Some Tool"
  proof (cases "m_objects ?b x")
    case (Some ob)
    then have "x \<in> dom (m_objects ?b)" by blast
    then obtain i :: nat where i: "i < 2" "x = c_obj_name w_cfg (of_nat i)"
      using c_boot_objects(2)[OF w_cfg_ok, of 2] by auto
    obtain M where "m_objects ?b x = Some (described w_cfg 1 T ?z i (row t_state t_rows i)\<lparr>o_mapped := M\<rparr>)"
      using c_boot_objects(3)[OF w_cfg_ok _ i(1), of 1 "row t_state t_rows" T ?z] unfolding i(2) by auto
    moreover have "i = 0 \<or> i = 1" using i(1) by auto
    ultimately show ?thesis unfolding g_def c_config_def using t_table(3,4) by (auto simp: cfg_some(1) described_def Let_def)
  qed (simp add: g_def c_config_def)
qed

lemma w_model_run:
  fixes d r T pool L
  defines "g \<equiv> c_config w_cfg 1 (row t_state t_rows) 2 T" and "lim \<equiv> c_limits w_cfg 2 2 pool"
  shows "run_fits g lim w_reader w_events (yboot d r)"
    and "y_seen (yrun g w_reader w_events (yboot d r)) ''d1'' = [Data [d ''o'']]"
    and "releases g L w_reader w_events (yboot d r) = [None, None]"
proof -
  note w = w_config[of T, folded g_def]
  have m: "''d1'' \<noteq> monitor_pd" by (simp add: monitor_pd_def)
  let ?c = "\<lparr>k_obj = ''o'', k_rights = {Read}, k_issued = {Read}, k_badge = None, k_line = []\<rparr>"
  let ?s = "ystep g w_reader (Ask (SGrant ''d1'' ''o'' {Read})) (yboot d r)"
  have s: "?s = (yboot d r)\<lparr>y_taint := (\<lambda>_. {})(''d1'' := {''l''}), y_caps := (\<lambda>_ _. None)(''d1'' := [1 \<mapsto> ?c]),
      y_next := (\<lambda>_. 1)(''d1'' := 2)\<rparr>"
    using w m by (simp add: leave_defs settle_def yboot_def is_mem_def unsafe_def issue_kcap_def add_kcap_def
        Agentic_Flow_System.raise_def cut_kcap_def client_def outbound_def Let_def fun_eq_iff numeral_2_eq_2)
  show "run_fits g lim w_reader w_events (yboot d r)"
  proof -
    have "''d1'' = c_pd_name w_cfg 1" "''o'' = c_obj_name w_cfg 0" by (simp_all add: w_cfg_def)
    then have "''d1'' \<in> l_doms lim" "''o'' \<in> l_reach lim ''d1''" unfolding lim_def c_limits_def by auto
    then show ?thesis unfolding w_events_def
      by (simp add: has_room_def mappable_def yboot_def w_reader_def lim_def c_limits_def)
  qed
  show "y_seen (yrun g w_reader w_events (yboot d r)) ''d1'' = [Data [d ''o'']]"
    unfolding w_events_def yrun_def fold.simps comp_apply id_apply s using w
    by (simp add: leave_defs settle_def yboot_def is_mem_def w_reader_def tell_def Agentic_Flow_System.raise_def Let_def)
  show "releases g L w_reader w_events (yboot d r) = [None, None]"
    unfolding w_events_def by (simp add: release_def visible_def w_reader_def)
qed

lemma w_boot_fields:
  assumes "\<And>i. i < 2 \<Longrightarrow> f (described w_cfg 1 T v i (row t_state t_rows i)) = h (c_obj_name w_cfg (of_nat i))"
    and "\<And>ob M. f (ob\<lparr>o_mapped := M\<rparr>) = f ob"
  shows "obj_field (c_boot w_cfg 1 (row t_state t_rows) 2 T v) e f x =
    (if \<exists>i < 2. x = c_obj_name w_cfg (of_nat i) then h x else e)"
proof (cases "\<exists>i < 2. x = c_obj_name w_cfg (of_nat i)")
  case True
  then obtain i :: nat where i: "i < 2" "x = c_obj_name w_cfg (of_nat i)" by blast
  obtain M where "m_objects (c_boot w_cfg 1 (row t_state t_rows) 2 T v) x = Some (described w_cfg 1 T v i (row t_state t_rows i)\<lparr>o_mapped := M\<rparr>)"
    using c_boot_objects(3)[OF w_cfg_ok _ i(1), of 1 "row t_state t_rows" T v] unfolding i(2) by auto
  then show ?thesis unfolding if_P[OF True] using assms(1)[OF i(1)] assms(2) i(2) by (simp add: obj_field_def)
next
  case False
  then have "m_objects (c_boot w_cfg 1 (row t_state t_rows) 2 T v) x = None"
    using c_boot_objects(2)[OF w_cfg_ok, of 2 1 "row t_state t_rows" T v] by (auto simp: domIff)
  then show ?thesis unfolding if_not_P[OF False] by (simp add: obj_field_def)
qed

lemma w_boot_see:
  "see_run (c_boot w_cfg 1 (row t_state t_rows) 2 T v, \<lambda>_. []) =
    yboot (\<lambda>x. if \<exists>i < 2. x = c_obj_name w_cfg (of_nat i) then v_contents v x else '''')
      (\<lambda>x. if \<exists>i < 2. x = c_obj_name w_cfg (of_nat i) then v_response v x else '''')"
proof -
  let ?b = "c_boot w_cfg 1 (row t_state t_rows) 2 T v"
  have "obj_field ?b '''' o_contents = (\<lambda>x. if \<exists>i < 2. x = c_obj_name w_cfg (of_nat i) then v_contents v x else '''')"
    "obj_field ?b '''' o_response = (\<lambda>x. if \<exists>i < 2. x = c_obj_name w_cfg (of_nat i) then v_response v x else '''')"
    by (rule ext, rule w_boot_fields; simp add: described_def Let_def)+
  then show ?thesis using booted_linked(2)[OF c_boot_objects(1)[OF w_cfg_ok] c_boot_badges[OF w_cfg_ok]] by simp
qed

theorem c_monitor_refinement_nonvacuous:
  "\<exists>cf m s rows. zeroed cf m s \<and> rows_ok s rows 2 \<and> all_accepted m (table_calls 1 2 (row s rows) 2) (c_init m s) \<and>
    never_copies w_reader \<and> (\<forall>T v pool. let g = c_config cf 1 (row s rows) 2 T; model = (\<lambda>v. (c_boot cf 1 (row s rows) 2 T v, \<lambda>_. [])) in
      tight_config g \<and> run_fits g (c_limits cf 2 2 pool) w_reader w_events (see_run (model v)) \<and>
      (\<exists>c. c_run cf m 2 rows 2 1 s T c_works w_reader w_events v c \<and> c_seen c ''d1'' = [Data [v_contents v ''o'']]) \<and>
      (\<forall>d. let v' = v\<lparr>v_contents := (v_contents v)(''o'' := d)\<rparr> in ylow g {} (see_run (model v)) (see_run (model v')) \<and>
        releases g {} w_reader w_events (see_run (model v)) = releases g {} w_reader w_events (see_run (model v'))))"
proof -
  have two: "unat (2 :: 32 word) = 2" by simp
  have cp: "never_copies w_reader" by (simp add: never_copies_def w_reader_def)
  have o: "''o'' = c_obj_name w_cfg (of_nat 0)" by (simp add: w_cfg_def)
  have at: "\<exists>i :: nat < 2. ''o'' = c_obj_name w_cfg (of_nat i)" using o by (intro exI[of _ 0]) simp
  let ?g = "\<lambda>T. c_config w_cfg 1 (row t_state t_rows) 2 T" and ?b = "\<lambda>T v. (c_boot w_cfg 1 (row t_state t_rows) 2 T v, \<lambda>_. [])"
  have fits: "run_fits (?g T) (c_limits w_cfg 2 2 pool) w_reader w_events (see_run (?b T v))" for T v pool
    unfolding w_boot_see by (rule w_model_run(1))
  have run: "\<exists>c. c_run w_cfg w_mon 2 t_rows 2 1 t_state T c_works w_reader w_events v c \<and> c_seen c ''d1'' = [Data [v_contents v ''o'']]" for T v
  proof -
    note imp = c_implements[OF t_table(1,2,6), unfolded two, OF c_table_tight, of T 0]
    note link = monitor_implementation.boot_linked[OF imp, of v] and conf = monitor_implementation.boot_cfg[OF imp, of v]
    obtain a where a: "c_starts w_cfg w_mon 2 t_rows 2 1 t_state v a" "plat_ok (c_plat a)"
      using c_starts_works[OF t_table(1,2,6), of v] by blast
    have rel: "c_rel (?g T) w_cfg w_mon 2 2 a (?b T v)" using c_starts_rel[OF t_table(1,2) a(1), of T] unfolding two .
    let ?e = "Ask (SGrant ''d1'' ''o'' {Read})"
    have safe: "c_safe (?g T) w_cfg w_mon a" by (rule c_rel_is_safe[OF rel])
    obtain b where b: "c_step w_cfg w_mon ?e a b" using c_monitor_some[OF safe, of ?e] by (auto simp: by_monitor_def)
    obtain c where c: "c_outside (?g T) w_cfg w_mon w_reader (Go ''d1'') b c"
      using c_outside_some[of "Go ''d1''" "?g T" w_cfg w_mon w_reader b] unfolding by_monitor_def by auto
    have "crun (c_silent w_mon) (cstep (c_step w_cfg w_mon) (c_outside (?g T) w_cfg w_mon w_reader)) c_works w_events a c"
      unfolding w_events_def crun.simps
      by (rule exI[of _ a], rule exI[of _ b], intro conjI, simp, simp add: cstep_def by_monitor_def b, simp add: c_works_def a(2),
          rule exI[of _ b], rule exI[of _ c], simp add: cstep_def by_monitor_def c)
    note cr = this
    then have r: "c_run w_cfg w_mon 2 t_rows 2 1 t_state T c_works w_reader w_events v c" unfolding c_run_def two using a(1) by blast
    have "c_rel (?g T) w_cfg w_mon 2 2 c (rrun w_reader w_events (?b T v))"
      by (rule monitor_implementation.crun_simulates[OF imp rel link conf fits cr])
    then have "c_seen c ''d1'' = y_seen (see_run (rrun w_reader w_events (?b T v))) ''d1''" by (rule c_rel_seen)
    also have "\<dots> = y_seen (yrun (?g T) w_reader w_events (see_run (?b T v))) ''d1''"
      using rrun_see(1)[OF link, of w_reader w_events] unfolding conf by simp
    also have "\<dots> = [Data [v_contents v ''o'']]" unfolding w_boot_see w_model_run(2) using at by simp
    finally show ?thesis using r by blast
  qed
  have low: "ylow (?g T) {} (see_run (?b T v)) (see_run (?b T (v\<lparr>v_contents := (v_contents v)(''o'' := d)\<rparr>)))" for T v d
    unfolding w_boot_see using w_config(2)[of T] by (auto simp: ylow_defs yboot_def fun_eq_iff)
  have rel: "releases (?g T) {} w_reader w_events (see_run (?b T v)) = releases (?g T) {} w_reader w_events (see_run (?b T v'))" for T v v'
    unfolding w_boot_see w_model_run(3) ..
  show ?thesis
    unfolding Let_def by (intro exI[of _ w_cfg] exI[of _ w_mon] exI[of _ t_state] exI[of _ t_rows] conjI allI)
      (rule t_table(1,2,6) cp c_table_tight fits run low rel)+
qed

end
