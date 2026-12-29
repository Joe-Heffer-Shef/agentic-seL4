(*
 * The same for the theorems about the C monitor as Agentic_Checks.thy for the others: it restates
 * THM-11, THM-16, THM-17 and THM-18 and their witnesses in full, and shows that each is false without any
 * one of its hypotheses.
 *
 * proofs/audit.py requires all of these. Change the statements only with human review.
 *)

theory Agentic_C_Checks
  imports Agentic_C_Kernel
begin

setup \<open>Cached_Theory_Simproc.init_thy\<close>

hide_const (open) com.Call

section \<open>THM-11\<close>

lemma check_c_monitor_refinement:
  fixes i :: system and prog :: "pd_id \<Rightarrow> program" and es :: "sys_event list" and v :: secrets and c :: c_state and pool :: nat
  assumes "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v))"
    and "c_run i c_works prog es v c"
  shows "c_shows i c (see_run (rrun prog es (model_of i v)))"
    and "model_invariants (fst (model_of i v)) (fst (rrun prog es (model_of i v)))"
  by (fact c_monitor_refinement[OF assms])+

lemma check_c_monitor_refinement_nonvacuous:
  "\<exists>i pool prog es v c p x. run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    c_run i c_works prog es v c \<and> Data [v_contents v x] \<in> set (c_seen c p) \<and> v_contents v x \<noteq> '''' \<and>
    c_taint (i_names i) (i_mon i) c p \<noteq> {}"
  by (fact c_monitor_refinement_nonvacuous)

text \<open>A right for a domain that does not exist. The model issues it and the C monitor does not.\<close>

lemma needed_fits:
  "\<not> (\<forall>i prog es v c. c_run i c_works prog es v c \<longrightarrow> (c_shows i c (see_run (rrun prog es (model_of i v))) \<and>
    model_invariants (fst (model_of i v)) (fst (rrun prog es (model_of i v)))))"
proof
  assume all: "\<forall>i prog es v c. c_run i c_works prog es v c \<longrightarrow> (c_shows i c (see_run (rrun prog es (model_of i v))) \<and>
    model_invariants (fst (model_of i v)) (fst (rrun prog es (model_of i v))))"
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  let ?es = "[Ask (SGrant ''zz'' ''o'' {Read})]"
  obtain c where "c_run (w_sys 2) c_works (w_reports id) ?es (w_data ''0'') c" using w_run by blast
  then have "c_shows (w_sys 2) c (yrun (w_config False) (w_reports id) ?es (w_boot ''0''))"
    using all unfolding w_sys_see(3)[OF n, symmetric] by blast
  then have "c_held w_cfg w_mon c ''zz'' 1 =
      map_option (\<lambda>a. (k_obj a, k_rights a)) (y_caps (yrun (w_config False) (w_reports id) ?es (w_boot ''0'')) ''zz'' 1)"
    unfolding c_shows_def w_sys_def by simp
  moreover have "c_held w_cfg w_mon c ''zz'' 1 = None" by (simp add: c_held_def c_pd_def w_cfg_def)
  moreover have "y_caps (yrun (w_config False) (w_reports id) ?es (w_boot ''0'')) ''zz'' 1 \<noteq> None"
    by (simp add: yrun_def leave_defs settle_def is_mem_def w_fields monitor_pd_def Let_def unsafe_def outbound_def issue_kcap_def
        Agentic_Flow_System.raise_def add_kcap_def take_back_def w_boot_def yboot_def)
  ultimately show False by simp
qed

text \<open>Any state at all, such as one in which every domain has been told something at boot.\<close>

lemma needed_run:
  "\<not> (\<forall>i pool prog es v c. run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<longrightarrow>
    (c_shows i c (see_run (rrun prog es (model_of i v))) \<and>
      model_invariants (fst (model_of i v)) (fst (rrun prog es (model_of i v)))))"
proof
  assume all: "\<forall>i pool prog es v c. run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<longrightarrow>
    (c_shows i c (see_run (rrun prog es (model_of i v))) \<and> model_invariants (fst (model_of i v)) (fst (rrun prog es (model_of i v))))"
  fix a :: c_state
  have "c_shows i (a\<lparr>c_seen := h\<rparr>) (see_run (rrun prog [] (model_of i v)))" for i h prog v
    using all[rule_format, of i 0 prog "[]" v] by simp
  from this[of _ "\<lambda>_. []"] this[of _ "\<lambda>_. [Done]"] show False unfolding c_shows_def by fastforce
qed

section \<open>THM-16\<close>

lemma check_c_monitor_confined:
  fixes i :: system and prog :: "pd_id \<Rightarrow> program" and es :: "sys_event list" and v :: secrets and c :: c_state
    and p :: pd_id and k :: nat and x :: obj_id and R :: "right set"
  assumes "c_run i c_any prog es v c"
    and "c_usable i c p k = Some (x, R)"
    and "outbound R"
  shows "clears (g_clear (config_of i) x) (c_taint (i_names i) (i_mon i) c p)"
  by (fact c_monitor_confined[OF assms])+

lemma check_c_monitor_confined_nonvacuous:
  "\<exists>i prog es v c p k x R. c_run i c_any prog es v c \<and> c_usable i c p k = Some (x, R) \<and> outbound R \<and>
    c_taint (i_names i) (i_mon i) c p \<noteq> {}"
  by (fact c_monitor_confined_nonvacuous)

text \<open>
  A state that belongs to another system, in which the sanitiser that \<open>d1\<close> can call does not exist. An object that does
  not exist takes nothing.
\<close>

lemma w_empty: "g_clear (config_of (w_sys 0)) x = Some {}"
  by (simp add: config_of_def w_sys_def c_config_def c_boot_def cfg_def obj_field_def init_state_def)

lemma needed_confined_run:
  "\<not> (\<forall>i c p k x R. (c_usable i c p k = Some (x, R)) \<and> outbound R \<longrightarrow>
    clears (g_clear (config_of i) x) (c_taint (i_names i) (i_mon i) c p))"
proof
  assume all: "\<forall>i c p k x R. (c_usable i c p k = Some (x, R)) \<and> outbound R \<longrightarrow>
    clears (g_clear (config_of i) x) (c_taint (i_names i) (i_mon i) c p)"
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  obtain c where c: "c_run (w_sys 2) c_works (w_reports id) (w_events False) (w_data ''0'') c" using w_run by blast
  have "clears (g_clear (config_of (w_sys 0)) (w_end False)) (c_taint (i_names (w_sys 0)) (i_mon (w_sys 0)) c ''d1'')"
    by (rule all[rule_format, OF conjI[OF w_reports_c(5)[OF n c]]]) (simp add: outbound_def)
  then show False unfolding w_empty using w_reports_c(1)[OF n c] by (simp add: w_sys_def clears_def)
qed

text \<open>\<open>d1\<close> has read the buffer, which takes nothing with a label. It may not write to it, and cannot.\<close>

lemma needed_usable:
  "\<not> (\<forall>i prog es v c p x R. c_run i c_any prog es v c \<and> outbound R \<longrightarrow>
    clears (g_clear (config_of i) x) (c_taint (i_names i) (i_mon i) c p))"
proof
  assume all: "\<forall>i prog es v c p x R. c_run i c_any prog es v c \<and> outbound R \<longrightarrow>
    clears (g_clear (config_of i) x) (c_taint (i_names i) (i_mon i) c p)"
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  obtain c where c: "c_run (w_sys 2) c_works (w_reports id) (w_events False) (w_data ''0'') c" using w_run by blast
  have "clears (g_clear (config_of (w_sys 2)) ''o'') (c_taint (i_names (w_sys 2)) (i_mon (w_sys 2)) c ''d1'')"
    by (rule all[rule_format, of _ _ _ _ _ "{Write}"]) (use c_run_any[OF c] in \<open>simp add: outbound_def\<close>)
  then show False unfolding w_sys_see(1)[OF n] w_fields using w_reports_c(1)[OF n c] by (simp add: w_sys_def clears_def)
qed

lemma needed_outbound:
  "\<not> (\<forall>i prog es v c p k x R. c_run i c_any prog es v c \<and> (c_usable i c p k = Some (x, R)) \<longrightarrow>
    clears (g_clear (config_of i) x) (c_taint (i_names i) (i_mon i) c p))"
proof
  assume all: "\<forall>i prog es v c p k x R. c_run i c_any prog es v c \<and> (c_usable i c p k = Some (x, R)) \<longrightarrow>
    clears (g_clear (config_of i) x) (c_taint (i_names i) (i_mon i) c p)"
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  obtain c where c: "c_run (w_sys 2) c_works (w_reports id) (w_events False) (w_data ''0'') c" using w_run by blast
  have "clears (g_clear (config_of (w_sys 2)) ''o'') (c_taint (i_names (w_sys 2)) (i_mon (w_sys 2)) c ''d1'')"
    by (rule all[rule_format, OF conjI[OF c_run_any[OF c] w_reports_c(4)[OF n c]]])
  then show False unfolding w_sys_see(1)[OF n] w_fields using w_reports_c(1)[OF n c] by (simp add: w_sys_def clears_def)
qed

section \<open>THM-17\<close>

lemma check_c_monitor_confidentiality:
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
  by (fact c_monitor_confidentiality[OF assms])+

lemma check_c_monitor_confidentiality_nonvacuous:
  "\<exists>i L pool prog es v v' c c' p. tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    c_run i c_works prog es v c \<and> c_run i c_works prog es v' c' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v')) \<and>
    c_seen c p \<noteq> c_seen c' p"
  by (fact c_monitor_confidentiality_nonvacuous)

lemma c_low_recv:
  assumes "c_low i L c = c_low i L c'" "g_label (config_of i) x \<subseteq> L"
  shows "c_recv c x = c_recv c' x"
proof -
  have "c_view (config_of i) (i_names i) (i_mon i) c L x = c_view (config_of i) (i_names i) (i_mon i) c' L x"
    using assms(1) unfolding c_low_def by simp
  then show ?thesis using assms(2) unfolding c_view_def by (auto split: option.splits)
qed

lemma w_end_low: "n = (if t then 3 else 2) \<Longrightarrow> g_label (config_of (w_sys n)) (w_end t) \<subseteq> {}"
  by (simp add: w_sys_see(1) w_end_def w_fields)

text \<open>The tool may be sent anything, and carries no label. \<open>d1\<close> sends it the secret.\<close>

lemma needed_tight:
  "\<not> (\<forall>i L pool prog es v v' c c'. run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    c_run i c_works prog es v c \<and> c_run i c_works prog es v' c' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (c_low i L c = c_low i L c'))"
proof
  assume all: "\<forall>i L pool prog es v v' c c'. run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    c_run i c_works prog es v c \<and> c_run i c_works prog es v' c' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (c_low i L c = c_low i L c')"
  have n: "(3 :: 32 word) = (if True then 3 else 2)" by simp
  obtain c where c: "c_run (w_sys 3) c_works (w_reports id) (w_events True) (w_data ''0'') c" using w_run by blast
  obtain c' where c': "c_run (w_sys 3) c_works (w_reports id) (w_events True) (w_data ''1'') c'" using w_run by blast
  have "c_low (w_sys 3) {} c = c_low (w_sys 3) {} c'"
    by (rule all[rule_format, of _ 1 "w_reports id" "w_events True" "w_data ''0''" "w_data ''1''"], unfold w_sys_see[OF n] w_reports_releases, intro conjI w_reports_fit[OF n] c c' w_boot_low, simp)
  from c_low_recv[OF this w_end_low[OF n]] show False using w_reports_c(3)[OF n c] w_reports_c(3)[OF n c'] by simp
qed

text \<open>
  \<open>d1\<close> copies a capability if the secret is 0. The model allows that and seL4 does not. The sanitiser then
  releases the same in both runs of the model, but not in the C monitor's.
\<close>

definition w_copies :: "pd_id \<Rightarrow> program" where
  "w_copies p seen l caps = (if seen = [] then DRead 1 else if seen = [Data [''0'']] then DCopy 2 {Call}
    else if seen = [Data [''1'']] then DRead 1 else DCall 2 (if Refused \<in> set seen then ''y'' else ''x'') False)"

definition no_copies :: "(pd_id \<Rightarrow> program) \<Rightarrow> pd_id \<Rightarrow> program" where
  "no_copies prog p seen l caps = (case prog p seen l caps of DCopy k R \<Rightarrow> DRead 0 | a \<Rightarrow> a)"

lemma c_run_no_copies: "c_run i P (no_copies prog) = c_run i P prog"
proof -
  have "dom_does g cf m p (no_copies prog p h l cs) c = dom_does g cf m p (prog p h l cs) c" for g cf m p h l cs c
    unfolding no_copies_def by (cases "prog p h l cs") (simp_all add: c_slot_def split: option.split)
  then have "c_outside g cf m (no_copies prog) = c_outside g cf m prog" for g cf m
    unfolding c_outside_def by (intro ext) (simp split: sys_event.split)
  then show ?thesis unfolding c_run_def by (intro ext) simp
qed

definition w_copying :: "sys_event list" where
  "w_copying = w_asks False @ [Go ''d1'', Go ''d1'', Go ''d1'']"

lemma w_copies_0:
  "yrun (w_config False) (no_copies w_copies) w_copying (w_boot ''0'') = w_given ''0'' ''o1'' [Data [''0''], Refused, Data [''delivered'']] [''y'']"
  "run_fits (w_config False) (limits_of (w_sys 2) 1) (no_copies w_copies) w_copying (w_boot ''0'')"
proof -
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  show "yrun (w_config False) (no_copies w_copies) w_copying (w_boot ''0'') = w_given ''0'' ''o1'' [Data [''0''], Refused, Data [''delivered'']] [''y'']"
    unfolding w_copying_def w_asked by (simp add: yrun_def w_end_def w_goes no_copies_def w_copies_def del: ystep.simps)
  show "run_fits (w_config False) (limits_of (w_sys 2) 1) (no_copies w_copies) w_copying (w_boot ''0'')"
    unfolding w_copying_def w_asks_fit[OF n] by (simp add: w_end_def w_goes no_copies_def w_copies_def w_view del: ystep.simps)
qed

lemma w_copies_1:
  "yrun (w_config False) w_copies w_copying (w_boot ''1'') = w_given ''1'' ''o1'' [Data [''1''], Data [''1''], Data [''delivered'']] [''x'']"
  "run_fits (w_config False) (limits_of (w_sys 2) 1) w_copies w_copying (w_boot ''1'')"
proof -
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  show "yrun (w_config False) w_copies w_copying (w_boot ''1'') = w_given ''1'' ''o1'' [Data [''1''], Data [''1''], Data [''delivered'']] [''x'']"
    unfolding w_copying_def w_asked by (simp add: yrun_def w_end_def w_goes w_copies_def del: ystep.simps)
  show "run_fits (w_config False) (limits_of (w_sys 2) 1) w_copies w_copying (w_boot ''1'')"
    unfolding w_copying_def w_asks_fit[OF n] by (simp add: w_end_def w_goes w_copies_def w_view del: ystep.simps)
qed

lemma w_copied:
  "y_seen (ystep (w_config False) w_copies (Go ''d1'') (w_given ''0'' ''o1'' [Data [''0'']] [])) ''d1'' = [Data [''0''], Done]"
  "y_caps (ystep (w_config False) w_copies (Go ''d1'') (w_given ''0'' ''o1'' [Data [''0'']] [])) ''d1'' 2 = Some (w_cap ''o1'' {Call} (Some 3))"
proof -
  let ?s = "tell {''d1''} Done (add_kcap ''d1'' (derive (''d1'', 2) (w_cap ''o1'' {Call} (Some 3)) {Call}) (w_given ''0'' ''o1'' [Data [''0'']] []))"
  have "w_quiet ?s" by (simp add: w_quiet_def tell_def add_kcap_def w_given_def w_boot_def yboot_def)
  then have s: "ystep (w_config False) w_copies (Go ''d1'') (w_given ''0'' ''o1'' [Data [''0'']] []) = ?s"
    by (simp add: dom_step_def w_copies_def w_view w_cap_fields w_leave w_quiet_given)
  show "y_seen (ystep (w_config False) w_copies (Go ''d1'') (w_given ''0'' ''o1'' [Data [''0'']] [])) ''d1'' = [Data [''0''], Done]"
    "y_caps (ystep (w_config False) w_copies (Go ''d1'') (w_given ''0'' ''o1'' [Data [''0'']] [])) ''d1'' 2 = Some (w_cap ''o1'' {Call} (Some 3))"
    unfolding s by (simp_all add: tell_def add_kcap_def w_given_def w_boot_def yboot_def)
qed

lemma w_copies_release:
  "releases (w_config False) L w_copies w_copying (w_boot ''0'') = releases (w_config False) L w_copies w_copying (w_boot ''1'')"
proof -
  have 0: "releases (w_config False) L w_copies w_copying (w_boot ''0'') = [None, None, None, None, Some (''o1'', ''x'')]"
    unfolding w_copying_def w_asks_def append.simps releases.simps
    by (simp add: w_grant w_gives w_goes w_copies_def[of _ "[]"] w_view del: ystep.simps One_nat_def)
      (simp add: release_def visible_def w_copied w_copies_def w_view w_cap_fields w_fields del: ystep.simps One_nat_def)
  have 1: "releases (w_config False) L w_copies w_copying (w_boot ''1'') = [None, None, None, None, Some (''o1'', ''x'')]"
    unfolding w_copying_def w_asks_def append.simps releases.simps
    by (simp add: w_grant w_gives w_goes release_def visible_def w_copies_def w_view w_cap_fields w_fields del: ystep.simps One_nat_def)
  show ?thesis unfolding 0 1 ..
qed

lemma w_copies_differ:
  assumes c: "c_run (w_sys 2) c_works w_copies w_copying (w_data ''0'') c" and c': "c_run (w_sys 2) c_works w_copies w_copying (w_data ''1'') c'"
  shows "c_low (w_sys 2) {} c \<noteq> c_low (w_sys 2) {} c'"
proof
  assume low: "c_low (w_sys 2) {} c = c_low (w_sys 2) {} c'"
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  obtain x where x: "c_rel (w_config False) w_cfg w_mon 2 2 c x"
      "see_run x = w_given ''0'' ''o1'' [Data [''0''], Refused, Data [''delivered'']] [''y'']"
    by (rule w_c_rel[OF n c[folded c_run_no_copies[of _ _ w_copies]] w_copies_0(2)]) (simp only: w_copies_0(1))
  obtain y where y: "c_rel (w_config False) w_cfg w_mon 2 2 c' y"
      "see_run y = w_given ''1'' ''o1'' [Data [''1''], Data [''1''], Data [''delivered'']] [''x'']"
    by (rule w_c_rel[OF n c' w_copies_1(2)]) (simp only: w_copies_1(1))
  have "c_recv c ''o1'' = c_recv c' ''o1''" using c_low_recv[OF low w_end_low[OF n]] by (simp add: w_end_def)
  then show False unfolding c_rel_received[OF x(1)] c_rel_received[OF y(1)] x(2) y(2) w_view by simp
qed

lemma needed_fits_s:
  "\<not> (\<forall>i L pool prog es v v' c c'. tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    c_run i c_works prog es v c \<and> c_run i c_works prog es v' c' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (c_low i L c = c_low i L c'))"
proof
  assume all: "\<forall>i L pool prog es v v' c c'. tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    c_run i c_works prog es v c \<and> c_run i c_works prog es v' c' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (c_low i L c = c_low i L c')"
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  obtain c where c: "c_run (w_sys 2) c_works w_copies w_copying (w_data ''0'') c" using w_run by blast
  obtain c' where c': "c_run (w_sys 2) c_works w_copies w_copying (w_data ''1'') c'" using w_run by blast
  have "c_low (w_sys 2) {} c = c_low (w_sys 2) {} c'"
    by (rule all[rule_format, of _ 1 w_copies w_copying "w_data ''1''" "w_data ''0''"], unfold w_sys_see[OF n], intro conjI w_tight w_copies_1(2) c c' w_boot_low w_copies_release)
  then show False using w_copies_differ[OF c c'] by blast
qed

lemma needed_fits_t:
  "\<not> (\<forall>i L pool prog es v v' c c'. tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    c_run i c_works prog es v c \<and> c_run i c_works prog es v' c' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (c_low i L c = c_low i L c'))"
proof
  assume all: "\<forall>i L pool prog es v v' c c'. tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    c_run i c_works prog es v c \<and> c_run i c_works prog es v' c' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (c_low i L c = c_low i L c')"
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  obtain c where c: "c_run (w_sys 2) c_works w_copies w_copying (w_data ''0'') c" using w_run by blast
  obtain c' where c': "c_run (w_sys 2) c_works w_copies w_copying (w_data ''1'') c'" using w_run by blast
  have "c_low (w_sys 2) {} c' = c_low (w_sys 2) {} c"
    by (rule all[rule_format, of _ 1 w_copies w_copying "w_data ''1''" _ "w_data ''0''"], unfold w_sys_see[OF n], intro conjI w_tight w_copies_1(2) c c' w_boot_low w_copies_release[symmetric])
  then show False using w_copies_differ[OF c c'] by simp
qed

text \<open>Any state at all, such as one in which every object has received something at boot.\<close>

lemma w_idle:
  obtains c where "c_run (w_sys 2) c_works prog [] (w_data d) c" "c_recv c ''o1'' = []" "c_view (w_config False) w_cfg w_mon c L = yobj_view (w_config False) L (w_boot d)"
proof -
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  obtain c where c: "c_run (w_sys 2) c_works prog [] (w_data d) c" using w_run by blast
  obtain x where x: "c_rel (w_config False) w_cfg w_mon 2 2 c x" "see_run x = w_boot d"
    by (rule w_c_rel[OF n c, of 1]) (simp_all add: yrun_def)
  show ?thesis by (rule that[OF c])
      (simp_all only: c_rel_received[OF x(1)] c_view_see[OF x(1)] x(2), simp add: w_boot_def yboot_def)
qed

lemma w_other: "c_low (w_sys 2) {} (c\<lparr>c_recv := \<lambda>_. [''x'']\<rparr>) \<noteq> c_low (w_sys 2) {} c" if "c_recv c ''o1'' = []"
proof
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  assume "c_low (w_sys 2) {} (c\<lparr>c_recv := \<lambda>_. [''x'']\<rparr>) = c_low (w_sys 2) {} c"
  from c_low_recv[OF this w_end_low[OF n]] show False using that by (simp add: w_end_def)
qed

lemma needed_run_s:
  "\<not> (\<forall>i L pool prog es v v' c c'. tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    c_run i c_works prog es v' c' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (c_low i L c = c_low i L c'))"
proof
  assume all: "\<forall>i L pool prog es v v' c c'. tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    c_run i c_works prog es v' c' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (c_low i L c = c_low i L c')"
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  obtain c where c: "c_run (w_sys 2) c_works w_copies [] (w_data ''0'') c" "c_recv c ''o1'' = []" by (rule w_idle)
  have "c_low (w_sys 2) {} (c\<lparr>c_recv := \<lambda>_. [''x'']\<rparr>) = c_low (w_sys 2) {} c"
    by (rule all[rule_format, of _ 1 w_copies "[]" "w_data ''0''" "w_data ''0''"], unfold w_sys_see[OF n] run_fits.simps, intro conjI w_tight TrueI c(1) ylow_refl refl)
  then show False using w_other[OF c(2)] by blast
qed

lemma needed_run_t:
  "\<not> (\<forall>i L pool prog es v v' c c'. tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    c_run i c_works prog es v c \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (c_low i L c = c_low i L c'))"
proof
  assume all: "\<forall>i L pool prog es v v' c c'. tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    c_run i c_works prog es v c \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (c_low i L c = c_low i L c')"
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  obtain c where c: "c_run (w_sys 2) c_works w_copies [] (w_data ''0'') c" "c_recv c ''o1'' = []" by (rule w_idle)
  have "c_low (w_sys 2) {} c = c_low (w_sys 2) {} (c\<lparr>c_recv := \<lambda>_. [''x'']\<rparr>)"
    by (rule all[rule_format, of _ 1 w_copies "[]" "w_data ''0''" "w_data ''0''"], unfold w_sys_see[OF n] run_fits.simps, intro conjI w_tight TrueI c(1) ylow_refl refl)
  then show False using w_other[OF c(2)] by simp
qed

text \<open>The label of the buffer is within \<open>L\<close>, so what it contains is no secret.\<close>

lemma needed_low:
  "\<not> (\<forall>i L pool prog es v v' c c'. tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    c_run i c_works prog es v c \<and> c_run i c_works prog es v' c' \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (c_low i L c = c_low i L c'))"
proof
  assume all: "\<forall>i L pool prog es v v' c c'. tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    c_run i c_works prog es v c \<and> c_run i c_works prog es v' c' \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (c_low i L c = c_low i L c')"
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  obtain c where c: "c_run (w_sys 2) c_works w_copies [] (w_data ''0'') c"
    "c_view (w_config False) w_cfg w_mon c {''l''} = yobj_view (w_config False) {''l''} (w_boot ''0'')" by (rule w_idle)
  obtain c' where c': "c_run (w_sys 2) c_works w_copies [] (w_data ''1'') c'"
    "c_view (w_config False) w_cfg w_mon c' {''l''} = yobj_view (w_config False) {''l''} (w_boot ''1'')" by (rule w_idle)
  have "c_low (w_sys 2) {''l''} c = c_low (w_sys 2) {''l''} c'"
    by (rule all[rule_format, of _ 1 w_copies "[]" "w_data ''0''" "w_data ''1''"], unfold w_sys_see[OF n] run_fits.simps releases.simps, intro conjI w_tight TrueI c(1) c'(1) refl)
  then have "yobj_view (w_config False) {''l''} (w_boot ''0'') ''o'' = yobj_view (w_config False) {''l''} (w_boot ''1'') ''o''"
    unfolding c_low_def w_sys_see(1)[OF n] using c(2) c'(2) by (simp add: w_sys_def)
  then show False by (simp add: yobj_view_def w_fields w_boot_def yboot_def)
qed

text \<open>\<open>d1\<close> gives the secret to the sanitiser, which lets it through.\<close>

lemma needed_releases:
  "\<not> (\<forall>i L pool prog es v v' c c'. tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    c_run i c_works prog es v c \<and> c_run i c_works prog es v' c' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<longrightarrow>
    (c_low i L c = c_low i L c'))"
proof
  assume all: "\<forall>i L pool prog es v v' c c'. tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    c_run i c_works prog es v c \<and> c_run i c_works prog es v' c' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<longrightarrow>
    (c_low i L c = c_low i L c')"
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  obtain c where c: "c_run (w_sys 2) c_works (w_reports id) (w_events False) (w_data ''0'') c" using w_run by blast
  obtain c' where c': "c_run (w_sys 2) c_works (w_reports id) (w_events False) (w_data ''1'') c'" using w_run by blast
  have "c_low (w_sys 2) {} c = c_low (w_sys 2) {} c'"
    by (rule all[rule_format, of _ 1 "w_reports id" "w_events False" "w_data ''0''" "w_data ''1''"], unfold w_sys_see[OF n], intro conjI w_tight w_reports_fit[OF n] c c' w_boot_low)
  from c_low_recv[OF this w_end_low[OF n]] show False using w_reports_c(3)[OF n c] w_reports_c(3)[OF n c'] by simp
qed

section \<open>THM-18\<close>

lemma check_kernel_confidentiality:
  fixes i :: system and ker :: "'k c_kernel" and prog :: "pd_id \<Rightarrow> program" and es :: "sys_event list" and v v' :: secrets
    and c c' :: c_state and k k' :: 'k and L :: label and pool :: nat
  assumes "stops_follow ker" and "tools_follow ker" and "memory_follows ker" and "contents_follow ker" and "messages_follow ker"
    and "programs_follow i ker prog"
    and "tight_config (config_of i)"
    and "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v))"
    and "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v'))"
    and "real_run i ker prog es v c k"
    and "real_run i ker prog es v' c' k'"
    and "ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v'))"
    and "releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))"
  shows "stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c'"
  by (fact kernel_confidentiality[OF assms])+

lemma check_kernel_confidentiality_nonvacuous:
  "\<exists>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k' p. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and>
    contents_follow ker \<and> messages_follow ker \<and> programs_follow i ker prog \<and> tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and> real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v')) \<and>
    c_seen c p \<noteq> c_seen c' p"
  by (fact kernel_confidentiality_nonvacuous)

text \<open>
  Without one of the first six, take the kernel that fails only that condition. Its final state is then not what the C proof says of it.
  For the others, take the kernel that meets all six, and the example that shows that THM-17 needs the same hypothesis.
\<close>

lemma w_grant_fits: "run_fits (w_config False) (limits_of (w_sys 2) 1) prog [Ask (SGrant ''d1'' ''o'' {Read})] (w_boot d)"
proof -
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  have "badged (w_boot d) = {}" "y_next (w_boot d) ''d1'' = 1" by (auto simp: badged_def w_boot_def yboot_def)
  then show ?thesis using w_limits[OF n, of 1] by (simp add: has_room_def mappable_def del: ystep.simps)
qed

lemma needed_stops:
  "\<not> (\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. tools_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c'))"
proof
  assume all: "\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. tools_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c')"
  let ?i = "w_sys 2" and ?v = "w_data ''0''"
  let ?ker = "mirror ?i (w_reports id) 1"
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  obtain c where c: "boots ?i ?v c" "\<not> stands ?ker (mirror_of 1 c) c" using w_boots_stopped by blast
  have r: "real_run ?i ?ker (w_reports id) [] ?v c (mirror_of 1 c)" using mirror_idle[OF c(1)] by simp
  have "stands ?ker (mirror_of 1 c) c"
    by (rule conjunct1[OF all[rule_format, where ker = ?ker and i = ?i and pool = 1 and prog = "w_reports id" and es = "[]" and v = ?v and v' = ?v and c = c and k = "mirror_of 1 c" and c' = c and k' = "mirror_of 1 c" and L = "{}"]], unfold w_sys_see[OF n] run_fits.simps,
        intro conjI w_tight TrueI r ylow_refl refl mirror_follows; simp)
  then show False using c(2) by blast
qed

lemma needed_tools:
  "\<not> (\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c'))"
proof
  assume all: "\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c')"
  let ?i = "w_sys 2" and ?v = "w_data ''0''"
  let ?ker = "mirror ?i (w_reports id) 2"
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  obtain c where c: "boots ?i ?v c" using w_boots by blast
  have r: "real_run ?i ?ker (w_reports id) [] ?v c (mirror_of 1 c)" using mirror_idle[OF c] by simp
  have "stands ?ker (mirror_of 1 c) c"
    by (rule conjunct1[OF all[rule_format, where ker = ?ker and i = ?i and pool = 1 and prog = "w_reports id" and es = "[]" and v = ?v and v' = ?v and c = c and k = "mirror_of 1 c" and c' = c and k' = "mirror_of 1 c" and L = "{}"]], unfold w_sys_see[OF n] run_fits.simps,
        intro conjI w_tight TrueI r ylow_refl refl mirror_follows; simp)
  then show False using mirror_falls[of 2] by simp
qed

lemma needed_memory:
  "\<not> (\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> contents_follow ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c'))"
proof
  assume all: "\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> contents_follow ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c')"
  let ?i = "w_sys 2" and ?v = "w_data ''0''"
  let ?ker = "mirror ?i (w_reports id) 3"
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  obtain c where c: "boots ?i ?v c" using w_boots by blast
  have r: "real_run ?i ?ker (w_reports id) [] ?v c (mirror_of 1 c)" using mirror_idle[OF c] by simp
  have "stands ?ker (mirror_of 1 c) c"
    by (rule conjunct1[OF all[rule_format, where ker = ?ker and i = ?i and pool = 1 and prog = "w_reports id" and es = "[]" and v = ?v and v' = ?v and c = c and k = "mirror_of 1 c" and c' = c and k' = "mirror_of 1 c" and L = "{}"]], unfold w_sys_see[OF n] run_fits.simps,
        intro conjI w_tight TrueI r ylow_refl refl mirror_follows; simp)
  then show False using mirror_falls[of 3] by simp
qed

lemma needed_contents:
  "\<not> (\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c'))"
proof
  assume all: "\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c')"
  let ?i = "w_sys 2" and ?es = "[Ask (SGrant ''d1'' ''o'' {Read})]" and ?v = "w_data ''0''"
  let ?ker = "mirror ?i (w_reports id) 4"
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  obtain c where c: "c_run ?i c_works (w_reports id) ?es ?v c" using w_run by blast
  have r: "real_run ?i ?ker (w_reports id) ?es ?v c (mirror_of 1 c)" using mirror_run[OF c, of 4] by (simp add: by_monitor_def)
  have "stands ?ker (mirror_of 1 c) c"
    by (rule conjunct1[OF all[rule_format, where ker = ?ker and i = ?i and pool = 1 and prog = "w_reports id" and es = ?es and v = ?v and v' = ?v and c = c and k = "mirror_of 1 c" and c' = c and k' = "mirror_of 1 c" and L = "{}"]], unfold w_sys_see[OF n],
        intro conjI w_tight w_grant_fits r ylow_refl refl mirror_follows; simp)
  then show False using mirror_falls[of 4] by simp
qed

lemma needed_messages:
  "\<not> (\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c'))"
proof
  assume all: "\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c')"
  let ?i = "w_sys 2" and ?es = "[Ask (SGrant ''d1'' ''o'' {Read})]" and ?v = "w_data ''0''"
  let ?ker = "mirror ?i (w_reports id) 5"
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  obtain c where c: "c_run ?i c_works (w_reports id) ?es ?v c" using w_run by blast
  have r: "real_run ?i ?ker (w_reports id) ?es ?v c (mirror_of 1 c)" using mirror_run[OF c, of 5] by (simp add: by_monitor_def)
  have "stands ?ker (mirror_of 1 c) c"
    by (rule conjunct1[OF all[rule_format, where ker = ?ker and i = ?i and pool = 1 and prog = "w_reports id" and es = ?es and v = ?v and v' = ?v and c = c and k = "mirror_of 1 c" and c' = c and k' = "mirror_of 1 c" and L = "{}"]], unfold w_sys_see[OF n],
        intro conjI w_tight w_grant_fits r ylow_refl refl mirror_follows; simp)
  then show False using mirror_falls[of 5] by simp
qed

lemma needed_programs:
  "\<not> (\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and>
    messages_follow ker \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c'))"
proof
  assume all: "\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and>
    messages_follow ker \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c')"
  let ?i = "w_sys 2" and ?v = "w_data ''0''"
  let ?ker = "mirror ?i (w_reports id) 6"
  have n: "(2 :: 32 word) = (if False then 3 else 2)" by simp
  obtain c where c: "boots ?i ?v c" using w_boots by blast
  have r: "real_run ?i ?ker (w_reports id) [] ?v c (mirror_of 1 c)" using mirror_idle[OF c] by simp
  have "stands ?ker (mirror_of 1 c) c"
    by (rule conjunct1[OF all[rule_format, where ker = ?ker and i = ?i and pool = 1 and prog = "w_reports id" and es = "[]" and v = ?v and v' = ?v and c = c and k = "mirror_of 1 c" and c' = c and k' = "mirror_of 1 c" and L = "{}"]], unfold w_sys_see[OF n] run_fits.simps,
        intro conjI w_tight TrueI r ylow_refl refl mirror_follows; simp)
  then show False using mirror_falls[of 6] by simp
qed

lemma needed_kernel_tight:
  "\<not> (\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c'))"
proof
  assume all: "\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c')"
  show False
  proof (rule notE[OF needed_tight], intro allI impI, elim conjE)
    fix i L pool prog es v v' c c'
    let ?ker = "mirror i prog 0"
    assume a: "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v))" "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v'))" "c_run i c_works prog es v c" "c_run i c_works prog es v' c'" "ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v'))" "releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))"
    have f: "stops_follow ?ker" "tools_follow ?ker" "memory_follows ?ker" "contents_follow ?ker" "messages_follow ?ker" "programs_follow i ?ker prog"
      by (simp_all add: mirror_follows)
    have r: "real_run i ?ker prog es w d (mirror_of 0 d)" if "c_run i c_works prog es w d" for w d using mirror_run[OF that, of 0] by simp
    show "c_low i L c = c_low i L c'"
      using all[rule_format, where ker = ?ker and i = i and pool = pool and prog = prog and es = es and v = v and v' = v' and c = c
          and k = "mirror_of 0 c" and c' = c' and k' = "mirror_of 0 c'" and L = L] f a r by blast
  qed
qed

lemma needed_kernel_fits_s:
  "\<not> (\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c'))"
proof
  assume all: "\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c')"
  show False
  proof (rule notE[OF needed_fits_s], intro allI impI, elim conjE)
    fix i L pool prog es v v' c c'
    let ?ker = "mirror i prog 0"
    assume a: "tight_config (config_of i)" "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v'))" "c_run i c_works prog es v c" "c_run i c_works prog es v' c'" "ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v'))" "releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))"
    have f: "stops_follow ?ker" "tools_follow ?ker" "memory_follows ?ker" "contents_follow ?ker" "messages_follow ?ker" "programs_follow i ?ker prog"
      by (simp_all add: mirror_follows)
    have r: "real_run i ?ker prog es w d (mirror_of 0 d)" if "c_run i c_works prog es w d" for w d using mirror_run[OF that, of 0] by simp
    show "c_low i L c = c_low i L c'"
      using all[rule_format, where ker = ?ker and i = i and pool = pool and prog = prog and es = es and v = v and v' = v' and c = c
          and k = "mirror_of 0 c" and c' = c' and k' = "mirror_of 0 c'" and L = L] f a r by blast
  qed
qed

lemma needed_kernel_fits_t:
  "\<not> (\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c'))"
proof
  assume all: "\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c')"
  show False
  proof (rule notE[OF needed_fits_t], intro allI impI, elim conjE)
    fix i L pool prog es v v' c c'
    let ?ker = "mirror i prog 0"
    assume a: "tight_config (config_of i)" "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v))" "c_run i c_works prog es v c" "c_run i c_works prog es v' c'" "ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v'))" "releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))"
    have f: "stops_follow ?ker" "tools_follow ?ker" "memory_follows ?ker" "contents_follow ?ker" "messages_follow ?ker" "programs_follow i ?ker prog"
      by (simp_all add: mirror_follows)
    have r: "real_run i ?ker prog es w d (mirror_of 0 d)" if "c_run i c_works prog es w d" for w d using mirror_run[OF that, of 0] by simp
    show "c_low i L c = c_low i L c'"
      using all[rule_format, where ker = ?ker and i = i and pool = pool and prog = prog and es = es and v = v and v' = v' and c = c
          and k = "mirror_of 0 c" and c' = c' and k' = "mirror_of 0 c'" and L = L] f a r by blast
  qed
qed

lemma needed_real_run_s:
  "\<not> (\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c'))"
proof
  assume all: "\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c')"
  show False
  proof (rule notE[OF needed_run_s], intro allI impI, elim conjE)
    fix i L pool prog es v v' c c'
    let ?ker = "mirror i prog 0"
    assume a: "tight_config (config_of i)" "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v))" "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v'))" "c_run i c_works prog es v' c'" "ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v'))" "releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))"
    have f: "stops_follow ?ker" "tools_follow ?ker" "memory_follows ?ker" "contents_follow ?ker" "messages_follow ?ker" "programs_follow i ?ker prog"
      by (simp_all add: mirror_follows)
    have r: "real_run i ?ker prog es w d (mirror_of 0 d)" if "c_run i c_works prog es w d" for w d using mirror_run[OF that, of 0] by simp
    show "c_low i L c = c_low i L c'"
      using all[rule_format, where ker = ?ker and i = i and pool = pool and prog = prog and es = es and v = v and v' = v' and c = c
          and k = "mirror_of 0 c" and c' = c' and k' = "mirror_of 0 c'" and L = L] f a r by blast
  qed
qed

lemma needed_real_run_t:
  "\<not> (\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c'))"
proof
  assume all: "\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c')"
  show False
  proof (rule notE[OF needed_run_t], intro allI impI, elim conjE)
    fix i L pool prog es v v' c c'
    let ?ker = "mirror i prog 0"
    assume a: "tight_config (config_of i)" "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v))" "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v'))" "c_run i c_works prog es v c" "ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v'))" "releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))"
    have f: "stops_follow ?ker" "tools_follow ?ker" "memory_follows ?ker" "contents_follow ?ker" "messages_follow ?ker" "programs_follow i ?ker prog"
      by (simp_all add: mirror_follows)
    have r: "real_run i ?ker prog es w d (mirror_of 0 d)" if "c_run i c_works prog es w d" for w d using mirror_run[OF that, of 0] by simp
    show "c_low i L c = c_low i L c'"
      using all[rule_format, where ker = ?ker and i = i and pool = pool and prog = prog and es = es and v = v and v' = v' and c = c
          and k = "mirror_of 0 c" and c' = c' and k' = "mirror_of 0 c'" and L = L] f a r by blast
  qed
qed

lemma needed_kernel_low:
  "\<not> (\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c'))"
proof
  assume all: "\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    (releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c')"
  show False
  proof (rule notE[OF needed_low], intro allI impI, elim conjE)
    fix i L pool prog es v v' c c'
    let ?ker = "mirror i prog 0"
    assume a: "tight_config (config_of i)" "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v))" "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v'))" "c_run i c_works prog es v c" "c_run i c_works prog es v' c'" "releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))"
    have f: "stops_follow ?ker" "tools_follow ?ker" "memory_follows ?ker" "contents_follow ?ker" "messages_follow ?ker" "programs_follow i ?ker prog"
      by (simp_all add: mirror_follows)
    have r: "real_run i ?ker prog es w d (mirror_of 0 d)" if "c_run i c_works prog es w d" for w d using mirror_run[OF that, of 0] by simp
    show "c_low i L c = c_low i L c'"
      using all[rule_format, where ker = ?ker and i = i and pool = pool and prog = prog and es = es and v = v and v' = v' and c = c
          and k = "mirror_of 0 c" and c' = c' and k' = "mirror_of 0 c'" and L = L] f a r by blast
  qed
qed

lemma needed_kernel_releases:
  "\<not> (\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c'))"
proof
  assume all: "\<forall>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k'. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and> contents_follow ker \<and> messages_follow ker \<and>
    programs_follow i ker prog \<and>
    tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and>
    real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<longrightarrow>
    (stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c')"
  show False
  proof (rule notE[OF needed_releases], intro allI impI, elim conjE)
    fix i L pool prog es v v' c c'
    let ?ker = "mirror i prog 0"
    assume a: "tight_config (config_of i)" "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v))" "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v'))" "c_run i c_works prog es v c" "c_run i c_works prog es v' c'" "ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v'))"
    have f: "stops_follow ?ker" "tools_follow ?ker" "memory_follows ?ker" "contents_follow ?ker" "messages_follow ?ker" "programs_follow i ?ker prog"
      by (simp_all add: mirror_follows)
    have r: "real_run i ?ker prog es w d (mirror_of 0 d)" if "c_run i c_works prog es w d" for w d using mirror_run[OF that, of 0] by simp
    show "c_low i L c = c_low i L c'"
      using all[rule_format, where ker = ?ker and i = i and pool = pool and prog = prog and es = es and v = v and v' = v' and c = c
          and k = "mirror_of 0 c" and c' = c' and k' = "mirror_of 0 c'" and L = L] f a r by blast
  qed
qed

section \<open>No oracles\<close>

text \<open>
  Fails if any theorem above depends on an oracle, which includes \<open>sorry\<close>. This
  follows the whole derivation, so it also covers the lemmas used by the proofs.
\<close>

ML \<open>
  val checked =
    @{thms check_c_monitor_refinement check_c_monitor_refinement_nonvacuous needed_fits needed_run
      check_c_monitor_confined check_c_monitor_confined_nonvacuous needed_confined_run needed_usable needed_outbound
      check_c_monitor_confidentiality check_c_monitor_confidentiality_nonvacuous needed_tight needed_fits_s needed_fits_t needed_run_s needed_run_t needed_low needed_releases
      check_kernel_confidentiality check_kernel_confidentiality_nonvacuous needed_stops needed_tools needed_memory needed_contents needed_messages needed_programs needed_kernel_tight needed_kernel_fits_s needed_kernel_fits_t needed_real_run_s needed_real_run_t needed_kernel_low needed_kernel_releases};
  val _ =
    (case Thm_Deps.all_oracles checked of
      [] => writeln ("No oracles in " ^ string_of_int (length checked) ^ " checked facts")
    | found => error ("Checked theorems depend on: " ^ commas (map (#1 o #1) found)));
\<close>

section \<open>Statements as Isabelle parsed them\<close>

text \<open>
  \<open>check_statement id theorem witness needed\<close> works on parsed terms, so notation
  and quoting cannot hide anything from it.

  \<^item> It fails unless \<open>needed\<close> has one lemma for each hypothesis, in order, and each
    denies the theorem without that hypothesis. The lemma may deny a special case,
    which is stronger.
  \<^item> It fails if the conclusion is an implication, which would hide a hypothesis, or
    if a type variable is restricted to a class that this project defines.
  \<^item> It fails if any checked theorem, witness or \<open>needed\<close> lemma depends on an oracle,
    or if a witness or \<open>needed\<close> lemma restricts a type variable to a non-default sort.
  \<^item> It exports where each constant and type that the theorem and witness depend on is
    declared. \<open>scripts/isabelle.sh build\<close> checks that \<open>proofs/statements/\<close> shows them all.
\<close>

ML \<open>
  local
    val thy = \<^theory>;
    (*Every session of this project, in proofs/theories/ and proofs/refinement/*)
    val in_project = String.isPrefix "Agentic_seL4";

    fun entry (Defs.Const, c) = Name_Space.the_entry (Sign.const_space thy) c
      | entry (Defs.Type, c) = Name_Space.the_entry (Sign.type_space thy) c;
    fun is_project item = in_project (#theory_long_name (entry item));

    val add_tycons = Term.fold_subtypes (fn Type (c, _) => insert (op =) c | _ => I);
    fun typ_items T = map (pair Defs.Type) (add_tycons T []);
    fun term_items t =
      map (pair Defs.Const o #1) (Term.add_consts t []) @
      map (pair Defs.Type) (Term.fold_types add_tycons t []);

    (*Each rule says that once all of some items are needed, so are some others. A
      library constant is followed only where the project overloads it for a needed type.*)
    fun rule item ({lhs, rhs, ...}: Defs.spec) =
      let
        val types = maps typ_items lhs;
        val others = maps (fn (i, Ts) => i :: maps typ_items Ts) rhs;
        val overloads = filter is_project types;
      in
        if is_project item then SOME ([item], types @ others)
        else if null overloads then NONE
        else SOME (item :: overloads, others)
      end;
    val rules =
      maps (fn (item, specs) => map_filter (rule item) specs)
        (Defs.all_specifications_of (Theory.defs_of thy));

    fun key (Defs.Const, c) = "const " ^ c
      | key (Defs.Type, c) = "type " ^ c;
    fun dependencies items =
      let
        val add = fold (fn item => Symtab.update (key item, item));
        fun grow seen =
          let
            val needed = forall (Symtab.defined seen o key);
            val seen' = fold (fn (from, to) => if needed from then add to else I) rules seen;
          in if Symtab.size seen' = Symtab.size seen then seen else grow seen' end;
      in map #2 (Symtab.dest (grow (add items Symtab.empty))) end;

    fun declared_at item =
      let val {theory_long_name, pos, ...} = entry item in
        implode_space [Long_Name.base_name theory_long_name,
          string_of_int (the_default 0 (Position.line_of pos)), key item]
      end;

    fun strip_all (Const (\<^const_name>\<open>All\<close>, _) $ (t as Abs _)) = strip_all (#2 (Term.dest_abs_global t))
      | strip_all t = t;
    val contract = Envir.beta_eta_contract;
  in
    fun check_statement id thms witness needed =
      let
        fun err msg = error (id ^ ": " ^ msg);
        val show = Syntax.string_of_term_global thy;
        fun hol t = HOLogic.dest_Trueprop t
          handle TERM _ => err ("not a plain HOL proposition: " ^ show t);
        val props = map (contract o Thm.prop_of) thms;
        val _ = not (null props) orelse err "no theorem given";
        val _ =
          (case Thm_Deps.all_oracles (thms @ witness @ needed) of
            [] => ()
          | found => err ("depends on oracles: " ^ commas (map (#1 o #1) found)));
        val default_sort = Sign.defaultS thy;
        val _ = (witness @ needed) |> List.app (fn th =>
          Term.add_tvars (Thm.prop_of th) [] |> List.app (fn (_, S) =>
            if forall (member (op =) default_sort) S then ()
            else err ("witness or needed lemma restricts a type variable to class(es): " ^ commas S)));
        val hyps = map hol (Logic.strip_imp_prems (hd props));
        val _ =
          forall (fn p => eq_list (op aconv) (map hol (Logic.strip_imp_prems p), hyps)) props
            orelse err "its conclusions have different hypotheses";
        val concls = map (hol o Logic.strip_imp_concl) props;
        val _ = concls |> List.app (fn c =>
          (case strip_all c of
            Const (\<^const_name>\<open>implies\<close>, _) $ _ $ _ =>
              err ("write every hypothesis under 'assumes', not in the conclusion: " ^ show c)
          | _ => ()));
        val classes = maps (fn p => maps #2 (Term.add_tvars p [])) props;
        val _ = classes |> List.app (fn c =>
          if in_project (#theory_long_name (Name_Space.the_entry (Sign.class_space thy) c))
          then err ("class " ^ c ^ " hides a hypothesis") else ());

        val concl = foldr1 HOLogic.mk_conj concls;
        fun without i =
          (case nth_drop i hyps of
            [] => concl
          | rest => HOLogic.mk_imp (foldr1 HOLogic.mk_conj rest, concl));
        val _ =
          length needed = length hyps orelse
            err (string_of_int (length hyps) ^ " hypotheses, but " ^
              string_of_int (length needed) ^ " lemmas that show they are needed");
        val _ = needed |> map_index (fn (i, th) =>
          let
            fun bad () = err ("lemma " ^ string_of_int (i + 1) ^ " must be: not (for all variables) " ^
              show (without i) ^ "\nbut it is: " ^ show (Thm.prop_of th));
          in
            (case try HOLogic.dest_Trueprop (contract (Thm.prop_of th)) of
              SOME (Const (\<^const_name>\<open>Not\<close>, _) $ t) =>
                if Pattern.matches thy (without i, strip_all t) then () else bad ()
            | _ => bad ())
          end);

        val found = dependencies (maps term_items (props @ map Thm.prop_of witness));
        val out = map declared_at (filter is_project found);
        val _ = Export.export thy (Path.binding0 (Path.explode ("statements/" ^ id)))
          [XML.Text (cat_lines (sort_distinct string_ord out) ^ "\n")];
      in writeln (id ^ ": " ^ string_of_int (length hyps) ^ " hypotheses, all needed") end;
  end;
\<close>

ML \<open>
  check_statement "THM-11"
    @{thms c_monitor_refinement}
    @{thms c_monitor_refinement_nonvacuous}
    @{thms needed_fits needed_run};
  check_statement "THM-16"
    @{thms c_monitor_confined}
    @{thms c_monitor_confined_nonvacuous}
    @{thms needed_confined_run needed_usable needed_outbound};
  check_statement "THM-17"
    @{thms c_monitor_confidentiality}
    @{thms c_monitor_confidentiality_nonvacuous}
    @{thms needed_tight needed_fits_s needed_fits_t needed_run_s needed_run_t needed_low needed_releases};
  check_statement "THM-18"
    @{thms kernel_confidentiality}
    @{thms kernel_confidentiality_nonvacuous}
    @{thms needed_stops needed_tools needed_memory needed_contents needed_messages needed_programs needed_kernel_tight needed_kernel_fits_s needed_kernel_fits_t needed_real_run_s needed_real_run_t needed_kernel_low needed_kernel_releases}
\<close>

end
