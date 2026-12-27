(*
 * An example of a system, and its runs. The witnesses in Agentic_C_Refinement.thy and the
 * counterexamples in Agentic_C_Checks.thy use it.
 *)

theory Agentic_C_Example
  imports Agentic_C_Runs
begin

setup \<open>Cached_Theory_Simproc.init_thy\<close>

hide_const (open) com.Call

section \<open>The system\<close>

text \<open>
  The table of \<open>t_table\<close>: a buffer \<open>o\<close> with the label \<open>l\<close>, which takes nothing with a label, and a sanitiser
  \<open>o1\<close>, both served by the domain \<open>d1\<close>. With three rows there is also a tool \<open>o11\<close> that may be sent anything.
  The secret is what the buffer contains at first. The sanitiser lets everything through.
\<close>

definition w_tools :: tools where
  "w_tools = \<lparr>t_answer = \<lambda>_ r _. r, t_sink = \<lambda>_. Some ''o1'', t_filter = \<lambda>_ _. True\<rparr>"

definition w_sys :: "32 word \<Rightarrow> system" where
  "w_sys n = \<lparr>i_names = w_cfg, i_mon = w_mon, i_pds = 2, i_rows = t_rows, i_count = n, i_labels = 1, i_mem = t_state, i_tools = w_tools\<rparr>"

definition w_data :: "string \<Rightarrow> secrets" where
  "w_data d = \<lparr>v_contents = \<lambda>x. if x = ''o'' then d else '''', v_response = \<lambda>_. ''''\<rparr>"

definition w_config :: "bool \<Rightarrow> Agentic_Flow_System.config" where
  "w_config tool = \<lparr>
    g_kind = [''o'' \<mapsto> Buffer, ''o1'' \<mapsto> Sanitiser] ++ (if tool then [''o11'' \<mapsto> Tool] else Map.empty),
    g_label = (\<lambda>_. {})(''o'' := {''l''}),
    g_clear = (\<lambda>_. Some {})(''o1'' := None, ''o11'' := if tool then None else Some {}),
    g_server = [''o'' \<mapsto> ''d1'', ''o1'' \<mapsto> ''d1''],
    g_san = [''o1'' \<mapsto> (''o1'', \<lambda>_. True)],
    g_selected = (\<lambda>_. {})(''o'' := {1..8}),
    g_answer = \<lambda>_ r _. [r]\<rparr>"

lemma w_names: "c_obj_name w_cfg 0 = ''o''" "c_obj_name w_cfg 1 = ''o1''" "c_obj_name w_cfg 2 = ''o11''" "c_pd_name w_cfg 1 = ''d1''"
proof -
  have "unat (2 :: 32 word) = Suc (Suc 0)" by simp
  then show "c_obj_name w_cfg 2 = ''o11''" unfolding w_cfg_def by (simp only: c_cfg.simps replicate.simps)
qed (simp_all add: w_cfg_def)

lemma w_label: "bits_to_label (c_lbl_name w_cfg) 1 = {''l''}" "bits_to_label (c_lbl_name w_cfg) 0 = {}"
  by (auto simp: bits_to_label_def w_cfg_def)

definition w_object :: "bool \<Rightarrow> secrets \<Rightarrow> obj_id \<Rightarrow> obj_state option" where
  "w_object tool v = [
    ''o'' \<mapsto> a_store\<lparr>o_name := ''o'', o_kind := Buffer, o_label := {''l''}, o_clearance := Some {}, o_server := Some ''d1'',
      o_selected_by := {1..8}, o_contents := v_contents v ''o'', o_response := v_response v ''o'', o_answer := \<lambda>r _. r,
      o_sink := Some ''o1'', o_filter := \<lambda>_. True, o_mapped := {''d1''}\<rparr>,
    ''o1'' \<mapsto> a_store\<lparr>o_name := ''o1'', o_kind := Sanitiser, o_label := {}, o_clearance := None, o_server := Some ''d1'',
      o_selected_by := {}, o_contents := v_contents v ''o1'', o_response := v_response v ''o1'', o_answer := \<lambda>r _. r,
      o_sink := Some ''o1'', o_filter := \<lambda>_. True\<rparr>] ++
    (if tool then [''o11'' \<mapsto> a_store\<lparr>o_name := ''o11'', o_kind := Tool, o_label := {}, o_clearance := None,
      o_selected_by := {}, o_contents := v_contents v ''o11'', o_response := v_response v ''o11'', o_answer := \<lambda>r _. r,
      o_sink := Some ''o1'', o_filter := \<lambda>_. True\<rparr>] else Map.empty)"

lemma w_objects:
  "m_objects (c_boot w_cfg 1 (row t_state t_rows) 2 w_tools v) = w_object False v"
  "m_objects (c_boot w_cfg 1 (row t_state t_rows) 3 w_tools v) = w_object True v"
proof -
  have upt: "[0..<2] = [0, 1 :: nat]" "[0..<3] = [0, 1, 2 :: nat]" by (simp_all add: upt_rec)
  have rng: "badge_range 1 8 = {1..8}" by (auto simp: badge_range_def)
  show "m_objects (c_boot w_cfg 1 (row t_state t_rows) 2 w_tools v) = w_object False v"
    "m_objects (c_boot w_cfg 1 (row t_state t_rows) 3 w_tools v) = w_object True v"
    unfolding c_boot_def upt fold.simps comp_apply id_apply t_table(4-6)
    by (simp_all add: described_def Let_def w_names w_label rng row_label_def to_server_def to_clearance_def w_tools_def
      add_object_def init_state_def use_slot_def ensure_pd_def a_store_def monitor_pd_def w_object_def fun_eq_iff)
qed

lemma w_count: "unat (2 :: 32 word) = 2" "unat (3 :: 32 word) = 3" by simp_all

lemma w_config_of: "config_of (w_sys 2) = w_config False" "config_of (w_sys 3) = w_config True"
  unfolding config_of_def w_sys_def system.simps w_count c_config_def cfg_def w_objects
  by (auto simp: w_config_def w_object_def obj_field_def sink_of_def eff_clearance_def a_store_def fun_eq_iff w_objects)

lemma w_boots: "n = 2 \<or> n = 3 \<Longrightarrow> \<exists>c. boots (w_sys n) v c \<and> plat_ok (c_plat c)"
  using c_starts_works[OF t_table(1,2,8)] c_starts_works[OF t_table(1,3,9)] t_table(1-3)
  unfolding boots_def w_sys_def by auto

lemma w_see:
  assumes "n = 2 \<or> n = 3"
  shows "see_run (model_of (w_sys n) (w_data d)) = yboot (\<lambda>x. if x = ''o'' then d else '''') (\<lambda>_. '''')"
proof -
  have o: "obj_field (c_boot w_cfg 1 (row t_state t_rows) (unat n) w_tools (w_data d)) '''' o_contents = (\<lambda>x. if x = ''o'' then d else '''')"
    "obj_field (c_boot w_cfg 1 (row t_state t_rows) (unat n) w_tools (w_data d)) '''' o_response = (\<lambda>_. '''')"
    using assms by (auto simp: obj_field_def w_objects w_object_def w_data_def a_store_def fun_eq_iff)
  have n: "unat n \<le> 32" using assms by auto
  show ?thesis unfolding model_of_def w_sys_def system.simps fst_conv snd_conv
    unfolding booted_linked(2)[OF c_boot_objects(1)[OF w_cfg_ok n] c_boot_badges[OF w_cfg_ok n]] o ..
qed

lemma w_run: "n = 2 \<or> n = 3 \<Longrightarrow> \<exists>c. c_run (w_sys n) c_works prog es v c"
  using w_boots c_run_some by blast

section \<open>The model's runs\<close>

definition w_cap :: "obj_id \<Rightarrow> right set \<Rightarrow> badge option \<Rightarrow> kcap" where
  "w_cap x R b = \<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = b, k_line = []\<rparr>"

definition w_boot :: "string \<Rightarrow> sys" where
  "w_boot d = yboot (\<lambda>x. if x = ''o'' then d else '''') (\<lambda>_. '''')"

text \<open>After the domain \<open>d1\<close> has been given the right to read the buffer and to call \<open>x\<close>.\<close>

definition w_given :: "string \<Rightarrow> obj_id \<Rightarrow> obs list \<Rightarrow> string list \<Rightarrow> sys" where
  "w_given d x h ds = (w_boot d)\<lparr>y_taint := (\<lambda>_. {})(''d1'' := {''l''}),
    y_caps := (\<lambda>_ _. None)(''d1'' := [1 \<mapsto> w_cap ''o'' {Read} None, 2 \<mapsto> w_cap x {Call} (Some 3)]),
    y_next := (\<lambda>_. 1)(''d1'' := 3), y_badges := (\<lambda>_. {})(x := {3}), y_seen := (\<lambda>_. [])(''d1'' := h), y_recv := (\<lambda>_. [])(x := ds)\<rparr>"

text \<open>No other domain has a capability and no message waits, so nothing is ever cleaned up.\<close>

definition w_quiet :: "sys \<Rightarrow> bool" where
  "w_quiet s \<longleftrightarrow> (\<forall>p. p \<noteq> ''d1'' \<longrightarrow> y_caps s p = (\<lambda>_. None)) \<and> y_queue s = (\<lambda>_. []) \<and> y_calls s = (\<lambda>_. [])"

lemma w_no_client: "w_quiet s \<Longrightarrow> \<not> client (w_config t) s x p"
  by (cases "p = ''d1''") (auto simp: client_def w_quiet_def w_config_def split: if_splits)

lemma w_settle: "w_quiet s \<Longrightarrow> w_quiet s' \<Longrightarrow> settle (w_config t) s s' = s'"
  by (simp add: settle_def w_no_client, simp add: w_quiet_def)

lemma w_leave:
  assumes "w_quiet s" "w_quiet s'"
  shows "leave (w_config t) s s' = s'"
proof -
  have "Agentic_Flow_System.strip (w_config t) s s' = s'" by (simp add: Agentic_Flow_System.strip_def unserved_def lost_server_def w_no_client[OF assms(1)] map_option.id[unfolded id_def])
  then show ?thesis unfolding leave_def using w_settle[OF assms(2,2)] by simp
qed

lemma w_fields:
  "g_kind (w_config t) ''o'' = Some Buffer" "g_kind (w_config t) ''o1'' = Some Sanitiser" "g_kind (w_config True) ''o11'' = Some Tool"
  "g_server (w_config t) ''o'' = Some ''d1''" "g_server (w_config t) ''o1'' = Some ''d1''" "g_server (w_config t) ''o11'' = None"
  "g_label (w_config t) ''o'' = {''l''}" "g_label (w_config t) ''o1'' = {}" "g_label (w_config t) ''o11'' = {}"
  "g_clear (w_config t) ''o'' = Some {}" "g_clear (w_config t) ''o1'' = None" "g_clear (w_config True) ''o11'' = None"
  "g_san (w_config t) ''o1'' = Some (''o1'', \<lambda>_. True)" "g_san (w_config t) ''o11'' = None" "g_answer (w_config t) x r ds = [r]"
  by (simp_all add: w_config_def)

lemma w_quiet_given: "w_quiet (w_boot d)" "w_quiet (w_given d x h ds)"
  by (simp_all add: w_quiet_def w_boot_def yboot_def w_given_def)

definition w_reading :: "string \<Rightarrow> obs list \<Rightarrow> sys" where
  "w_reading d h = (w_boot d)\<lparr>y_taint := (\<lambda>_. {})(''d1'' := {''l''}),
    y_caps := (\<lambda>_ _. None)(''d1'' := [1 \<mapsto> w_cap ''o'' {Read} None]), y_next := (\<lambda>_. 1)(''d1'' := 2), y_seen := (\<lambda>_. [])(''d1'' := h)\<rparr>"

lemma w_quiet_reading: "w_quiet (w_reading d h)"
  by (simp add: w_quiet_def w_boot_def yboot_def w_reading_def)

lemma w_raise:
  assumes "w_quiet s"
  shows "Agentic_Flow_System.raise (w_config t) ''d1'' l s = s\<lparr>y_taint := (y_taint s)(''d1'' := y_taint s ''d1'' \<union> l),
    y_caps := (y_caps s)(''d1'' := \<lambda>k. if l \<subseteq> y_taint s ''d1'' then y_caps s ''d1'' k
      else map_option (cut_kcap (w_config t) (y_taint s ''d1'' \<union> l)) (y_caps s ''d1'' k))\<rparr>"
proof (cases "l \<subseteq> y_taint s ''d1''")
  case True
  then have "y_taint s ''d1'' \<union> l = y_taint s ''d1''" by blast
  then show ?thesis using True by (simp add: Agentic_Flow_System.raise_def)
next
  case False
  let ?s = "s\<lparr>y_taint := (y_taint s)(''d1'' := y_taint s ''d1'' \<union> l),
    y_caps := (y_caps s)(''d1'' := \<lambda>k. map_option (cut_kcap (w_config t) (y_taint s ''d1'' \<union> l)) (y_caps s ''d1'' k))\<rparr>"
  have "w_quiet ?s" using assms by (simp add: w_quiet_def)
  then show ?thesis using False w_settle[OF assms] by (simp add: Agentic_Flow_System.raise_def monitor_pd_def)
qed

lemma w_grant: "ystep (w_config t) prog (Ask (SGrant ''d1'' ''o'' {Read})) (w_boot d) = w_reading d []"
proof -
  have q: "w_quiet (add_kcap ''d1'' c (w_boot d))" for c by (simp add: add_kcap_def w_quiet_def w_boot_def yboot_def)
  have "sup_raw (w_config t) (SGrant ''d1'' ''o'' {Read}) (w_boot d) = w_reading d []"
    by (simp add: w_fields is_mem_def unsafe_def outbound_def issue_kcap_def w_raise[OF q] monitor_pd_def Let_def)
      (simp add: add_kcap_def w_reading_def w_boot_def yboot_def w_cap_def cut_kcap_def w_fields clears_def fun_eq_iff)
  then show ?thesis by (simp add: sup_step_def w_leave w_quiet_given w_quiet_reading del: sup_raw.simps)
qed

lemma w_gives:
  "ystep (w_config t) prog (Ask (SDeclassify ''d1'' ''o1'' 3)) (w_reading d []) = w_given d ''o1'' [] []"
  "ystep (w_config True) prog (Ask (SMint ''d1'' ''o11'' {Call} 3)) (w_reading d []) = w_given d ''o11'' [] []"
proof -
  have b: "y_badges (w_reading d []) = (\<lambda>_. {})" "y_next (w_reading d []) = (\<lambda>_. 1)(''d1'' := 2)" by (simp_all add: w_reading_def w_boot_def yboot_def)
  have "sup_raw (w_config t) (SDeclassify ''d1'' ''o1'' 3) (w_reading d []) = w_given d ''o1'' [] []"
    by (simp add: w_fields holds_selected_def b monitor_pd_def)
      (simp add: add_kcap_def use_kbadge_def w_reading_def w_given_def w_boot_def yboot_def w_cap_def fun_eq_iff)
  then show "ystep (w_config t) prog (Ask (SDeclassify ''d1'' ''o1'' 3)) (w_reading d []) = w_given d ''o1'' [] []"
    by (simp add: sup_step_def w_leave w_quiet_given w_quiet_reading del: sup_raw.simps)
  have "sup_raw (w_config True) (SMint ''d1'' ''o11'' {Call} 3) (w_reading d []) = w_given d ''o11'' [] []"
    by (simp add: w_fields holds_selected_def unsafe_def clears_def b monitor_pd_def mint_kcap_def Agentic_Flow_System.raise_def)
      (simp add: add_kcap_def use_kbadge_def w_reading_def w_given_def w_boot_def yboot_def w_cap_def fun_eq_iff)
  then show "ystep (w_config True) prog (Ask (SMint ''d1'' ''o11'' {Call} 3)) (w_reading d []) = w_given d ''o11'' [] []"
    by (simp add: sup_step_def w_leave w_quiet_given w_quiet_reading del: sup_raw.simps)
qed

lemma w_view:
  "y_caps (w_given d x h ds) ''d1'' 1 = Some (w_cap ''o'' {Read} None)" "y_caps (w_given d x h ds) ''d1'' 2 = Some (w_cap x {Call} (Some 3))"
  "y_seen (w_given d x h ds) ''d1'' = h" "y_taint (w_given d x h ds) ''d1'' = {''l''}" "y_mem (w_given d x h ds) ''o'' = d"
  "y_recv (w_given d x h ds) x = ds" "y_resp (w_given d x h ds) y = ''''"
  "y_caps (w_reading d h) ''d1'' 1 = Some (w_cap ''o'' {Read} None)" "y_seen (w_reading d h) ''d1'' = h" "y_taint (w_reading d h) ''d1'' = {''l''}"
  "y_mem (w_reading d h) ''o'' = d"
  by (simp_all add: w_given_def w_reading_def w_boot_def yboot_def)

lemma w_cap_fields: "k_obj (w_cap x R b) = x" "k_rights (w_cap x R b) = R" "k_badge (w_cap x R b) = b"
  by (simp_all add: w_cap_def)

lemma w_given_upd:
  "tell {''d1''} a (w_given d x h ds) = w_given d x (h @ [a]) ds" "put x e (w_given d x h ds) = w_given d x h (ds @ [e])"
  "tell {''d1''} a (w_reading d h) = w_reading d (h @ [a])"
  by (simp_all add: tell_def put_def w_given_def w_reading_def w_boot_def yboot_def fun_eq_iff)

lemma w_goes:
  assumes a: "prog ''d1'' h {''l''} (y_caps (w_given d x h ds) ''d1'') = a"
  shows "a = DRead 1 \<Longrightarrow> ystep (w_config t) prog (Go ''d1'') (w_given d x h ds) = w_given d x (h @ [Data [d]]) ds"
    and "a = DRead 0 \<Longrightarrow> ystep (w_config t) prog (Go ''d1'') (w_given d x h ds) = w_given d x (h @ [Refused]) ds"
    and "a = DCall 2 e False \<Longrightarrow> x = ''o1'' \<Longrightarrow> ystep (w_config t) prog (Go ''d1'') (w_given d x h ds) = w_given d x (h @ [Data [''delivered'']]) (ds @ [e])"
    and "a = DCall 2 e False \<Longrightarrow> x = ''o11'' \<Longrightarrow> ystep (w_config True) prog (Go ''d1'') (w_given d x h ds) = w_given d x (h @ [Data ['''']]) (ds @ [e])"
proof -
  have none: "y_caps (w_given d x h ds) ''d1'' 0 = None" by (simp add: w_given_def)
  have go: "ystep (w_config t) prog (Go ''d1'') (w_given d x h ds) = w_given d x h' ds'"
    if "dom_raw (w_config t) ''d1'' a (w_given d x h ds) = w_given d x h' ds'" for h' ds' t
    using that by (simp add: dom_step_def w_view a w_leave w_quiet_given del: dom_raw.simps)
  show "a = DRead 1 \<Longrightarrow> ystep (w_config t) prog (Go ''d1'') (w_given d x h ds) = w_given d x (h @ [Data [d]]) ds"
    by (rule go) (simp add: w_view w_cap_fields w_fields is_mem_def w_given_upd Agentic_Flow_System.raise_def Let_def del: One_nat_def)
  show "a = DRead 0 \<Longrightarrow> ystep (w_config t) prog (Go ''d1'') (w_given d x h ds) = w_given d x (h @ [Refused]) ds"
    by (rule go) (simp add: none w_given_upd)
  show "a = DCall 2 e False \<Longrightarrow> x = ''o1'' \<Longrightarrow> ystep (w_config t) prog (Go ''d1'') (w_given d x h ds) = w_given d x (h @ [Data [''delivered'']]) (ds @ [e])"
    by (rule go) (simp add: w_view w_cap_fields w_fields w_given_upd Let_def)
  show "a = DCall 2 e False \<Longrightarrow> x = ''o11'' \<Longrightarrow> ystep (w_config True) prog (Go ''d1'') (w_given d x h ds) = w_given d x (h @ [Data ['''']]) (ds @ [e])"
    by (rule go) (simp add: w_view w_cap_fields w_fields w_given_upd Agentic_Flow_System.raise_def Let_def)
qed

section \<open>What the model does in the example\<close>

definition w_end :: "bool \<Rightarrow> obj_id" where
  "w_end tool = (if tool then ''o11'' else ''o1'')"

definition w_asks :: "bool \<Rightarrow> sys_event list" where
  "w_asks tool = [Ask (SGrant ''d1'' ''o'' {Read}), Ask (if tool then SMint ''d1'' ''o11'' {Call} 3 else SDeclassify ''d1'' ''o1'' 3)]"

lemma w_asked: "yrun (w_config t) prog (w_asks t @ es) (w_boot d) = yrun (w_config t) prog es (w_given d (w_end t) [] [])"
  by (cases t) (simp_all add: w_asks_def w_end_def yrun_def w_grant w_gives del: ystep.simps)

lemma w_limits:
  assumes "n = (if t then 3 else 2)"
  shows "''d1'' \<in> l_doms (limits_of (w_sys n) pool)" "''o'' \<in> l_reach (limits_of (w_sys n) pool) p"
    "w_end t \<in> l_reach (limits_of (w_sys n) pool) p"
    "l_slots (limits_of (w_sys n) pool) = 64" "l_badge (limits_of (w_sys n) pool) = 255" "l_pool (limits_of (w_sys n) pool) = pool"
proof -
  have o: "''o'' \<in> c_obj_name w_cfg ` {ob. ob < n}" "w_end t \<in> c_obj_name w_cfg ` {ob. ob < n}"
    using assms w_names by (auto simp: w_end_def intro: image_eqI[of _ _ 0] image_eqI[of _ _ 1] image_eqI[of _ _ 2])
  have "''d1'' \<in> c_pd_name w_cfg ` {pd. pd < 2}" using w_names(4) by (intro image_eqI[of _ _ 1]) simp_all
  then show "''d1'' \<in> l_doms (limits_of (w_sys n) pool)" "''o'' \<in> l_reach (limits_of (w_sys n) pool) p"
    "w_end t \<in> l_reach (limits_of (w_sys n) pool) p"
    "l_slots (limits_of (w_sys n) pool) = 64" "l_badge (limits_of (w_sys n) pool) = 255" "l_pool (limits_of (w_sys n) pool) = pool"
    using o unfolding limits_of_def c_limits_def w_sys_def by simp_all
qed

lemma w_asks_fit:
  assumes n: "n = (if t then 3 else 2)"
  shows "run_fits (w_config t) (limits_of (w_sys n) 1) prog (w_asks t @ es) (w_boot d) =
    run_fits (w_config t) (limits_of (w_sys n) 1) prog es (w_given d (w_end t) [] [])"
proof -
  have "badged (w_reading d []) = {}" by (auto simp: badged_def w_reading_def w_boot_def yboot_def w_cap_def split: if_splits)
  moreover have "y_next (w_boot d) ''d1'' = 1" "y_next (w_reading d []) ''d1'' = 2" by (simp_all add: w_boot_def yboot_def w_reading_def)
  ultimately show ?thesis using w_limits[OF n, of 1]
    by (cases t) (simp_all add: w_asks_def w_end_def w_grant w_gives has_room_def mappable_def del: ystep.simps)
qed

text \<open>\<open>d1\<close> reads the buffer, and then sends \<open>e\<close> to where it can.\<close>

definition w_reports :: "(string \<Rightarrow> string) \<Rightarrow> pd_id \<Rightarrow> program" where
  "w_reports e p seen l caps = (case seen of [] \<Rightarrow> DRead 1 | Data ds # _ \<Rightarrow> DCall 2 (e (hd ds)) False | _ \<Rightarrow> DIdle)"

definition w_events :: "bool \<Rightarrow> sys_event list" where
  "w_events tool = w_asks tool @ [Go ''d1'', Go ''d1'']"

lemma w_reports_run:
  "yrun (w_config t) (w_reports e) (w_events t) (w_boot d) =
    w_given d (w_end t) [Data [d], Data [if t then '''' else ''delivered'']] [e d]"
  unfolding w_events_def w_asked by (cases t) (simp_all add: yrun_def w_end_def w_goes w_reports_def del: ystep.simps)

lemma w_reports_fit:
  assumes "n = (if t then 3 else 2)"
  shows "run_fits (w_config t) (limits_of (w_sys n) 1) (w_reports e) (w_events t) (w_boot d)"
  unfolding w_events_def w_asks_fit[OF assms]
  by (cases t) (simp_all add: w_end_def w_goes w_reports_def w_view del: ystep.simps)

lemma w_reports_releases:
  "releases (w_config t) L (w_reports e) (w_events t) (w_boot d) = [None, None, None, if t then None else Some (''o1'', e d)]"
  unfolding w_events_def w_asks_def append.simps releases.simps
  by (cases t) (simp_all add: w_grant w_gives w_goes w_reports_def release_def visible_def w_view w_cap_fields w_fields del: ystep.simps One_nat_def)

section \<open>The C monitor in the example\<close>

lemma w_sys_see:
  assumes "n = (if t then 3 else 2)"
  shows "config_of (w_sys n) = w_config t" "see_run (model_of (w_sys n) (w_data d)) = w_boot d"
    "see_run (rrun prog es (model_of (w_sys n) (w_data d))) = yrun (w_config t) prog es (w_boot d)"
proof -
  have n: "n = 2 \<or> n = 3" using assms by (cases t) auto
  show g: "config_of (w_sys n) = w_config t" using assms w_config_of by (cases t) auto
  show b: "see_run (model_of (w_sys n) (w_data d)) = w_boot d" unfolding w_boot_def by (rule w_see[OF n])
  obtain a where a: "boots (w_sys n) (w_data d) a" using w_boots[OF n] by blast
  show "see_run (rrun prog es (model_of (w_sys n) (w_data d))) = yrun (w_config t) prog es (w_boot d)"
    using monitor_implementation.run_see[OF c_implements[OF a], of prog es "w_data d"] unfolding g b .
qed

lemma w_c_rel:
  assumes n: "n = (if t then 3 else 2)" and run: "c_run (w_sys n) c_works prog es (w_data d) c"
    and fits: "run_fits (w_config t) (limits_of (w_sys n) pool) prog es (w_boot d)"
  obtains x where "c_rel (w_config t) w_cfg w_mon 2 n c x" "see_run x = yrun (w_config t) prog es (w_boot d)"
proof -
  have "c_rel (config_of (w_sys n)) (i_names (w_sys n)) (i_mon (w_sys n)) (i_pds (w_sys n)) (i_count (w_sys n)) c
      (rrun prog es (model_of (w_sys n) (w_data d)))"
    by (rule c_run_rel[OF _ run]) (use fits in \<open>simp add: w_sys_see[OF n] del: fst_conv\<close>)
  then show ?thesis using that w_sys_see[OF n] unfolding w_sys_see(1)[OF n] by (simp add: w_sys_def)
qed

text \<open>What the C monitor ends with in the run above.\<close>

lemma w_reports_c:
  assumes n: "n = (if t then 3 else 2)" and run: "c_run (w_sys n) c_works (w_reports e) (w_events t) (w_data d) c"
  shows "c_taint w_cfg w_mon c ''d1'' = {''l''}" "c_seen c ''d1'' = [Data [d], Data [if t then '''' else ''delivered'']]"
    "c_recv c (w_end t) = [e d]" "c_usable (w_sys m) c ''d1'' 1 = Some (''o'', {Read})" "c_usable (w_sys m) c ''d1'' 2 = Some (w_end t, {Call})"
proof -
  obtain x where rel: "c_rel (w_config t) w_cfg w_mon 2 n c x"
    and x: "see_run x = w_given d (w_end t) [Data [d], Data [if t then '''' else ''delivered'']] [e d]"
    by (rule w_c_rel[OF n run w_reports_fit[OF n]]) (simp only: w_reports_run)
  show "c_taint w_cfg w_mon c ''d1'' = {''l''}" "c_seen c ''d1'' = [Data [d], Data [if t then '''' else ''delivered'']]"
    "c_recv c (w_end t) = [e d]"
    unfolding c_rel_taint[OF rel] c_rel_seen[OF rel] c_rel_received[OF rel] x w_view by (rule refl)+
  have h: "c_held w_cfg w_mon c ''d1'' 1 = Some (''o'', {Read})" "c_held w_cfg w_mon c ''d1'' 2 = Some (w_end t, {Call})"
    unfolding c_rel_held[OF rel] x w_view by (simp_all add: w_cap_fields)
  show "c_usable (w_sys m) c ''d1'' 1 = Some (''o'', {Read})" "c_usable (w_sys m) c ''d1'' 2 = Some (w_end t, {Call})"
    using h c_rel_runs[OF rel h(1)] unfolding c_usable_def w_sys_def by simp_all
qed

end
