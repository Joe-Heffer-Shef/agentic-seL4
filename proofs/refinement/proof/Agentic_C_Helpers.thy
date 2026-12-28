(*
 * What the small functions in core.c do, and the platform calls they make.
 *)

theory Agentic_C_Helpers
  imports Agentic_C_Frames
begin

section \<open>Pure helper specifications\<close>

lemma is_memory'_spec:
  assumes "mon_valid s m" "ob < 32"
  shows "is_memory' (obj_ptr m ob) \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> r = (if to_kind (kind_C (get_c_obj s m ob)) \<in> {Buffer, Store} then 1 else 0) \<rbrace>"
  unfolding is_memory'_def
  apply runs_to_vcg
  using mon_validD(4)[OF assms]
  by (auto simp: to_kind_def AGENTIC_KIND_BUFFER_def
      AGENTIC_KIND_STORE_def AGENTIC_KIND_TOOL_def AGENTIC_KIND_SANITISER_def split: if_splits)

lemma admits'_spec:
  assumes "base_state_rel cfg m s st" "ob < obj_cnt s m"
    and "m_objects st (c_obj_name cfg ob) = Some ao"
  shows "admits' (obj_ptr m ob) tw \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> (r \<noteq> 0 \<longleftrightarrow> admits ao (bits_to_label (c_lbl_name cfg) tw)) \<rbrace>"
proof -
  have mv: "mon_valid s m" and oc: "obj_cnt s m \<le> 32" and cok: "c_cfg_ok cfg"
    using base_state_rel_parts[OF assms(1)] by simp_all
  have ob32: "ob < 32" using assms(2) oc by simp
  from base_state_rel_objD[OF assms(1,2)]
  obtain ao' where ao': "m_objects st (c_obj_name cfg ob) = Some ao'"
    and rel: "obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) ob (get_c_obj s m ob) ao'" by blast
  have vk: "valid_kind_word (kind_C (get_c_obj s m ob))"
    and san: "to_kind (kind_C (get_c_obj s m ob)) = Sanitiser \<longrightarrow> clearance_C (get_c_obj s m ob) = -1"
    and kind: "o_kind ao' = to_kind (kind_C (get_c_obj s m ob))"
    and lbl: "o_label ao' = bits_to_label (c_lbl_name cfg) (label_C (get_c_obj s m ob))"
    and clr: "o_clearance ao' = to_clearance (c_lbl_name cfg) (to_kind (kind_C (get_c_obj s m ob))) (clearance_C (get_c_obj s m ob))"
    using rel unfolding obj_rel_def by simp_all
  have [simp]: "ao' = ao" using ao' assms(3) by simp
  have inj: "inj_on (c_lbl_name cfg) {..<64}" using cok unfolding c_cfg_ok_def by simp
  show ?thesis
    unfolding admits'_def
    supply is_memory'_spec[OF mv ob32, runs_to_vcg]
    apply runs_to_vcg
    using mon_validD(4)[OF mv ob32] vk san kind lbl clr inj
    apply (auto simp: admits_def eff_clearance_def to_clearance_def bits_to_label_subset_iff)
    done
qed

lemma valid_rights'_spec:
  "valid_rights' rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> (r \<noteq> 0 \<longleftrightarrow> (rs \<noteq> 0 \<and> valid_rights_word rs)) \<rbrace>"
  unfolding valid_rights'_def
  by runs_to_vcg (auto simp: mask_consts_eq valid_rights_word_def)

lemma must_wait'_spec:
  assumes "mon_valid s m" "ob < 32"
  shows "must_wait' (obj_ptr m ob) removed \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> (r \<noteq> 0 \<longleftrightarrow>
        to_kind (kind_C (get_c_obj s m ob)) \<notin> {Buffer, Store} \<and> removed AND MASK_WC \<noteq> 0) \<rbrace>"
  unfolding must_wait'_def
  supply is_memory'_spec[OF assms, runs_to_vcg]
  by runs_to_vcg (auto simp: mask_consts_eq)

lemma valid_slot'_spec:
  assumes "mon_valid s m" "pd_cnt s m \<le> 16"
    and "\<forall>pd < pd_cnt s m. slots_C (get_c_pd s m pd) \<le> 64"
  shows "valid_slot' m pd sl \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> (r \<noteq> 0 \<longleftrightarrow>
        pd < pd_cnt s m \<and> 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<and>
        live_C (get_c_cap s m pd sl) \<noteq> 0) \<rbrace>"
  unfolding valid_slot'_def
  using assms
  by runs_to_vcg (auto dest!: mon_validD simp: unat_arith_simps)

section \<open>Platform boundary and reply specifications\<close>

lemma reply'_spec:
  "reply' st v \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> status_C r = word_of_int st \<and> value_C r = v \<rbrace>"
  unfolding reply'_def by runs_to_vcg

lemma agentic_plat_suspend'_ok:
  assumes "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_plat_suspend' pd \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_suspend pd (phantom_machine_state_'' s)\<rparr> \<rbrace>"
  using assms unfolding agentic_plat_suspend'_def by runs_to_vcg (auto simp: plat_outcome_def)

lemma agentic_plat_resume'_ok:
  assumes "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_plat_resume' pd \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_resume pd (phantom_machine_state_'' s)\<rparr> \<rbrace>"
  using assms unfolding agentic_plat_resume'_def by runs_to_vcg (auto simp: plat_outcome_def)

lemma agentic_plat_install'_ok:
  assumes "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_plat_install' holder sl ob rs b \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_install holder sl ob rs b (phantom_machine_state_'' s)\<rparr> \<rbrace>"
  using assms unfolding agentic_plat_install'_def by runs_to_vcg (auto simp: plat_outcome_def)

lemma agentic_plat_revoke'_ok:
  assumes "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_plat_revoke' holder sl \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_revoke holder sl (phantom_machine_state_'' s)\<rparr> \<rbrace>"
  using assms unfolding agentic_plat_revoke'_def by runs_to_vcg (auto simp: plat_outcome_def)

lemma agentic_plat_narrow'_ok:
  assumes "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_plat_narrow' holder sl rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_set_rights holder sl rs (phantom_machine_state_'' s)\<rparr> \<rbrace>"
  using assms unfolding agentic_plat_narrow'_def by runs_to_vcg (auto simp: plat_outcome_def)

lemma agentic_plat_cut_off'_ok:
  assumes "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_plat_cut_off' holder sl rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_set_rights holder sl rs (phantom_machine_state_'' s)\<rparr> \<rbrace>"
  using assms unfolding agentic_plat_cut_off'_def by runs_to_vcg (auto simp: plat_outcome_def)

lemma agentic_plat_map'_ok:
  assumes "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_plat_map' pd ob rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_map pd ob rs (phantom_machine_state_'' s)\<rparr> \<rbrace>"
  using assms unfolding agentic_plat_map'_def by runs_to_vcg (auto simp: plat_outcome_def)

lemma agentic_plat_unmap'_ok:
  assumes "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_plat_unmap' pd ob \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_unmap pd ob (phantom_machine_state_'' s)\<rparr> \<rbrace>"
  using assms unfolding agentic_plat_unmap'_def by runs_to_vcg (auto simp: plat_outcome_def)

lemma agentic_plat_wipe'_ok:
  assumes "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_plat_wipe' ob \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_wipe ob (phantom_machine_state_'' s)\<rparr> \<rbrace>"
  using assms unfolding agentic_plat_wipe'_def by runs_to_vcg (auto simp: plat_outcome_def)

lemma agentic_plat_ask_server'_ok:
  assumes "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_plat_ask_server' ep b dr ab \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_ask_server ep b (dr \<noteq> 0) (ab \<noteq> 0) (phantom_machine_state_'' s)\<rparr> \<rbrace>"
  using assms unfolding agentic_plat_ask_server'_def by runs_to_vcg (auto simp: plat_outcome_def)

lemma agentic_plat_suspend'_gen:
  "agentic_plat_suspend' pd \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_suspend pd (phantom_machine_state_'' s)\<rparr>) \<or>
                 (r = 0 \<and> s' = s \<and> \<not> plat_ok (phantom_machine_state_'' s)) \<rbrace>"
  unfolding agentic_plat_suspend'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma agentic_plat_resume'_gen:
  "agentic_plat_resume' pd \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_resume pd (phantom_machine_state_'' s)\<rparr>) \<or>
                 (r = 0 \<and> s' = s \<and> \<not> plat_ok (phantom_machine_state_'' s)) \<rbrace>"
  unfolding agentic_plat_resume'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma agentic_plat_install'_gen:
  "agentic_plat_install' holder sl ob rs b \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_install holder sl ob rs b (phantom_machine_state_'' s)\<rparr>) \<or>
                 (r = 0 \<and> s' = s \<and> \<not> plat_ok (phantom_machine_state_'' s)) \<rbrace>"
  unfolding agentic_plat_install'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma agentic_plat_revoke'_gen:
  "agentic_plat_revoke' holder sl \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_revoke holder sl (phantom_machine_state_'' s)\<rparr>) \<or>
                 (r = 0 \<and> \<not> plat_ok (phantom_machine_state_'' s) \<and>
                  (\<exists>ps' \<in> plat_less_cap holder sl (phantom_machine_state_'' s). s' = s\<lparr>phantom_machine_state_'' := ps'\<rparr>)) \<rbrace>"
  unfolding agentic_plat_revoke'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma agentic_plat_narrow'_gen:
  "agentic_plat_narrow' holder sl rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_set_rights holder sl rs (phantom_machine_state_'' s)\<rparr>) \<or>
                 (r = 0 \<and> \<not> plat_ok (phantom_machine_state_'' s) \<and>
                  (\<exists>ps' \<in> plat_less_cap holder sl (phantom_machine_state_'' s). s' = s\<lparr>phantom_machine_state_'' := ps'\<rparr>)) \<rbrace>"
  unfolding agentic_plat_narrow'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma agentic_plat_cut_off'_gen:
  "agentic_plat_cut_off' holder sl rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_set_rights holder sl rs (phantom_machine_state_'' s)\<rparr>) \<or>
                 (r = 0 \<and> \<not> plat_ok (phantom_machine_state_'' s) \<and>
                  (\<exists>ps' \<in> plat_less_cap holder sl (phantom_machine_state_'' s). s' = s\<lparr>phantom_machine_state_'' := ps'\<rparr>)) \<rbrace>"
  unfolding agentic_plat_cut_off'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma agentic_plat_map'_gen:
  "agentic_plat_map' pd ob rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_map pd ob rs (phantom_machine_state_'' s)\<rparr>) \<or>
                 (r = 0 \<and> \<not> plat_ok (phantom_machine_state_'' s) \<and>
                  (\<exists>ps' \<in> plat_less_access pd ob (phantom_machine_state_'' s). s' = s\<lparr>phantom_machine_state_'' := ps'\<rparr>)) \<rbrace>"
  unfolding agentic_plat_map'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma agentic_plat_unmap'_gen:
  "agentic_plat_unmap' pd ob \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_unmap pd ob (phantom_machine_state_'' s)\<rparr>) \<or>
                 (r = 0 \<and> \<not> plat_ok (phantom_machine_state_'' s) \<and>
                  (\<exists>ps' \<in> plat_less_access pd ob (phantom_machine_state_'' s). s' = s\<lparr>phantom_machine_state_'' := ps'\<rparr>)) \<rbrace>"
  unfolding agentic_plat_unmap'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma agentic_plat_wipe'_gen:
  "agentic_plat_wipe' ob \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_wipe ob (phantom_machine_state_'' s)\<rparr>) \<or>
                 (r = 0 \<and> s' = s \<and> \<not> plat_ok (phantom_machine_state_'' s)) \<rbrace>"
  unfolding agentic_plat_wipe'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma agentic_plat_ask_server'_gen:
  "agentic_plat_ask_server' ep b dr ab \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_ask_server ep b (dr \<noteq> 0) (ab \<noteq> 0) (phantom_machine_state_'' s)\<rparr>) \<or>
                 (r = 0 \<and> \<not> plat_ok (phantom_machine_state_'' s) \<and>
                  (\<exists>ps' \<in> plat_part_answer ep b (dr \<noteq> 0) (ab \<noteq> 0) (phantom_machine_state_'' s). s' = s\<lparr>phantom_machine_state_'' := ps'\<rparr>)) \<rbrace>"
  unfolding agentic_plat_ask_server'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma plat_ok_updates [simp]:
  "plat_ok (plat_do_suspend pd ps) = plat_ok ps"
  "plat_ok (plat_do_resume pd ps) = plat_ok ps"
  "plat_ok (plat_do_map pd ob rs ps) = plat_ok ps"
  "plat_ok (plat_do_unmap pd ob ps) = plat_ok ps"
  "plat_ok (plat_do_wipe ob ps) = plat_ok ps"
  "plat_ok (plat_do_ask_server ep b dr ab ps) = plat_ok ps"
  "plat_ok (plat_do_install pd sl ob rs b ps) = plat_ok ps"
  "plat_ok (plat_do_revoke pd sl ps) = plat_ok ps"
  "plat_ok (plat_do_set_rights pd sl rs ps) = plat_ok ps"
  by (simp_all add: plat_do_suspend_def plat_do_resume_def plat_do_map_def
      plat_do_install_def plat_do_revoke_def plat_do_set_rights_def plat_set_cap_def
      plat_do_unmap_def plat_do_wipe_def plat_do_ask_server_def)

section \<open>Functions that read or change the monitor's state\<close>

text \<open>Arithmetic for loops over at most 64 slots or 16 domains.\<close>

lemma unat_Suc_32: "a \<le> 64 \<Longrightarrow> unat (a + 1) = Suc (unat a)" for a :: "32 word"
  by (rule unat_Suc2) auto

lemmas word_nat = word_le_nat_alt word_less_nat_alt word_unat_eq_iff

lemma loop_step:
  fixes a n k :: "32 word"
  assumes a: "a \<le> n" and n: "n \<le> 64"
  shows "a < 0x41" "a + 1 \<le> n + 1" "1 \<le> a + 1" "k < a + 1 \<longleftrightarrow> k < a \<or> k = a"
    "Suc (unat n) - unat (a + 1) < Suc (unat n) - unat a"
proof -
  have "a \<le> 64" using a n by (rule order_trans)
  note s = unat_Suc_32[OF this] unat_Suc_32[OF n]
  have le: "unat a \<le> unat n" "unat n \<le> 64" using a n by (simp_all add: word_le_nat_alt)
  show "a < 0x41" "a + 1 \<le> n + 1" "1 \<le> a + 1" "Suc (unat n) - unat (a + 1) < Suc (unat n) - unat a"
    using le by (simp_all add: word_le_nat_alt word_less_nat_alt s)
  show "k < a + 1 \<longleftrightarrow> k < a \<or> k = a"
    by (simp only: word_nat s less_Suc_eq)
qed

lemma loop_start: "n \<le> 64 \<Longrightarrow> 1 \<le> n + 1" for n :: "32 word"
  by (simp add: word_le_nat_alt unat_Suc_32)

lemma loop_exit:
  fixes a n k :: "32 word"
  assumes "\<not> a \<le> n" "a \<le> n + 1" "n \<le> 64"
  shows "k < a \<longleftrightarrow> k \<le> n"
proof -
  have "unat a = Suc (unat n)"
    using assms(1,2) unat_Suc_32[OF assms(3)] by (simp add: word_le_nat_alt)
  then show ?thesis by (simp add: word_le_nat_alt word_less_nat_alt less_Suc_eq_le)
qed

lemma count_step:
  fixes a n k :: "32 word"
  assumes a: "a < n" and n: "n \<le> 16"
  shows "a < 0x10" "a + 1 \<le> n" "k < a + 1 \<longleftrightarrow> k < a \<or> k = a"
    "unat n - unat (a + 1) < unat n - unat a"
proof -
  have le: "unat a < unat n" "unat n \<le> 16"
    using a n by (simp_all add: word_le_nat_alt word_less_nat_alt)
  then have "a \<le> 64" by (simp add: word_le_nat_alt)
  note s = unat_Suc_32[OF this]
  show "a < 0x10" "a + 1 \<le> n" "unat n - unat (a + 1) < unat n - unat a"
    using le by (simp_all add: word_le_nat_alt word_less_nat_alt s)
  show "k < a + 1 \<longleftrightarrow> k < a \<or> k = a"
    by (simp only: word_nat s less_Suc_eq)
qed

lemma cap_fields_upd:
  "(\<lambda>h. h(p := badge_C_update (\<lambda>_. b) (h p))) \<circ> ((\<lambda>h. h(p := issued_C_update (\<lambda>_. i) (h p))) \<circ>
     ((\<lambda>h. h(p := rights_C_update (\<lambda>_. r) (h p))) \<circ> ((\<lambda>h. h(p := object_C_update (\<lambda>_. ob) (h p))) \<circ>
       (\<lambda>h. h(p := live_C_update (\<lambda>_. l) (h p)))))) = (\<lambda>h. h(p := agentic_cap_C l ob r i b))"
proof (rule ext)
  fix h show "((\<lambda>h. h(p := badge_C_update (\<lambda>_. b) (h p))) \<circ> ((\<lambda>h. h(p := issued_C_update (\<lambda>_. i) (h p))) \<circ>
     ((\<lambda>h. h(p := rights_C_update (\<lambda>_. r) (h p))) \<circ> ((\<lambda>h. h(p := object_C_update (\<lambda>_. ob) (h p))) \<circ>
       (\<lambda>h. h(p := live_C_update (\<lambda>_. l) (h p))))))) h = h(p := agentic_cap_C l ob r i b)"
    by (cases "h p") simp
qed

lemma holder_has'_spec:
  assumes mv: "mon_valid s m" and pd: "pd < 16"
    and sl_b: "slots_C (get_c_pd s m pd) \<le> 64"
  shows "holder_has' m pd ob rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> (r \<noteq> 0 \<longleftrightarrow>
        (\<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<and>
          live_C (get_c_cap s m pd sl) \<noteq> 0 \<and>
          object_C (get_c_cap s m pd sl) = ob \<and>
          rights_C (get_c_cap s m pd sl) AND rs \<noteq> 0)) \<rbrace>"
proof -
  let ?n = "slots_C (get_c_pd s m pd)"
  let ?hit = "\<lambda>sl. live_C (get_c_cap s m pd sl) \<noteq> 0 \<and> object_C (get_c_cap s m pd sl) = ob \<and>
                   rights_C (get_c_cap s m pd sl) AND rs \<noteq> 0"
  let ?I = "\<lambda>rv t. t = s \<and> (case rv of
      Result sl \<Rightarrow> 1 \<le> sl \<and> sl \<le> ?n + 1 \<and> (\<forall>k. 1 \<le> k \<and> k < sl \<longrightarrow> \<not> ?hit k)
    | Exn v \<Rightarrow> v = (1 :: 8 word) \<and> (\<exists>k. 1 \<le> k \<and> k \<le> ?n \<and> ?hit k))"
  note n = pds_C_heap_monitor_eq[OF pd]
  note init = loop_start[OF sl_b]
  show ?thesis
    unfolding holder_has'_def
    apply runs_to_vcg
    subgoal using pd by simp
    subgoal using mon_validD(1)[OF mv] by simp
    apply (rule runs_to_whileLoop_exn'[where
        R="measure (\<lambda>(sl, _). Suc (unat ?n) - unat sl)" and I="?I"])
    subgoal for a t
      apply (clarsimp simp: n)
      apply runs_to_vcg
      using mon_validD(3)[OF mv pd, of a] loop_step[OF _ sl_b, of a]
      apply (auto simp: n)
      done
    subgoal for a t
      by (clarsimp simp: n)
    subgoal for a t by auto
    subgoal by (rule wf_measure)
    subgoal using init by (auto dest: order.strict_trans1)
    done
qed

lemma c_memory_rights_step:
  fixes sl n :: "32 word"
  assumes "1 \<le> sl" "sl \<le> n" "n \<le> 64"
  shows "c_memory_rights_upto s m pd ob (unat (sl + 1) - Suc 0) =
    (let cc = get_c_cap s m pd sl; acc = c_memory_rights_upto s m pd ob (unat sl - Suc 0) in
     if live_C cc \<noteq> 0 \<and> object_C cc = ob then acc OR (rights_C cc AND MASK_RW) else acc)"
proof -
  have "sl \<le> 64" using assms(2,3) by (rule order_trans)
  then have "unat (sl + 1) - Suc 0 = Suc (unat sl - Suc 0)"
    using assms(1) unat_Suc_32[of sl] by (simp add: word_le_nat_alt)
  moreover have "(of_nat (Suc (unat sl - Suc 0)) :: 32 word) = sl"
    using assms(1) by (simp add: word_le_nat_alt)
  ultimately show ?thesis by (simp only: c_memory_rights_upto.simps Let_def)
qed

lemma memory_rights'_spec:
  assumes mv: "mon_valid s m" and pd: "pd < 16"
    and sl_b: "slots_C (get_c_pd s m pd) \<le> 64"
  shows "memory_rights' m pd ob \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> r = c_memory_rights s m pd ob \<rbrace>"
proof -
  let ?n = "slots_C (get_c_pd s m pd)"
  let ?r = "\<lambda>sl. c_memory_rights_upto s m pd ob (unat sl - Suc 0)"
  let ?I = "\<lambda>(rs, sl) t. t = s \<and> 1 \<le> sl \<and> sl \<le> ?n + 1 \<and> rs = ?r sl"
  note n = pds_C_heap_monitor_eq[OF pd]
  note init = loop_start[OF sl_b]
  have done_eq: "unat sl - Suc 0 = unat ?n" if "\<not> sl \<le> ?n" "sl \<le> ?n + 1" for sl
    using that unat_Suc_32[OF sl_b] by (simp add: word_le_nat_alt)
  show ?thesis
    unfolding memory_rights'_def
    apply runs_to_vcg
    subgoal using pd by simp
    subgoal using mon_validD(1)[OF mv] by simp
    apply (rule runs_to_whileLoop_res[where
        R="measure (\<lambda>((_, sl), _). Suc (unat ?n) - unat sl)" and I="?I"])
    subgoal for a t
      apply (cases a)
      subgoal for acc sl
        apply (clarsimp simp: n)
        apply runs_to_vcg
        using mon_validD(3)[OF mv pd, of sl] loop_step[OF _ sl_b, of sl]
          c_memory_rights_step[OF _ _ sl_b, of sl s m pd ob]
        apply (auto simp: n mask_consts_eq Let_def)
        done
      done
    subgoal for a t
      by (cases a) (auto simp: n done_eq c_memory_rights_def)
    subgoal by (rule wf_measure)
    subgoal using init by (auto dest: order.strict_trans1)
    done
qed

lemma has_client'_spec:
  assumes mv: "mon_valid s m" and ob: "ob < 32" and pc_b: "pd_cnt s m \<le> 16"
  shows "has_client' m (obj_ptr m ob) \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> (r \<noteq> 0 \<longleftrightarrow>
        (\<exists>pd < pd_cnt s m. mapped_C (get_c_obj s m ob).[unat pd] \<noteq> 0 \<and>
          pd \<noteq> server_C (get_c_obj s m ob))) \<rbrace>"
proof -
  let ?n = "pd_cnt s m"
  let ?hit = "\<lambda>pd. mapped_C (get_c_obj s m ob).[unat pd] \<noteq> 0 \<and> pd \<noteq> server_C (get_c_obj s m ob)"
  let ?I = "\<lambda>rv t. t = s \<and> (case rv of
      Result pd \<Rightarrow> pd \<le> ?n \<and> (\<forall>k < pd. \<not> ?hit k)
    | Exn v \<Rightarrow> v = (1 :: 8 word) \<and> (\<exists>k < ?n. ?hit k))"
  show ?thesis
    unfolding has_client'_def
    apply runs_to_vcg
    subgoal using mon_validD(1)[OF mv] by simp
    apply (rule runs_to_whileLoop_exn'[where
        R="measure (\<lambda>(pd, _). unat ?n - unat pd)" and I="?I"])
    subgoal for a t
      apply clarsimp
      apply runs_to_vcg
      using mon_validD(4)[OF mv ob] count_step[OF _ pc_b, of a]
      apply auto
      done
    subgoal for a t
      by clarsimp
    subgoal for a t by auto
    subgoal by (rule wf_measure)
    subgoal by auto
    done
qed

text \<open>Domain suspension lifecycle helpers: @{const suspend'}, @{const resume'}, @{const begin'}, @{const end'}.\<close>

lemma suspend'_ok:
  assumes mv: "mon_valid s m" and pd: "pd < 16"
    and susp: "suspensions_C (get_c_pd s m pd) = 0"
    and fail: "failed_C (get_c_pd s m pd) = 0"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "suspend' m pd \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and>
        s' = dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (suspensions_C_update (\<lambda>_. 1)))
               (s\<lparr>phantom_machine_state_'' := plat_do_suspend pd (phantom_machine_state_'' s)\<rparr>) \<rbrace>"
  unfolding suspend'_def
  supply agentic_plat_suspend'_ok[OF pok, runs_to_vcg]
  apply runs_to_vcg
  by (rule pd mon_validD(1)[OF mv] mon_validD(2)[OF mv pd] |
      rule suspensions_upd_const, simp add: susp | insert susp fail, blast)+

lemma resume'_ok:
  assumes mv: "mon_valid s m" and pd: "pd < 16"
    and susp: "suspensions_C (get_c_pd s m pd) = 1"
    and fail: "failed_C (get_c_pd s m pd) = 0"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "resume' m pd 1 \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and>
        s' = dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (suspensions_C_update (\<lambda>_. 0)))
               (s\<lparr>phantom_machine_state_'' := plat_do_resume pd (phantom_machine_state_'' s)\<rparr>) \<rbrace>"
  unfolding resume'_def
  supply agentic_plat_resume'_gen[runs_to_vcg]
  apply runs_to_vcg
  by (rule pd mon_validD(1)[OF mv] mon_validD(2)[OF mv pd] |
      simp only: phantom_dedicated_pd_commute, rule suspensions_upd_const, simp add: susp |
      insert susp fail pok, blast)+

lemma resume'_fail_closed:
  assumes mv: "mon_valid s m" and pd: "pd < 16"
    and susp: "suspensions_C (get_c_pd s m pd) = 1"
  shows "resume' m pd 0 \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 0 \<and>
        failed_C (get_c_pd s' m pd) = 1 \<and>
        suspensions_C (get_c_pd s' m pd) = 0 \<and>
        plat_running (phantom_machine_state_'' s') pd = plat_running (phantom_machine_state_'' s) pd \<rbrace>"
  unfolding resume'_def
  supply agentic_plat_resume'_gen[runs_to_vcg]
  apply runs_to_vcg
  using pd mon_validD(1)[OF mv] mon_validD(2)[OF mv pd] susp
  by (auto simp: pd_scalars_upd pd_scalars_dedicated)

lemma begin'_ok:
  assumes mv: "mon_valid s m" and pd: "pd < 16"
    and susp: "suspensions_C (get_c_pd s m pd) = 0"
    and fail: "failed_C (get_c_pd s m pd) = 0"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "begin' m pd wait \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and>
        (if wait = 0 then s' = s
         else s' = dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (suspensions_C_update (\<lambda>_. 1)))
                     (s\<lparr>phantom_machine_state_'' := plat_do_suspend pd (phantom_machine_state_'' s)\<rparr>)) \<rbrace>"
  unfolding begin'_def
  supply suspend'_ok[OF mv pd susp fail pok, runs_to_vcg]
  by runs_to_vcg auto

lemma end'_ok:
  assumes mv: "mon_valid s m" and pd: "pd < 16"
    and susp: "suspensions_C (get_c_pd s m pd) = (if wait = 0 then 0 else 1)"
    and fail: "failed_C (get_c_pd s m pd) = 0"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "end' m pd wait 1 \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and>
        (if wait = 0 then s' = s
         else s' = dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (suspensions_C_update (\<lambda>_. 0)))
                     (s\<lparr>phantom_machine_state_'' := plat_do_resume pd (phantom_machine_state_'' s)\<rparr>)) \<rbrace>"
proof (cases "wait = 0")
  case True
  show ?thesis
    unfolding end'_def
    apply runs_to_vcg
    using True pd mon_validD(1)[OF mv] mon_validD(2)[OF mv pd] fail
    by auto
next
  case False
  have s1: "suspensions_C (get_c_pd s m pd) = 1" using False susp by simp
  show ?thesis
    unfolding end'_def
    supply resume'_ok[OF mv pd s1 fail pok, runs_to_vcg]
    apply runs_to_vcg
    using False by auto
qed

lemma end'_fail_closed:
  assumes mv: "mon_valid s m" and pd: "pd < 16"
    and susp: "suspensions_C (get_c_pd s m pd) = (if wait = 0 then 0 else 1)"
    and run_b: "wait \<noteq> 0 \<or> failed_C (get_c_pd s m pd) \<noteq> 0 \<longrightarrow>
                 \<not> plat_running (phantom_machine_state_'' s) pd"
  shows "end' m pd wait 0 \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 0 \<and>
        failed_C (get_c_pd s' m pd) = 1 \<and>
        suspensions_C (get_c_pd s' m pd) = 0 \<and>
        ((wait \<noteq> 0 \<or> plat_ok (phantom_machine_state_'' s)) \<longrightarrow>
          \<not> plat_running (phantom_machine_state_'' s') pd) \<rbrace>"
proof (cases "wait = 0")
  case True
  have s0: "suspensions_C (get_c_pd s m pd) = 0" using True susp by simp
  show ?thesis
    unfolding end'_def suspend'_def resume'_def
    apply (simp add: True)
    supply agentic_plat_suspend'_gen[runs_to_vcg] agentic_plat_resume'_gen[runs_to_vcg]
    apply runs_to_vcg
    using pd mon_validD(1)[OF mv] mon_validD(2)[OF mv pd] s0 run_b
    by (auto simp: plat_do_suspend_def pd_scalars_upd pd_scalars_dedicated)
next
  case False
  have s1: "suspensions_C (get_c_pd s m pd) = 1" using False susp by simp
  show ?thesis
    unfolding end'_def
    apply (simp add: False)
    supply resume'_fail_closed[OF mv pd s1, runs_to_vcg]
    using False run_b
    by runs_to_vcg auto
qed

text \<open>Badge reservation and capability slot allocation helpers: @{const use_badge'} and @{const issue'}.\<close>

lemma use_badge'_spec:
  assumes mv: "mon_valid s m" and ob: "ob < 32"
  shows "use_badge' (obj_ptr m ob) badge \<bullet> s
    \<lbrace> \<lambda>Res r s'.
        if badge = 0 \<or> 255 < badge then r = sint AGENTIC_DENIED \<and> s' = s
        else if badge_used_C (get_c_obj s m ob).[unat badge] \<noteq> 0 then
          r = sint AGENTIC_BADGE_IN_USE \<and> s' = s
        else r = sint AGENTIC_OK \<and>
          s' = heap_agentic_object_C_update
                 (\<lambda>h. h(obj_ptr m ob := badge_used_C_update
                          (\<lambda>a. Arrays.update a (unat badge) 1) (h (obj_ptr m ob)))) s \<rbrace>"
proof -
  have b256: "\<not> 255 < badge \<Longrightarrow> badge < 256" by unat_arith
  show ?thesis
    unfolding use_badge'_def
    apply runs_to_vcg
    by (insert mon_validD(4)[OF mv ob] b256, blast)+
qed

lemma issue'_no_space:
  assumes mv: "mon_valid s m" and holder: "holder < 16"
    and full: "64 \<le> slots_C (get_c_pd s m holder)"
  shows "issue' m holder ob rs badge \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> status_C r = AGENTIC_NO_SPACE \<and> value_C r = 0 \<rbrace>"
  unfolding issue'_def
  supply reply'_spec[runs_to_vcg]
  apply runs_to_vcg
  using holder mon_validD(1)[OF mv] mon_validD(2)[OF mv holder] full
  by auto

lemma issue'_ok:
  assumes mv: "mon_valid s m" and holder: "holder < 16"
    and room: "slots_C (get_c_pd s m holder) < 64"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "issue' m holder ob rs badge \<bullet> s
    \<lbrace> \<lambda>Res r s'.
        let sl = slots_C (get_c_pd s m holder) + 1;
            cc = live_C_update (\<lambda>_. 1) (object_C_update (\<lambda>_. ob) (rights_C_update (\<lambda>_. rs)
                   (issued_C_update (\<lambda>_. rs) (badge_C_update (\<lambda>_. badge) (get_c_cap s m holder sl)))))
        in status_C r = AGENTIC_OK \<and> value_C r = UCAST(32 \<rightarrow> 64) sl \<and>
           s' = heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m holder sl := cc))
                  (dedicated_heap_agentic_pd_C_update
                     (upd_fun (pd_ptr m holder) (slots_C_update (\<lambda>_. sl)))
                     (s\<lparr>phantom_machine_state_'' :=
                        plat_do_install holder sl ob rs badge (phantom_machine_state_'' s)\<rparr>)) \<rbrace>"
proof -
  let ?sl = "slots_C (get_c_pd s m holder) + 1"
  have sl_b: "?sl < 65" using room by unat_arith
  show ?thesis
    unfolding issue'_def
    supply agentic_plat_install'_ok[OF pok, runs_to_vcg] reply'_spec[runs_to_vcg]
    apply runs_to_vcg
    by (rule holder mon_validD(1)[OF mv] mon_validD(2)[OF mv holder] sl_b |
        drule leD, insert room, blast |
        simp only: field_lvalue_caps_nest[OF holder sl_b], rule mon_validD(3)[OF mv holder sl_b] |
        simp only: Let_def field_lvalue_caps_nest[OF holder sl_b] cap_fields_upd simp_thms)+
qed

lemma issue'_fail_closed:
  assumes mv: "mon_valid s m" and holder: "holder < 16"
    and room: "slots_C (get_c_pd s m holder) < 64"
  shows "issue' m holder ob rs badge \<bullet> s
    \<lbrace> \<lambda>Res r s'.
        (status_C r = AGENTIC_KERNEL_ERROR \<and> value_C r = 0 \<and> s' = s) \<or>
        (let sl = slots_C (get_c_pd s m holder) + 1;
             cc = live_C_update (\<lambda>_. 1) (object_C_update (\<lambda>_. ob) (rights_C_update (\<lambda>_. rs)
                    (issued_C_update (\<lambda>_. rs) (badge_C_update (\<lambda>_. badge) (get_c_cap s m holder sl)))))
         in status_C r = AGENTIC_OK \<and> value_C r = UCAST(32 \<rightarrow> 64) sl \<and>
            s' = heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m holder sl := cc))
                   (dedicated_heap_agentic_pd_C_update
                      (upd_fun (pd_ptr m holder) (slots_C_update (\<lambda>_. sl)))
                      (s\<lparr>phantom_machine_state_'' :=
                         plat_do_install holder sl ob rs badge (phantom_machine_state_'' s)\<rparr>))) \<rbrace>"
proof -
  let ?sl = "slots_C (get_c_pd s m holder) + 1"
  have sl_b: "?sl < 65" using room by unat_arith
  show ?thesis
    unfolding issue'_def
    supply agentic_plat_install'_gen[runs_to_vcg] reply'_spec[runs_to_vcg]
    apply runs_to_vcg
    by (rule holder mon_validD(1)[OF mv] mon_validD(2)[OF mv holder] sl_b |
        drule leD, insert room, blast |
        simp only: field_lvalue_caps_nest[OF holder sl_b], rule mon_validD(3)[OF mv holder sl_b] |
        simp only: Let_def field_lvalue_caps_nest[OF holder sl_b] cap_fields_upd simp_thms)+
qed

end
