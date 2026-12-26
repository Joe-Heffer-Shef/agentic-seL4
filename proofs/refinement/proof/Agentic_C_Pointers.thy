(*
 * Addresses of the domains, objects and capabilities inside the monitor's C state,
 * and when they are distinct and valid.
 *)

theory Agentic_C_Pointers
  imports Agentic_seL4_C_Base.Agentic_C_Base
begin

section \<open>Pointer abbreviations and split-heap frame lemmas\<close>

abbreviation pd_ptr :: "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> agentic_pd_C ptr" where
  "pd_ptr m pd \<equiv> PTR(agentic_pd_C) &(m\<rightarrow>[''pds_C'', replicate (unat pd) CHR ''1''])"

abbreviation obj_ptr :: "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> agentic_object_C ptr" where
  "obj_ptr m ob \<equiv> PTR(agentic_object_C) &(m\<rightarrow>[''objects_C'', replicate (unat ob) CHR ''1''])"

abbreviation cap_ptr ::
  "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> agentic_cap_C ptr" where
  "cap_ptr m pd sl \<equiv>
    PTR(agentic_cap_C) &(m\<rightarrow>[''pds_C'', replicate (unat pd) CHR ''1'',
                             ''caps_C'', replicate (unat sl) CHR ''1''])"

lemma struct_sizes [simp]:
  "size_of TYPE(agentic_monitor_C) = 30856"
  "size_of TYPE(agentic_pd_C) = 1320"
  "size_of TYPE(agentic_object_C) = 304"
  "size_of TYPE(agentic_cap_C) = 20"
  by (simp_all add: size_of_def agentic_monitor_C_size_of agentic_pd_C_size_of
      agentic_object_C_size_of agentic_cap_C_size_of)

lemma fl_pds_at:
  assumes "p < 16"
  shows "field_lookup (typ_info_t TYPE(agentic_monitor_C)) [''pds_C'', replicate p CHR ''1''] 0 =
         Some (adjust_ti (adjust_ti (typ_info_t TYPE(agentic_pd_C)) (\<lambda>x. x.[p])
                           (\<lambda>v a. Arrays.update a p v))
                 pds_C (pds_C_update \<circ> (\<lambda>x _. x)), 8 + p * 1320)"
proof -
  have "field_lookup (typ_info_t TYPE(agentic_monitor_C)) ([''pds_C''] @ [replicate p CHR ''1'']) 0 =
        field_lookup (adjust_ti (typ_info_t TYPE(agentic_pd_C[16])) pds_C (pds_C_update \<circ> (\<lambda>x _. x)))
          [replicate p CHR ''1''] 8"
    by (rule field_lookup_prefix_Some''(1)[rule_format]) (simp_all add: fl_Some_simps(5))
  also have "... = Some (adjust_ti (adjust_ti (typ_info_t TYPE(agentic_pd_C)) (\<lambda>x. x.[p])
                           (\<lambda>v a. Arrays.update a p v))
                 pds_C (pds_C_update \<circ> (\<lambda>x _. x)), 8 + p * 1320)"
    by (simp add: fl_update) (subst field_lookup_array, simp_all add: assms)
  finally show ?thesis by simp
qed

lemma fl_objs_at:
  assumes "ob < 32"
  shows "field_lookup (typ_info_t TYPE(agentic_monitor_C)) [''objects_C'', replicate ob CHR ''1''] 0 =
         Some (adjust_ti (adjust_ti (typ_info_t TYPE(agentic_object_C)) (\<lambda>x. x.[ob])
                           (\<lambda>v a. Arrays.update a ob v))
                 objects_C (objects_C_update \<circ> (\<lambda>x _. x)), 21128 + ob * 304)"
proof -
  have "field_lookup (typ_info_t TYPE(agentic_monitor_C)) ([''objects_C''] @ [replicate ob CHR ''1'']) 0 =
        field_lookup (adjust_ti (typ_info_t TYPE(agentic_object_C[32])) objects_C (objects_C_update \<circ> (\<lambda>x _. x)))
          [replicate ob CHR ''1''] 21128"
    by (rule field_lookup_prefix_Some''(1)[rule_format]) (simp_all add: fl_Some_simps(6))
  also have "... = Some (adjust_ti (adjust_ti (typ_info_t TYPE(agentic_object_C)) (\<lambda>x. x.[ob])
                           (\<lambda>v a. Arrays.update a ob v))
                 objects_C (objects_C_update \<circ> (\<lambda>x _. x)), 21128 + ob * 304)"
    by (simp add: fl_update) (subst field_lookup_array, simp_all add: assms)
  finally show ?thesis by simp
qed

lemma fl_caps_at:
  assumes "s < 65"
  shows "field_lookup (typ_info_t TYPE(agentic_pd_C)) [''caps_C'', replicate s CHR ''1''] 0 =
         Some (adjust_ti (adjust_ti (typ_info_t TYPE(agentic_cap_C)) (\<lambda>x. x.[s])
                           (\<lambda>v a. Arrays.update a s v))
                 caps_C (caps_C_update \<circ> (\<lambda>x _. x)), 20 + s * 20)"
proof -
  have "field_lookup (typ_info_t TYPE(agentic_pd_C)) ([''caps_C''] @ [replicate s CHR ''1'']) 0 =
        field_lookup (adjust_ti (typ_info_t TYPE(agentic_cap_C[65])) caps_C (caps_C_update \<circ> (\<lambda>x _. x)))
          [replicate s CHR ''1''] 20"
    by (rule field_lookup_prefix_Some''(1)[rule_format]) (simp_all add: fl_Some_simps(11))
  also have "... = Some (adjust_ti (adjust_ti (typ_info_t TYPE(agentic_cap_C)) (\<lambda>x. x.[s])
                           (\<lambda>v a. Arrays.update a s v))
                 caps_C (caps_C_update \<circ> (\<lambda>x _. x)), 20 + s * 20)"
    by (simp add: fl_update) (subst field_lookup_array, simp_all add: assms)
  finally show ?thesis by simp
qed

lemma off_pds_C: "field_offset TYPE(agentic_monitor_C) [''pds_C''] = 8"
  by (simp add: field_offset_def field_offset_untyped_def fl_Some_simps(5))

lemma off_objs_C: "field_offset TYPE(agentic_monitor_C) [''objects_C''] = 21128"
  by (simp add: field_offset_def field_offset_untyped_def fl_Some_simps(6))

lemma off_caps_C: "field_offset TYPE(agentic_pd_C) [''caps_C''] = 20"
  by (simp add: field_offset_def field_offset_untyped_def fl_Some_simps(11))

lemma off_pds_at: "p < 16 \<Longrightarrow> field_offset TYPE(agentic_monitor_C) [''pds_C'', replicate p CHR ''1''] = 8 + p * 1320"
  by (simp add: field_offset_def field_offset_untyped_def fl_pds_at)

lemma off_objs_at: "ob < 32 \<Longrightarrow> field_offset TYPE(agentic_monitor_C) [''objects_C'', replicate ob CHR ''1''] = 21128 + ob * 304"
  by (simp add: field_offset_def field_offset_untyped_def fl_objs_at)

lemma off_caps_at: "s < 65 \<Longrightarrow> field_offset TYPE(agentic_pd_C) [''caps_C'', replicate s CHR ''1''] = 20 + s * 20"
  by (simp add: field_offset_def field_offset_untyped_def fl_caps_at)

lemma off_pds_caps_at:
  assumes p: "p < 16" and s: "s < 65"
  shows "field_offset TYPE(agentic_monitor_C)
           [''pds_C'', replicate p CHR ''1'', ''caps_C'', replicate s CHR ''1''] =
         28 + p * 1320 + s * 20"
proof -
  have fl1: "field_lookup (typ_info_t TYPE(agentic_monitor_C))
               ([''pds_C'', replicate p CHR ''1''] @ [''caps_C'', replicate s CHR ''1'']) 0 =
             field_lookup (adjust_ti (adjust_ti (typ_info_t TYPE(agentic_pd_C)) (\<lambda>x. x.[p])
                                       (\<lambda>v a. Arrays.update a p v))
                             pds_C (pds_C_update \<circ> (\<lambda>x _. x)))
               [''caps_C'', replicate s CHR ''1''] (8 + p * 1320)"
    by (rule field_lookup_prefix_Some''(1)[rule_format]) (simp_all add: fl_pds_at[OF p])
  have fl2: "field_lookup (typ_info_t TYPE(agentic_pd_C))
               [''caps_C'', replicate s CHR ''1''] (8 + p * 1320) =
             Some (adjust_ti (adjust_ti (typ_info_t TYPE(agentic_cap_C)) (\<lambda>x. x.[s])
                               (\<lambda>v a. Arrays.update a s v))
                     caps_C (caps_C_update \<circ> (\<lambda>x _. x)),
                   28 + p * 1320 + s * 20)"
    using field_lookup_offset_shift'[OF fl_caps_at[OF s], of "8 + p * 1320"]
    by simp
  have fl12: "field_lookup (typ_info_t TYPE(agentic_monitor_C))
                [''pds_C'', replicate p CHR ''1'', ''caps_C'', replicate s CHR ''1''] 0 =
              Some (adjust_ti (adjust_ti (adjust_ti (adjust_ti (typ_info_t TYPE(agentic_cap_C)) (\<lambda>x. x.[s])
                                (\<lambda>v a. Arrays.update a s v))
                              caps_C (caps_C_update \<circ> (\<lambda>x _. x)))
                        (\<lambda>x. x.[p]) (\<lambda>v a. Arrays.update a p v))
                      pds_C (pds_C_update \<circ> (\<lambda>x _. x)),
                    28 + p * 1320 + s * 20)"
    using fl1 fl2 by (simp add: fl_update)
  show ?thesis
    using field_lookup_export_uinfo_Some[OF fl12]
    by (simp add: field_offset_def field_offset_untyped_def typ_uinfo_t_def)
qed

lemma field_lvalue_caps_nest:
  fixes m :: "agentic_monitor_C ptr"
  assumes pd: "pd < 16" and sl: "sl < 65"
  shows "PTR(agentic_cap_C) &(pd_ptr m pd\<rightarrow>[''caps_C'', replicate (unat sl) CHR ''1'']) =
         cap_ptr m pd sl"
proof -
  have pd_nat: "unat pd < 16" using pd by unat_arith
  have sl_nat: "unat sl < 65" using sl by unat_arith
  show ?thesis
    by (simp add: field_lvalue_def off_pds_at[OF pd_nat] off_caps_at[OF sl_nat]
        off_pds_caps_at[OF pd_nat sl_nat] algebra_simps)
qed

lemma array_ptr_index_obj_ptr:
  fixes m :: "agentic_monitor_C ptr"
  assumes ob: "ob < 32"
  shows "array_ptr_index (PTR(agentic_object_C[32]) &(m\<rightarrow>[''objects_C''])) False (unat ob) =
         obj_ptr m ob"
proof -
  have ob_nat: "unat ob < 32" using ob by unat_arith
  have fl_arr: "field_lookup (typ_info_t TYPE(agentic_object_C[32])) [replicate (unat ob) CHR ''1''] 0 =
                Some (adjust_ti (typ_info_t TYPE(agentic_object_C)) (\<lambda>x. x.[unat ob])
                        (\<lambda>v a. Arrays.update a (unat ob) v), unat ob * 304)"
    by (subst field_lookup_array) (simp_all add: ob_nat)
  have off_arr: "field_offset TYPE(agentic_object_C[32]) [replicate (unat ob) CHR ''1''] = unat ob * 304"
    using field_lookup_export_uinfo_Some[OF fl_arr]
    by (simp add: field_offset_def field_offset_untyped_def typ_uinfo_t_def)
  have "array_ptr_index (PTR(agentic_object_C[32]) &(m\<rightarrow>[''objects_C''])) False (unat ob) =
        PTR(agentic_object_C) &((PTR(agentic_object_C[32]) &(m\<rightarrow>[''objects_C'']))\<rightarrow>[replicate (unat ob) CHR ''1''])"
    by (rule array_ptr_index_field_lvalue_conv) (simp add: ob_nat)
  also have "... = obj_ptr m ob"
    by (simp add: field_lvalue_def off_objs_C off_objs_at[OF ob_nat] off_arr algebra_simps)
  finally show ?thesis .
qed

lemma array_ptr_index_pd_ptr:
  fixes m :: "agentic_monitor_C ptr"
  assumes pd: "pd < 16"
  shows "array_ptr_index (PTR(agentic_pd_C[16]) &(m\<rightarrow>[''pds_C''])) False (unat pd) =
         pd_ptr m pd"
proof -
  have pd_nat: "unat pd < 16" using pd by unat_arith
  have fl_arr: "field_lookup (typ_info_t TYPE(agentic_pd_C[16])) [replicate (unat pd) CHR ''1''] 0 =
                Some (adjust_ti (typ_info_t TYPE(agentic_pd_C)) (\<lambda>x. x.[unat pd])
                        (\<lambda>v a. Arrays.update a (unat pd) v), unat pd * 1320)"
    by (subst field_lookup_array) (simp_all add: pd_nat)
  have off_arr: "field_offset TYPE(agentic_pd_C[16]) [replicate (unat pd) CHR ''1''] = unat pd * 1320"
    using field_lookup_export_uinfo_Some[OF fl_arr]
    by (simp add: field_offset_def field_offset_untyped_def typ_uinfo_t_def)
  have "array_ptr_index (PTR(agentic_pd_C[16]) &(m\<rightarrow>[''pds_C''])) False (unat pd) =
        PTR(agentic_pd_C) &((PTR(agentic_pd_C[16]) &(m\<rightarrow>[''pds_C'']))\<rightarrow>[replicate (unat pd) CHR ''1''])"
    by (rule array_ptr_index_field_lvalue_conv) (simp add: pd_nat)
  also have "... = pd_ptr m pd"
    by (simp add: field_lvalue_def off_pds_C off_pds_at[OF pd_nat] off_arr algebra_simps)
  finally show ?thesis .
qed

lemma array_ptr_index_cap_ptr:
  fixes m :: "agentic_monitor_C ptr"
  assumes pd: "pd < 16" and sl: "sl < 65"
  shows "array_ptr_index (PTR(agentic_cap_C[65]) &(pd_ptr m pd\<rightarrow>[''caps_C''])) False (unat sl) =
         cap_ptr m pd sl"
proof -
  have pd_nat: "unat pd < 16" using pd by unat_arith
  have sl_nat: "unat sl < 65" using sl by unat_arith
  have fl_arr: "field_lookup (typ_info_t TYPE(agentic_cap_C[65])) [replicate (unat sl) CHR ''1''] 0 =
                Some (adjust_ti (typ_info_t TYPE(agentic_cap_C)) (\<lambda>x. x.[unat sl])
                        (\<lambda>v a. Arrays.update a (unat sl) v), unat sl * 20)"
    by (subst field_lookup_array) (simp_all add: sl_nat)
  have off_arr: "field_offset TYPE(agentic_cap_C[65]) [replicate (unat sl) CHR ''1''] = unat sl * 20"
    using field_lookup_export_uinfo_Some[OF fl_arr]
    by (simp add: field_offset_def field_offset_untyped_def typ_uinfo_t_def)
  have "array_ptr_index (PTR(agentic_cap_C[65]) &(pd_ptr m pd\<rightarrow>[''caps_C''])) False (unat sl) =
        PTR(agentic_cap_C) &((PTR(agentic_cap_C[65]) &(pd_ptr m pd\<rightarrow>[''caps_C'']))\<rightarrow>[replicate (unat sl) CHR ''1''])"
    by (rule array_ptr_index_field_lvalue_conv) (simp add: sl_nat)
  also have "... = cap_ptr m pd sl"
    by (simp add: field_lvalue_def off_pds_at[OF pd_nat] off_caps_C
        off_pds_caps_at[OF pd_nat sl_nat] off_arr algebra_simps)
  finally show ?thesis .
qed

lemma ptr_val_eq_nat_inj:
  fixes a b :: nat and p :: addr
  assumes "a < 2 ^ LENGTH(addr_bitsize)" "b < 2 ^ LENGTH(addr_bitsize)"
    and "p + of_nat a = p + of_nat b"
  shows "a = b"
proof -
  have "of_nat a = (of_nat b :: addr)"
    using assms(3) by simp
  then have "unat (of_nat a :: addr) = unat (of_nat b :: addr)"
    by simp
  then show ?thesis
    using assms(1,2) by (simp add: unat_of_nat)
qed

lemma pd_ptr_eq_iff [simp]:
  fixes m :: "agentic_monitor_C ptr"
  assumes pd: "pd < 16" and pd': "pd' < 16"
  shows "pd_ptr m pd = pd_ptr m pd' \<longleftrightarrow> pd = pd'"
proof
  assume "pd_ptr m pd = pd_ptr m pd'"
  then have eq: "ptr_val (pd_ptr m pd) = ptr_val (pd_ptr m pd')" by simp
  have b1: "unat pd < 16" and b2: "unat pd' < 16" using assms by unat_arith+
  have "8 + unat pd * 1320 = 8 + unat pd' * 1320"
    by (rule ptr_val_eq_nat_inj[where p="ptr_val m"])
       (use b1 b2 eq in \<open>simp_all add: field_lvalue_def off_pds_at\<close>)
  then have "unat pd = unat pd'" by simp
  then show "pd = pd'" by (rule word_unat_eq_iff[THEN iffD2])
qed simp

lemma obj_ptr_eq_iff [simp]:
  fixes m :: "agentic_monitor_C ptr"
  assumes ob: "ob < 32" and ob': "ob' < 32"
  shows "obj_ptr m ob = obj_ptr m ob' \<longleftrightarrow> ob = ob'"
proof
  assume "obj_ptr m ob = obj_ptr m ob'"
  then have eq: "ptr_val (obj_ptr m ob) = ptr_val (obj_ptr m ob')" by simp
  have b1: "unat ob < 32" and b2: "unat ob' < 32" using assms by unat_arith+
  have "21128 + unat ob * 304 = 21128 + unat ob' * 304"
    by (rule ptr_val_eq_nat_inj[where p="ptr_val m"])
       (use b1 b2 eq in \<open>simp_all add: field_lvalue_def off_objs_at\<close>)
  then have "unat ob = unat ob'" by simp
  then show "ob = ob'" by (rule word_unat_eq_iff[THEN iffD2])
qed simp

lemma cap_ptr_eq_iff [simp]:
  fixes m :: "agentic_monitor_C ptr"
  assumes pd: "pd < 16" and pd': "pd' < 16" and sl: "sl < 65" and sl': "sl' < 65"
  shows "cap_ptr m pd sl = cap_ptr m pd' sl' \<longleftrightarrow> pd = pd' \<and> sl = sl'"
proof
  assume "cap_ptr m pd sl = cap_ptr m pd' sl'"
  then have eq: "ptr_val (cap_ptr m pd sl) = ptr_val (cap_ptr m pd' sl')" by simp
  have b1: "unat pd < 16" "unat pd' < 16" "unat sl < 65" "unat sl' < 65"
    using assms by unat_arith+
  have eq_nat: "28 + unat pd * 1320 + unat sl * 20 = 28 + unat pd' * 1320 + unat sl' * 20"
    by (rule ptr_val_eq_nat_inj[where p="ptr_val m"])
       (use b1 eq in \<open>simp_all add: field_lvalue_def off_pds_caps_at\<close>)
  then have lin: "unat pd * 66 + unat sl = unat pd' * 66 + unat sl'" by simp
  have "unat pd = (unat pd * 66 + unat sl) div 66"
    and "unat pd' = (unat pd' * 66 + unat sl') div 66"
    and "unat sl = (unat pd * 66 + unat sl) mod 66"
    and "unat sl' = (unat pd' * 66 + unat sl') mod 66"
    using b1 by simp_all
  then have "unat pd = unat pd' \<and> unat sl = unat sl'"
    using lin by simp
  then show "pd = pd' \<and> sl = sl'"
    by (blast intro: word_unat_eq_iff[THEN iffD2])
qed simp

definition mon_valid :: "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> bool" where
  "mon_valid s m \<equiv>
    IS_VALID(agentic_monitor_C) s m \<and>
    (\<forall>pd < (16 :: 32 word). IS_VALID(agentic_pd_C) s (pd_ptr m pd)) \<and>
    (\<forall>pd < (16 :: 32 word). \<forall>sl < (65 :: 32 word). IS_VALID(agentic_cap_C) s (cap_ptr m pd sl)) \<and>
    (\<forall>ob < (32 :: 32 word). IS_VALID(agentic_object_C) s (obj_ptr m ob))"

lemma mon_validD:
  assumes "mon_valid s m"
  shows "IS_VALID(agentic_monitor_C) s m"
    and "pd < 16 \<Longrightarrow> IS_VALID(agentic_pd_C) s (pd_ptr m pd)"
    and "pd < 16 \<Longrightarrow> sl < 65 \<Longrightarrow> IS_VALID(agentic_cap_C) s (cap_ptr m pd sl)"
    and "ob < 32 \<Longrightarrow> IS_VALID(agentic_object_C) s (obj_ptr m ob)"
  using assms unfolding mon_valid_def by simp_all

lemma heap_array_map_typing [simp]:
  "heap_typing (agentic_object_C.heap_array_map p f s) = heap_typing s"
  "heap_typing (agentic_pd_C.heap_array_map q g s) = heap_typing s"
  "heap_typing (agentic_cap_C.heap_array_map r h s) = heap_typing s"
  by (auto intro: agentic_object_C.heap_array_map_independent_field
      agentic_pd_C.heap_array_map_independent_field
      agentic_cap_C.heap_array_map_independent_field)

lemma mon_valid_heap_updates [simp]:
  "mon_valid (phantom_machine_state_''_update f s) m = mon_valid s m"
  "mon_valid (heap_agentic_object_C_update g s) m = mon_valid s m"
  "mon_valid (heap_agentic_cap_C_update h s) m = mon_valid s m"
  "mon_valid (dedicated_heap_agentic_pd_C_update k s) m = mon_valid s m"
  "mon_valid (dedicated_heap_agentic_monitor_C_update l s) m = mon_valid s m"
  "mon_valid (heap_agentic_pd_C_map p pf s) m = mon_valid s m"
  "mon_valid (heap_agentic_monitor_C_map m' mf s) m = mon_valid s m"
  by (simp_all add: mon_valid_def heap_agentic_pd_C_map_def heap_agentic_monitor_C_map_def)

text \<open>Frame lemmas for split-heap updates that leave addressable array fields unchanged.\<close>

lemma heap_agentic_pd_C_map_scalar:
  assumes "caps_C (f (heap_agentic_pd_C s p)) = caps_C (heap_agentic_pd_C s p)"
  shows "heap_agentic_pd_C_map p f s =
         dedicated_heap_agentic_pd_C_update
           (upd_fun p (\<lambda>old. merge_addressable_fields old (f (heap_agentic_pd_C s p)))) s"
  unfolding heap_agentic_pd_C_map_def
  by (rule agentic_cap_C.array_write_same)
     (use assms in \<open>simp add: heap_agentic_pd_C_def agentic_cap_C.heap_array_def\<close>)

lemma heap_agentic_monitor_C_map_scalar:
  assumes "pds_C (f (heap_agentic_monitor_C s m)) = pds_C (heap_agentic_monitor_C s m)"
    and "objects_C (f (heap_agentic_monitor_C s m)) = objects_C (heap_agentic_monitor_C s m)"
  shows "heap_agentic_monitor_C_map m f s =
         dedicated_heap_agentic_monitor_C_update
           (upd_fun m (\<lambda>old. merge_addressable_fields old (f (heap_agentic_monitor_C s m)))) s"
  unfolding heap_agentic_monitor_C_map_def
  apply (subst agentic_object_C.array_write_same)
  subgoal using assms(2) by (simp add: heap_agentic_monitor_C_def agentic_object_C.heap_array_def)
  apply (subst agentic_pd_C.array_write_same)
  subgoal using assms(1) by (simp add: heap_agentic_monitor_C_def agentic_pd_C.heap_array_def heap_agentic_pd_C_def agentic_cap_C.heap_array_def)
  by (simp add: heap_agentic_pd_C_def)

text \<open>Coherence between compound struct reads and split-heap element reads.\<close>

lemma pds_C_heap_monitor_eq [simp]:
  assumes pd: "pd < 16"
  shows "pds_C (heap_agentic_monitor_C s m).[unat pd] = heap_agentic_pd_C s (pd_ptr m pd)"
  using pd by (simp add: heap_agentic_monitor_C_def agentic_pd_C.heap_array_index array_ptr_index_pd_ptr unat_arith_simps)

lemma objects_C_heap_monitor_eq [simp]:
  assumes ob: "ob < 32"
  shows "objects_C (heap_agentic_monitor_C s m).[unat ob] = heap_agentic_object_C s (obj_ptr m ob)"
  using ob by (simp add: heap_agentic_monitor_C_def agentic_object_C.heap_array_index array_ptr_index_obj_ptr unat_arith_simps)

lemma caps_C_heap_pd_eq [simp]:
  assumes pd: "pd < 16" and sl: "sl < 65"
  shows "caps_C (heap_agentic_pd_C s (pd_ptr m pd)).[unat sl] = heap_agentic_cap_C s (cap_ptr m pd sl)"
  using pd sl by (simp del: field_lvalue_append add: heap_agentic_pd_C_def agentic_cap_C.heap_array_index array_ptr_index_cap_ptr unat_arith_simps)

end
