(*
 * The relation between the monitor's C state and the abstract state.
 *)

theory Agentic_C_Relation
  imports Agentic_C_Pointers Agentic_C_Encoding
begin

section \<open>Configuration mapping and state abstraction relation\<close>

record c_cfg =
  c_pd_name  :: "32 word \<Rightarrow> pd_id"
  c_obj_name :: "32 word \<Rightarrow> obj_id"
  c_lbl_name :: "nat \<Rightarrow> string"

definition c_cfg_ok :: "c_cfg \<Rightarrow> bool" where
  "c_cfg_ok cfg \<equiv>
    inj_on (c_pd_name cfg) {pd. pd < 16} \<and>
    (\<forall>pd < (16 :: 32 word). c_pd_name cfg pd \<noteq> monitor_pd) \<and>
    inj_on (c_obj_name cfg) {ob. ob < 32} \<and>
    inj_on (c_lbl_name cfg) {..<64}"

abbreviation pd_cnt :: "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word" where
  "pd_cnt s m \<equiv> pd_count_C (heap_agentic_monitor_C s m)"

abbreviation obj_cnt :: "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word" where
  "obj_cnt s m \<equiv> object_count_C (heap_agentic_monitor_C s m)"

abbreviation get_c_pd :: "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> agentic_pd_C" where
  "get_c_pd s m pd \<equiv> heap_agentic_pd_C s (pd_ptr m pd)"

abbreviation get_c_obj :: "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> agentic_object_C" where
  "get_c_obj s m ob \<equiv> heap_agentic_object_C s (obj_ptr m ob)"

abbreviation get_c_cap ::
  "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> agentic_cap_C" where
  "get_c_cap s m pd sl \<equiv> heap_agentic_cap_C s (cap_ptr m pd sl)"

text \<open>
  The access that a domain's live grants to a buffer give it together, from its first \<open>n\<close> slots.
\<close>

primrec c_memory_rights_upto ::
  "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> nat \<Rightarrow> 32 word" where
  "c_memory_rights_upto s m pd ob 0 = 0"
| "c_memory_rights_upto s m pd ob (Suc n) =
    (let cc = get_c_cap s m pd (of_nat (Suc n)); acc = c_memory_rights_upto s m pd ob n in
     if live_C cc \<noteq> 0 \<and> object_C cc = ob then acc OR (rights_C cc AND MASK_RW) else acc)"

definition c_memory_rights ::
  "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word" where
  "c_memory_rights s m pd ob = c_memory_rights_upto s m pd ob (unat (slots_C (get_c_pd s m pd)))"

text \<open>
  What the kernel holds agrees with the monitor's own tables. A server's access to its buffer is
  set up at boot and not through \<open>map\<close>, so it is left out.
\<close>

definition kernel_rel :: "agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "kernel_rel m s \<equiv> let ps = phantom_machine_state_'' s in
    (\<forall>pd < pd_cnt s m. \<forall>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<longrightarrow>
      (let cc = get_c_cap s m pd sl in
       plat_caps ps pd sl =
         (if live_C cc \<noteq> 0 then Some (object_C cc, rights_C cc, badge_C cc) else None))) \<and>
    (\<forall>ob < obj_cnt s m. \<forall>pd < pd_cnt s m.
      to_kind (kind_C (get_c_obj s m ob)) = Buffer \<and> pd \<noteq> server_C (get_c_obj s m ob) \<longrightarrow>
        plat_access ps ob pd = c_memory_rights s m pd ob)"

definition cap_matches ::
  "c_cfg \<Rightarrow> monitor_state \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> agentic_cap_C \<Rightarrow> cap \<Rightarrow> bool" where
  "cap_matches cfg st pd sl cc ac \<equiv>
    c_holder ac = c_pd_name cfg pd \<and>
    c_slot ac = unat sl \<and>
    c_obj ac = c_obj_name cfg (object_C cc) \<and>
    c_rights ac = bits_to_rights (rights_C cc) \<and>
    c_issued ac = bits_to_rights (issued_C cc) \<and>
    c_badge ac = (if badge_C cc = 0 then None else Some (unat (badge_C cc))) \<and>
    c_parent ac = m_originals st (c_obj ac)"

definition queue_has_write :: "monitor_state \<Rightarrow> bool" where
  "queue_has_write st \<equiv>
    \<forall>oid ob b sender dat.
      m_objects st oid = Some ob \<and> (b, sender, dat) \<in> set (o_queue ob) \<longrightarrow>
        has_badge_right st oid b Write"

definition slot_order :: "monitor_state \<Rightarrow> bool" where
  "slot_order st \<equiv>
    \<forall>cid1 c1 cid2 c2.
      m_caps st cid1 = Some c1 \<and> m_caps st cid2 = Some c2 \<and>
      c_holder c1 = c_holder c2 \<and> c_holder c1 \<noteq> monitor_pd \<longrightarrow>
      (cid1 < cid2 \<longleftrightarrow> c_slot c1 < c_slot c2)"

definition base_state_rel :: "c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "base_state_rel cfg m s st \<equiv>
    mon_valid s m \<and>
    kernel_rel m s \<and>
    c_cfg_ok cfg \<and>
    base_inv st \<and>
    queue_has_write st \<and>
    slot_order st \<and>
    pd_cnt s m \<le> 16 \<and>
    obj_cnt s m \<le> 32 \<and>
    dom (m_pds st) = insert monitor_pd (c_pd_name cfg ` {pd. pd < pd_cnt s m}) \<and>
    dom (m_objects st) = c_obj_name cfg ` {ob. ob < obj_cnt s m} \<and>
    (\<forall>pd < pd_cnt s m.
      let p = get_c_pd s m pd; ps = phantom_machine_state_'' s in
      slots_C p \<le> 64 \<and>
      suspensions_C p = 0 \<and>
      failed_C p = 0 \<and>
      plat_running ps pd \<and>
      (\<exists>ap. m_pds st (c_pd_name cfg pd) = Some ap \<and>
        p_taint ap = bits_to_label (c_lbl_name cfg) (taint_C p) \<and>
        p_slots ap = unat (slots_C p) \<and>
        p_running ap)) \<and>
    (\<forall>ob < obj_cnt s m.
      let obc = get_c_obj s m ob; ps = phantom_machine_state_'' s in
      valid_kind_word (kind_C obc) \<and>
      (to_kind (kind_C obc) = Sanitiser \<longrightarrow> clearance_C obc = -1) \<and>
      (server_C obc = 0xFFFFFFFF \<or> server_C obc < pd_cnt s m) \<and>
      (\<forall>pd. pd_cnt s m \<le> pd \<and> pd < 16 \<longrightarrow> mapped_C obc.[unat pd] = 0) \<and>
      (\<exists>ao. m_objects st (c_obj_name cfg ob) = Some ao \<and>
        o_kind ao = to_kind (kind_C obc) \<and>
        o_label ao = bits_to_label (c_lbl_name cfg) (label_C obc) \<and>
        o_clearance ao = to_clearance (c_lbl_name cfg) (to_kind (kind_C obc)) (clearance_C obc) \<and>
        o_server ao = to_server (c_pd_name cfg) (server_C obc) \<and>
        o_contents ao = plat_contents ps ob \<and>
        o_queue ao = plat_queue ps ob \<and>
        o_inflight ao = plat_inflight ps ob \<and>
        (\<forall>pd < pd_cnt s m. c_pd_name cfg pd \<in> o_mapped ao \<longleftrightarrow> mapped_C obc.[unat pd] \<noteq> 0) \<and>
        (\<forall>b. 1 \<le> b \<and> b \<le> 255 \<longrightarrow> (b \<in> o_badges ao \<longleftrightarrow> badge_used_C obc.[b] \<noteq> 0)) \<and>
        o_badges ao \<subseteq> {1..255})) \<and>
    (\<forall>pd < pd_cnt s m. \<forall>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<longrightarrow>
      (let cc = get_c_cap s m pd sl in
       object_C cc < obj_cnt s m \<and>
       valid_rights_word (rights_C cc) \<and>
       valid_rights_word (issued_C cc) \<and>
       badge_C cc \<le> 255 \<and>
       (live_C cc \<noteq> 0 \<longrightarrow>
         ((badge_C cc = 0) \<longleftrightarrow>
           to_kind (kind_C (get_c_obj s m (object_C cc))) \<in> {Buffer, Store}) \<and>
         (\<exists>cid ac. m_caps st cid = Some ac \<and> cap_matches cfg st pd sl cc ac)))) \<and>
    (\<forall>cid ac. m_caps st cid = Some ac \<and> c_holder ac \<noteq> monitor_pd \<longrightarrow>
      (\<exists>pd < pd_cnt s m. \<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<and>
        live_C (get_c_cap s m pd sl) \<noteq> 0 \<and>
        cap_matches cfg st pd sl (get_c_cap s m pd sl) ac))"

definition state_rel :: "c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "state_rel cfg m s st \<equiv> base_state_rel cfg m s st \<and> inv_flow_admissible st"

lemma state_rel_base: "state_rel cfg m s st \<Longrightarrow> base_state_rel cfg m s st"
  and state_rel_flow: "state_rel cfg m s st \<Longrightarrow> inv_flow_admissible st"
  unfolding state_rel_def by simp_all

lemma state_rel_core_inv: "state_rel cfg m s st \<Longrightarrow> core_inv st"
  unfolding state_rel_def base_state_rel_def core_inv_def by simp

lemma base_state_rel_parts:
  assumes "base_state_rel cfg m s st"
  shows "mon_valid s m"
    and "c_cfg_ok cfg"
    and "base_inv st"
    and "queue_has_write st"
    and "slot_order st"
    and "pd_cnt s m \<le> 16"
    and "obj_cnt s m \<le> 32"
    and "dom (m_pds st) = insert monitor_pd (c_pd_name cfg ` {pd. pd < pd_cnt s m})"
    and "dom (m_objects st) = c_obj_name cfg ` {ob. ob < obj_cnt s m}"
  using assms unfolding base_state_rel_def by simp_all

lemma base_state_rel_kernel: "base_state_rel cfg m s st \<Longrightarrow> kernel_rel m s"
  unfolding base_state_rel_def by simp

lemma base_state_rel_pdD:
  assumes "base_state_rel cfg m s st" "pd < pd_cnt s m"
  shows "slots_C (get_c_pd s m pd) \<le> 64"
    and "suspensions_C (get_c_pd s m pd) = 0"
    and "failed_C (get_c_pd s m pd) = 0"
    and "plat_running (phantom_machine_state_'' s) pd"
    and "\<exists>ap. m_pds st (c_pd_name cfg pd) = Some ap \<and>
           p_taint ap = bits_to_label (c_lbl_name cfg) (taint_C (get_c_pd s m pd)) \<and>
           p_slots ap = unat (slots_C (get_c_pd s m pd)) \<and>
           p_running ap"
proof -
  have P: "\<forall>pd < pd_cnt s m.
    let p = get_c_pd s m pd; ps = phantom_machine_state_'' s in
    slots_C p \<le> 64 \<and> suspensions_C p = 0 \<and> failed_C p = 0 \<and> plat_running ps pd \<and>
    (\<exists>ap. m_pds st (c_pd_name cfg pd) = Some ap \<and>
      p_taint ap = bits_to_label (c_lbl_name cfg) (taint_C p) \<and>
      p_slots ap = unat (slots_C p) \<and> p_running ap)"
    using assms(1) unfolding base_state_rel_def by simp
  from P[rule_format, OF assms(2)] show
    "slots_C (get_c_pd s m pd) \<le> 64"
    "suspensions_C (get_c_pd s m pd) = 0"
    "failed_C (get_c_pd s m pd) = 0"
    "plat_running (phantom_machine_state_'' s) pd"
    "\<exists>ap. m_pds st (c_pd_name cfg pd) = Some ap \<and>
      p_taint ap = bits_to_label (c_lbl_name cfg) (taint_C (get_c_pd s m pd)) \<and>
      p_slots ap = unat (slots_C (get_c_pd s m pd)) \<and> p_running ap"
    by (simp_all add: Let_def)
qed

lemma base_state_rel_objD:
  assumes "base_state_rel cfg m s st" "ob < obj_cnt s m"
  shows "valid_kind_word (kind_C (get_c_obj s m ob))"
    and "to_kind (kind_C (get_c_obj s m ob)) = Sanitiser \<longrightarrow> clearance_C (get_c_obj s m ob) = -1"
    and "server_C (get_c_obj s m ob) = 0xFFFFFFFF \<or> server_C (get_c_obj s m ob) < pd_cnt s m"
    and "\<forall>pd. pd_cnt s m \<le> pd \<and> pd < 16 \<longrightarrow> mapped_C (get_c_obj s m ob).[unat pd] = 0"
    and "\<exists>ao. m_objects st (c_obj_name cfg ob) = Some ao \<and>
           o_kind ao = to_kind (kind_C (get_c_obj s m ob)) \<and>
           o_label ao = bits_to_label (c_lbl_name cfg) (label_C (get_c_obj s m ob)) \<and>
           o_clearance ao = to_clearance (c_lbl_name cfg) (to_kind (kind_C (get_c_obj s m ob))) (clearance_C (get_c_obj s m ob)) \<and>
           o_server ao = to_server (c_pd_name cfg) (server_C (get_c_obj s m ob)) \<and>
           o_contents ao = plat_contents (phantom_machine_state_'' s) ob \<and>
           o_queue ao = plat_queue (phantom_machine_state_'' s) ob \<and>
           o_inflight ao = plat_inflight (phantom_machine_state_'' s) ob \<and>
           (\<forall>pd < pd_cnt s m. c_pd_name cfg pd \<in> o_mapped ao \<longleftrightarrow> mapped_C (get_c_obj s m ob).[unat pd] \<noteq> 0) \<and>
           (\<forall>b. 1 \<le> b \<and> b \<le> 255 \<longrightarrow> (b \<in> o_badges ao \<longleftrightarrow> badge_used_C (get_c_obj s m ob).[b] \<noteq> 0)) \<and>
           o_badges ao \<subseteq> {1..255}"
proof -
  have P: "\<forall>ob < obj_cnt s m.
    let obc = get_c_obj s m ob; ps = phantom_machine_state_'' s in
    valid_kind_word (kind_C obc) \<and>
    (to_kind (kind_C obc) = Sanitiser \<longrightarrow> clearance_C obc = -1) \<and>
    (server_C obc = 0xFFFFFFFF \<or> server_C obc < pd_cnt s m) \<and>
    (\<forall>pd. pd_cnt s m \<le> pd \<and> pd < 16 \<longrightarrow> mapped_C obc.[unat pd] = 0) \<and>
    (\<exists>ao. m_objects st (c_obj_name cfg ob) = Some ao \<and>
      o_kind ao = to_kind (kind_C obc) \<and>
      o_label ao = bits_to_label (c_lbl_name cfg) (label_C obc) \<and>
      o_clearance ao = to_clearance (c_lbl_name cfg) (to_kind (kind_C obc)) (clearance_C obc) \<and>
      o_server ao = to_server (c_pd_name cfg) (server_C obc) \<and>
      o_contents ao = plat_contents ps ob \<and>
      o_queue ao = plat_queue ps ob \<and>
      o_inflight ao = plat_inflight ps ob \<and>
      (\<forall>pd < pd_cnt s m. c_pd_name cfg pd \<in> o_mapped ao \<longleftrightarrow> mapped_C obc.[unat pd] \<noteq> 0) \<and>
      (\<forall>b. 1 \<le> b \<and> b \<le> 255 \<longrightarrow> (b \<in> o_badges ao \<longleftrightarrow> badge_used_C obc.[b] \<noteq> 0)) \<and>
      o_badges ao \<subseteq> {1..255})"
    using assms(1) unfolding base_state_rel_def by simp
  from P[rule_format, OF assms(2)] show
    "valid_kind_word (kind_C (get_c_obj s m ob))"
    "to_kind (kind_C (get_c_obj s m ob)) = Sanitiser \<longrightarrow> clearance_C (get_c_obj s m ob) = -1"
    "server_C (get_c_obj s m ob) = 0xFFFFFFFF \<or> server_C (get_c_obj s m ob) < pd_cnt s m"
    "\<forall>pd. pd_cnt s m \<le> pd \<and> pd < 16 \<longrightarrow> mapped_C (get_c_obj s m ob).[unat pd] = 0"
    "\<exists>ao. m_objects st (c_obj_name cfg ob) = Some ao \<and>
       o_kind ao = to_kind (kind_C (get_c_obj s m ob)) \<and>
       o_label ao = bits_to_label (c_lbl_name cfg) (label_C (get_c_obj s m ob)) \<and>
       o_clearance ao = to_clearance (c_lbl_name cfg) (to_kind (kind_C (get_c_obj s m ob))) (clearance_C (get_c_obj s m ob)) \<and>
       o_server ao = to_server (c_pd_name cfg) (server_C (get_c_obj s m ob)) \<and>
       o_contents ao = plat_contents (phantom_machine_state_'' s) ob \<and>
       o_queue ao = plat_queue (phantom_machine_state_'' s) ob \<and>
       o_inflight ao = plat_inflight (phantom_machine_state_'' s) ob \<and>
       (\<forall>pd < pd_cnt s m. c_pd_name cfg pd \<in> o_mapped ao \<longleftrightarrow> mapped_C (get_c_obj s m ob).[unat pd] \<noteq> 0) \<and>
       (\<forall>b. 1 \<le> b \<and> b \<le> 255 \<longrightarrow> (b \<in> o_badges ao \<longleftrightarrow> badge_used_C (get_c_obj s m ob).[b] \<noteq> 0)) \<and>
       o_badges ao \<subseteq> {1..255}"
    by (simp_all add: Let_def)
qed

lemma base_state_rel_capD:
  assumes "base_state_rel cfg m s st" "pd < pd_cnt s m" "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)"
  shows "object_C (get_c_cap s m pd sl) < obj_cnt s m"
    and "valid_rights_word (rights_C (get_c_cap s m pd sl))"
    and "valid_rights_word (issued_C (get_c_cap s m pd sl))"
    and "badge_C (get_c_cap s m pd sl) \<le> 255"
    and "live_C (get_c_cap s m pd sl) \<noteq> 0 \<longrightarrow>
           ((badge_C (get_c_cap s m pd sl) = 0) \<longleftrightarrow>
             to_kind (kind_C (get_c_obj s m (object_C (get_c_cap s m pd sl)))) \<in> {Buffer, Store}) \<and>
           (\<exists>cid ac. m_caps st cid = Some ac \<and> cap_matches cfg st pd sl (get_c_cap s m pd sl) ac)"
proof -
  have P: "\<forall>pd < pd_cnt s m. \<forall>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<longrightarrow>
    (let cc = get_c_cap s m pd sl in
     object_C cc < obj_cnt s m \<and> valid_rights_word (rights_C cc) \<and> valid_rights_word (issued_C cc) \<and>
     badge_C cc \<le> 255 \<and>
     (live_C cc \<noteq> 0 \<longrightarrow>
       ((badge_C cc = 0) \<longleftrightarrow> to_kind (kind_C (get_c_obj s m (object_C cc))) \<in> {Buffer, Store}) \<and>
       (\<exists>cid ac. m_caps st cid = Some ac \<and> cap_matches cfg st pd sl cc ac)))"
    using assms(1) unfolding base_state_rel_def by simp
  from P[rule_format, OF assms(2) conjI[OF assms(3,4)]] show
    "object_C (get_c_cap s m pd sl) < obj_cnt s m"
    "valid_rights_word (rights_C (get_c_cap s m pd sl))"
    "valid_rights_word (issued_C (get_c_cap s m pd sl))"
    "badge_C (get_c_cap s m pd sl) \<le> 255"
    "live_C (get_c_cap s m pd sl) \<noteq> 0 \<longrightarrow>
       ((badge_C (get_c_cap s m pd sl) = 0) \<longleftrightarrow>
         to_kind (kind_C (get_c_obj s m (object_C (get_c_cap s m pd sl)))) \<in> {Buffer, Store}) \<and>
       (\<exists>cid ac. m_caps st cid = Some ac \<and> cap_matches cfg st pd sl (get_c_cap s m pd sl) ac)"
    by (simp_all add: Let_def)
qed

lemma base_state_rel_caps_revD:
  assumes "base_state_rel cfg m s st" "m_caps st cid = Some ac" "c_holder ac \<noteq> monitor_pd"
  shows "\<exists>pd < pd_cnt s m. \<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<and>
           live_C (get_c_cap s m pd sl) \<noteq> 0 \<and>
           cap_matches cfg st pd sl (get_c_cap s m pd sl) ac"
proof -
  have P: "\<forall>cid ac. m_caps st cid = Some ac \<and> c_holder ac \<noteq> monitor_pd \<longrightarrow>
    (\<exists>pd < pd_cnt s m. \<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<and>
      live_C (get_c_cap s m pd sl) \<noteq> 0 \<and>
      cap_matches cfg st pd sl (get_c_cap s m pd sl) ac)"
    using assms(1) unfolding base_state_rel_def by (elim conjE) assumption
  from P[rule_format, OF conjI[OF assms(2,3)]] show ?thesis .
qed

end
