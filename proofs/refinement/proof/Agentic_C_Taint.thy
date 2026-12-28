(*
 * cut_off, raise_taint and agentic_taint do what the abstract model does when every platform
 * call succeeds.
 *)

theory Agentic_C_Taint
  imports Agentic_C_Cut_Order Agentic_C_Cleanup_Refines
begin

section \<open>Changes to domains alone\<close>

lemma op_state_rel_pds:
  assumes rel: "op_state_rel cfg m D P s st"
    and mon: "mon_valid t m" "pd_cnt t m = pd_cnt s m" "obj_cnt t m = obj_cnt s m"
    and slots: "\<And>q. slots_C (get_c_pd t m q) = slots_C (get_c_pd s m q)"
    and heaps: "heap_agentic_cap_C t = heap_agentic_cap_C s" "heap_agentic_object_C t = heap_agentic_object_C s"
    and plat: "plat_caps (phantom_machine_state_'' t) = plat_caps (phantom_machine_state_'' s)"
      "plat_access (phantom_machine_state_'' t) = plat_access (phantom_machine_state_'' s)"
      "plat_contents (phantom_machine_state_'' t) = plat_contents (phantom_machine_state_'' s)"
      "plat_queue (phantom_machine_state_'' t) = plat_queue (phantom_machine_state_'' s)"
      "plat_inflight (phantom_machine_state_'' t) = plat_inflight (phantom_machine_state_'' s)"
    and same: "m_caps st' = m_caps st" "m_objects st' = m_objects st" "m_next_id st' = m_next_id st"
      "m_originals st' = m_originals st" "dom (m_pds st') = dom (m_pds st)"
    and pds: "\<And>q ap. q < pd_cnt s m \<Longrightarrow> m_pds st (c_pd_name cfg q) = Some ap \<Longrightarrow>
      pd_rel cfg (phantom_machine_state_'' s) (q \<in> D) q (get_c_pd s m q) ap \<Longrightarrow>
      \<exists>ap'. m_pds st' (c_pd_name cfg q) = Some ap' \<and>
        pd_rel cfg (phantom_machine_state_'' t) (q \<in> D') q (get_c_pd t m q) ap'"
  shows "op_state_rel cfg m D' P t st'"
proof -
  note r = op_state_relD[OF rel]
  have names: "caps_named st'" "badge_owner st'" "slot_order st'"
    using r(4-6) names_cong[OF same(1,3)] by simp_all
  have matches: "cap_matches cfg st' = cap_matches cfg st"
    by (intro ext) (simp add: cap_matches_def same)
  have kernel: "kernel_rel P m t"
    using r(2) c_memory_rights_cong[OF heaps(1) slots]
    unfolding kernel_rel_def Let_def mon slots heaps plat by simp
  have doms: "\<forall>q < pd_cnt s m. \<exists>ap. m_pds st' (c_pd_name cfg q) = Some ap \<and>
      pd_rel cfg (phantom_machine_state_'' t) (q \<in> D') q (get_c_pd t m q) ap"
    using op_state_rel_pd[OF rel] pds by metis
  have objs: "obj_rel cfg (phantom_machine_state_'' t) = obj_rel cfg (phantom_machine_state_'' s)"
    by (intro ext) (simp only: obj_rel_def plat)
  show ?thesis
    using rel doms names kernel mon(1)
    unfolding op_state_rel_def mon(2,3) slots heaps matches same objs by blast
qed

text \<open>Suspending a domain, and letting it run again.\<close>

definition c_pause :: "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_pause m pd s = dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (suspensions_C_update (\<lambda>_. 1)))
    (s\<lparr>phantom_machine_state_'' := plat_do_suspend pd (phantom_machine_state_'' s)\<rparr>)"

definition c_unpause :: "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_unpause m pd s = dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (suspensions_C_update (\<lambda>_. 0)))
    (s\<lparr>phantom_machine_state_'' := plat_do_resume pd (phantom_machine_state_'' s)\<rparr>)"

lemma pause_refines:
  assumes rel: "op_state_rel cfg m {} P s st" and pd: "pd < pd_cnt s m"
  shows "op_state_rel cfg m {pd} P (c_pause m pd s) st"
proof (rule op_state_rel_pds[OF rel])
  fix q ap assume q: "q < pd_cnt s m" "m_pds st (c_pd_name cfg q) = Some ap"
    "pd_rel cfg (phantom_machine_state_'' s) (q \<in> {}) q (get_c_pd s m q) ap"
  have b: "q < 16" "pd < 16" using q(1) pd op_state_relD(7)[OF rel] by simp_all
  then have "q \<noteq> pd \<Longrightarrow> pd_ptr m q \<noteq> pd_ptr m pd" using pd_ptr_eq_iff[OF b] by blast
  with b show "\<exists>ap'. m_pds st (c_pd_name cfg q) = Some ap' \<and>
      pd_rel cfg (phantom_machine_state_'' (c_pause m pd s)) (q \<in> {pd}) q (get_c_pd (c_pause m pd s) m q) ap'"
    using q(2,3) by (cases "q = pd") (simp_all add: pd_rel_def c_pause_def plat_do_suspend_def)
qed (use op_state_relD(1)[OF rel] in \<open>simp_all add: c_pause_def plat_do_suspend_def\<close>)

lemma unpause_refines:
  assumes rel: "op_state_rel cfg m {pd} P s st" and pd: "pd < pd_cnt s m"
  shows "op_state_rel cfg m {} P (c_unpause m pd s) st"
proof (rule op_state_rel_pds[OF rel])
  fix q ap assume q: "q < pd_cnt s m" "m_pds st (c_pd_name cfg q) = Some ap"
    "pd_rel cfg (phantom_machine_state_'' s) (q \<in> {pd}) q (get_c_pd s m q) ap"
  have b: "q < 16" "pd < 16" using q(1) pd op_state_relD(7)[OF rel] by simp_all
  then have "q \<noteq> pd \<Longrightarrow> pd_ptr m q \<noteq> pd_ptr m pd" using pd_ptr_eq_iff[OF b] by blast
  with b show "\<exists>ap'. m_pds st (c_pd_name cfg q) = Some ap' \<and>
      pd_rel cfg (phantom_machine_state_'' (c_unpause m pd s)) (q \<in> {}) q (get_c_pd (c_unpause m pd s) m q) ap'"
    using q(2,3) by (cases "q = pd") (simp_all add: pd_rel_def c_unpause_def plat_do_resume_def)
qed (use op_state_relD(1)[OF rel] in \<open>simp_all add: c_unpause_def plat_do_resume_def\<close>)

text \<open>Raising the taint, before anything is cut off.\<close>

lemma raise_refines:
  assumes rel: "op_state_rel cfg m {} {} s st" and pd: "pd < pd_cnt s m"
  shows "op_state_rel cfg m {} {}
    (dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (taint_C_update (\<lambda>a. a OR ls))) s)
    (raise (c_pd_name cfg pd) (bits_to_label (c_lbl_name cfg) ls) st)" (is "op_state_rel _ _ _ _ ?t ?st")
proof (rule op_state_rel_pds[OF rel])
  fix q ap assume q: "q < pd_cnt s m" "m_pds st (c_pd_name cfg q) = Some ap"
    "pd_rel cfg (phantom_machine_state_'' s) (q \<in> {}) q (get_c_pd s m q) ap"
  have b: "q < 16" "pd < 16" using q(1) pd op_state_relD(7)[OF rel] by simp_all
  then have "q \<noteq> pd \<Longrightarrow> pd_ptr m q \<noteq> pd_ptr m pd" using pd_ptr_eq_iff[OF b] by blast
  with b show "\<exists>ap'. m_pds ?st (c_pd_name cfg q) = Some ap' \<and>
      pd_rel cfg (phantom_machine_state_'' ?t) (q \<in> {}) q (get_c_pd ?t m q) ap'"
    using q(2,3) pd_name_eq[OF rel q(1) pd] by (cases "q = pd") (simp_all add: pd_rel_def raise_def bits_to_label_or)
next
  show "dom (m_pds ?st) = dom (m_pds st)" by (auto simp: raise_def split: if_splits)
qed (use op_state_relD(1)[OF rel] in simp_all)

section \<open>Cutting off one capability\<close>

definition c_clean_up ::
  "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals"
where
  "c_clean_up m pd ob badge removed kept s =
    (let k = to_kind (kind_C (get_c_obj s m ob)) in
     if k \<notin> {Buffer, Store} then c_clean_up_endpoint ob badge removed kept s
     else if k = Buffer \<and> removed AND MASK_RW \<noteq> 0
     then c_clean_up_buffer m pd ob (c_memory_rights s m pd ob) s
     else s)"

lemma c_clean_up_frames [simp]:
  "mon_valid (c_clean_up m pd ob b removed kept s) m = mon_valid s m"
  "suspensions_C (get_c_pd (c_clean_up m pd ob b removed kept s) m q) = suspensions_C (get_c_pd s m q)"
  "failed_C (get_c_pd (c_clean_up m pd ob b removed kept s) m q) = failed_C (get_c_pd s m q)"
  "pd_cnt (c_clean_up m pd ob b removed kept s) m = pd_cnt s m"
  "plat_ok (phantom_machine_state_'' (c_clean_up m pd ob b removed kept s)) = plat_ok (phantom_machine_state_'' s)"
  by (simp_all add: c_clean_up_def c_clean_up_buffer_def c_drop_mapping_def Let_def)

lemma caps_in_bounds_rel:
  assumes rel: "op_state_rel cfg m D P s st" and pd: "pd < pd_cnt s m"
  shows "caps_in_bounds s m pd"
  unfolding caps_in_bounds_def
  using op_state_rel_slots[OF rel pd] op_state_rel_capD(1)[OF rel pd] op_state_relD(8)[OF rel]
  by (auto intro: order.strict_trans2)

lemma cut_words:
  fixes r :: "32 word"
  shows "r AND NOT (r AND NOT w) = r AND w"
    and "(r AND w) AND x = 0 \<Longrightarrow> (r AND NOT w) AND x = r AND x"
  by (auto simp: bit_eq_iff bit_simps)

text \<open>The C state just before the clean-up, with the rights already gone.\<close>

definition c_set_rights ::
  "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_set_rights m pd sl r s =
    heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := rights_C_update (\<lambda>_. r) (h (cap_ptr m pd sl))))
      (s\<lparr>phantom_machine_state_'' := plat_do_set_rights pd sl r (phantom_machine_state_'' s)\<rparr>)"

lemma c_set_rights_frames [simp]:
  "mon_valid (c_set_rights m pd sl r s) m = mon_valid s m"
  "pd_cnt (c_set_rights m pd sl r s) m = pd_cnt s m"
  "obj_cnt (c_set_rights m pd sl r s) m = obj_cnt s m"
  "suspensions_C (get_c_pd (c_set_rights m pd sl r s) m q) = suspensions_C (get_c_pd s m q)"
  "failed_C (get_c_pd (c_set_rights m pd sl r s) m q) = failed_C (get_c_pd s m q)"
  "heap_agentic_object_C (c_set_rights m pd sl r s) = heap_agentic_object_C s"
  "plat_ok (phantom_machine_state_'' (c_set_rights m pd sl r s)) = plat_ok (phantom_machine_state_'' s)"
  by (simp_all add: c_set_rights_def)

lemma cut_clean_up:
  fixes cfg m s st pd sl
  defines "cc \<equiv> get_c_cap s m pd sl"
  defines "t \<equiv> c_set_rights m pd sl (rights_C cc AND NOT MASK_WC) s"
  assumes rel: "op_state_rel cfg m D {} s st" and pd: "pd < pd_cnt s m"
    and sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)" and live: "live_C cc \<noteq> 0"
    and ac: "m_caps st cid = Some ac" "cap_matches cfg st pd sl cc ac"
    and inv: "base_inv st" "queue_has_write st" and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "clean_up' m pd (object_C cc) (badge_C cc) (rights_C cc AND MASK_WC) (rights_C cc AND NOT MASK_WC) \<bullet> t
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> op_state_rel cfg m D {} s' (leave_servers st (cut_cap ac st)) \<and>
        s' = c_clean_up m pd (object_C cc) (badge_C cc) (rights_C cc AND MASK_WC) (rights_C cc AND NOT MASK_WC) t \<rbrace>"
proof -
  let ?ob = "object_C cc" and ?gone = "rights_C cc AND MASK_WC" and ?kept = "rights_C cc AND NOT MASK_WC"
  let ?cut = "ac\<lparr>c_rights := c_rights ac - {Write, Call}\<rparr>"
  let ?k = "to_kind (kind_C (get_c_obj s m ?ob))"
  define P where "P = (if ?k = Buffer \<and> ?kept AND MASK_RW \<noteq> rights_C cc AND MASK_RW then {(pd, ?ob)} else {})"
  note C = op_state_rel_capD[OF rel pd sl, folded cc_def]
  have am: "c_holder ac = c_pd_name cfg pd" "c_obj ac = c_obj_name cfg ?ob" "c_rights ac = bits_to_rights (rights_C cc)"
    "c_issued ac = bits_to_rights (issued_C cc)" "c_badge ac = (if badge_C cc = 0 then None else Some (unat (badge_C cc)))"
    using ac(2) unfolding cap_matches_def by simp_all
  have id: "c_id ac = cid" by (rule caps_namedD(1)[OF op_state_relD(4)[OF rel] ac(1)])
  have eq: "names_eq ac ?cut" by (simp add: names_eq_def)
  have gone: "bits_to_rights ?gone = c_rights ac \<inter> {Write, Call}"
    and kept: "bits_to_rights ?kept = c_rights ac - {Write, Call}"
    unfolding am(3) by (rule bits_to_rights_wc)+
  have valid: "valid_rights_word ?kept"
    using C(2) unfolding valid_rights_word_def by (auto simp: bit_eq_iff bit_simps)
  have t: "t = heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := rights_C_update (\<lambda>_. ?kept) cc))
      (s\<lparr>phantom_machine_state_'' := plat_do_set_rights pd sl ?kept (phantom_machine_state_'' s)\<rparr>)"
    unfolding t_def c_set_rights_def by (subst cap_heap_upd_const) (simp add: cc_def)
  have rel1: "op_state_rel cfg m D P t (st\<lparr>m_caps := (m_caps st)(cid \<mapsto> ?cut)\<rparr>)"
  proof -
    let ?cc = "rights_C_update (\<lambda>_. ?kept) cc"
    have r: "rights_C ?cc = ?kept" "object_C ?cc = ?ob" by simp_all
    show ?thesis
      unfolding t
      apply (rule set_rights_refines[OF rel pd sl _ ac(1), of ?cc ?cut P, unfolded r])
      using live ac(2) valid C(3) eq kept am(4) by (simp_all add: P_def flip: cc_def)
  qed
  have loss: "one_loss st (st\<lparr>m_caps := (m_caps st)(cid \<mapsto> ?cut)\<rparr>) cid ac (bits_to_rights ?gone)"
    unfolding one_loss_def gone using ac(1) eq pd_name_monitor[OF rel pd] am(1)
    by (auto intro!: exI[of _ "Some ?cut"])
  have obj: "get_c_obj t m ?ob = get_c_obj s m ?ob" by (simp add: t_def)
  have ob: "?ob < obj_cnt t m" and pdt: "pd < pd_cnt t m" and pokt: "plat_ok (phantom_machine_state_'' t)"
    using C(1) pd pok by (simp_all add: t_def)
  have st: "caps_named st" "badge_owner st" "inv_holder_mapped st"
    using op_state_relD(4,5)[OF rel] inv(1) unfolding base_inv_def by blast+
  have badge: "badge_C cc = 0 \<longleftrightarrow> to_kind (kind_C (get_c_obj t m ?ob)) \<in> {Buffer, Store}"
    unfolding obj using C(5) live by blast
  have cut: "cleanup_one ?cut (bits_to_rights ?gone) (st\<lparr>m_caps := (m_caps st)(cid \<mapsto> ?cut)\<rparr>) = cut_cap ac st"
    unfolding gone cut_cap_def Let_def id ..
  have P: "P - {(pd, ?ob)} = {}" by (simp add: P_def)
  have abs: "clean_up' m pd ?ob (badge_C cc) ?gone ?kept \<bullet> t
      \<lbrace> \<lambda>Res r s'. r = 1 \<and> op_state_rel cfg m D {} s' (leave_servers st (cut_cap ac st)) \<and>
          queue_has_write (leave_servers st (cut_cap ac st)) \<rbrace>"
  proof (rule clean_up'_refines[OF rel1 pdt ob pokt st(1,2) inv(2) st(3) loss am(2,1,5) badge _ _ eq, unfolded cut P])
    show "Write \<in> bits_to_rights ?kept" if "Write \<in> c_rights ac" "Write \<notin> bits_to_rights ?gone"
      using that unfolding gone by simp
    show "(pd, ?ob) \<notin> P" if "?gone AND MASK_RW = 0" using cut_words(2)[OF that] by (simp add: P_def)
  qed
  have pd16: "pd < 16" and ob32: "?ob < 32" and pc: "pd_cnt t m \<le> 16"
    using pdt ob op_state_relD(7,8)[OF rel1] by simp_all
  have conc: "clean_up' m pd ?ob (badge_C cc) ?gone ?kept \<bullet> t
      \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = c_clean_up m pd ?ob (badge_C cc) ?gone ?kept t \<rbrace>"
    by (rule runs_to_weaken[OF clean_up'_ok[OF op_state_relD(1)[OF rel1] pd16 ob32 caps_in_bounds_rel[OF rel1 pdt] pc pokt]])
      (auto simp: c_clean_up_def Let_def split: if_splits exception_or_result_splits)
  show ?thesis
    by (rule runs_to_weaken[OF runs_to_conj[THEN iffD2, OF conjI[OF abs conc]]]) (auto split: exception_or_result_splits)
qed

theorem cut_off'_refines:
  assumes rel: "base_state_rel cfg m s st" and pd: "pd < pd_cnt s m"
    and sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)" and live: "live_C (get_c_cap s m pd sl) \<noteq> 0"
    and ac: "m_caps st cid = Some ac" "cap_matches cfg st pd sl (get_c_cap s m pd sl) ac"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "cut_off' m pd sl (rights_C (get_c_cap s m pd sl) AND NOT MASK_WC) \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> op_state_rel cfg m {} {} s' (leave_servers st (cut_cap ac st)) \<and>
        plat_ok (phantom_machine_state_'' s') \<rbrace>"
proof -
  note op = base_state_rel_op[OF rel]
  note inv = base_state_rel_parts(3,4)[OF rel]
  note mv = op_state_relD(1)[OF op]
  note dom = base_state_rel_pdD(2,3)[OF rel pd]
  have pd16: "pd < 16" and sl65: "sl < 65" using slot_facts[OF op pd sl(2)] by simp_all
  have ob: "object_C (get_c_cap s m pd sl) < 32"
    using op_state_rel_capD(1)[OF op pd sl] op_state_relD(8)[OF op] by simp
  note plain = cut_clean_up[OF op pd sl live ac inv pok]
  have paused: "clean_up' m pd (object_C (get_c_cap s m pd sl)) (badge_C (get_c_cap s m pd sl))
      (rights_C (get_c_cap s m pd sl) AND MASK_WC) (rights_C (get_c_cap s m pd sl) AND NOT MASK_WC) \<bullet>
      (c_set_rights m pd sl (rights_C (get_c_cap s m pd sl) AND NOT MASK_WC) (c_pause m pd s))
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> op_state_rel cfg m {pd} {} s' (leave_servers st (cut_cap ac st)) \<and>
        s' = c_clean_up m pd (object_C (get_c_cap s m pd sl)) (badge_C (get_c_cap s m pd sl))
          (rights_C (get_c_cap s m pd sl) AND MASK_WC) (rights_C (get_c_cap s m pd sl) AND NOT MASK_WC)
          (c_set_rights m pd sl (rights_C (get_c_cap s m pd sl) AND NOT MASK_WC) (c_pause m pd s)) \<rbrace>"
    using cut_clean_up[OF pause_refines[OF op pd], of pd sl cid ac] pd sl live ac inv pok
    by (simp add: c_pause_def)
  let ?r = "rights_C (get_c_cap s m pd sl)" and ?u = "leave_servers st (cut_cap ac st)"
  have finish: "clean_up' m pd (object_C (get_c_cap t m pd sl)) (badge_C (get_c_cap t m pd sl))
      (?r AND MASK_WC) (?r AND NOT MASK_WC) \<bullet> (c_set_rights m pd sl (?r AND NOT MASK_WC) t)
    \<lbrace> \<lambda>Res va t'. va = 1 \<and> (end' m pd v 1 \<bullet> t'
        \<lbrace> \<lambda>Res r s'. r = 1 \<and> op_state_rel cfg m {} {} s' ?u \<and> plat_ok (phantom_machine_state_'' s') \<rbrace>) \<rbrace>"
    if t: "t = (if v = 0 then s else c_pause m pd s)" for t v
  proof (cases "v = 0")
    case True
    have last: "end' m pd v 1 \<bullet> t' \<lbrace> \<lambda>Res r s'. r = 1 \<and> op_state_rel cfg m {} {} s' ?u \<and>
        plat_ok (phantom_machine_state_'' s') \<rbrace>"
      if t': "op_state_rel cfg m {} {} t' ?u" "plat_ok (phantom_machine_state_'' t')"
        "suspensions_C (get_c_pd t' m pd) = 0" "failed_C (get_c_pd t' m pd) = 0" for t'
      by (rule runs_to_weaken[OF end'_ok[OF op_state_relD(1)[OF t'(1)] pd16 _ t'(4,2)]])
        (use True t' in \<open>auto split: exception_or_result_splits\<close>)
    show ?thesis
      unfolding t using True
      by simp (rule runs_to_weaken[OF plain[simplified]], use pok dom in \<open>auto intro!: last[unfolded True] split: exception_or_result_splits\<close>)
  next
    case False
    have last: "end' m pd v 1 \<bullet> t' \<lbrace> \<lambda>Res r s'. r = 1 \<and> op_state_rel cfg m {} {} s' ?u \<and>
        plat_ok (phantom_machine_state_'' s') \<rbrace>"
      if t': "op_state_rel cfg m {pd} {} t' ?u" "plat_ok (phantom_machine_state_'' t')"
        "suspensions_C (get_c_pd t' m pd) = 1" "failed_C (get_c_pd t' m pd) = 0" "pd < pd_cnt t' m" for t'
      using unpause_refines[OF t'(1,5)] t'(2) unfolding c_unpause_def
      by (intro runs_to_weaken[OF end'_ok[OF op_state_relD(1)[OF t'(1)] pd16 _ t'(4,2)]])
        (use False t'(3) in \<open>auto split: exception_or_result_splits\<close>)
    have p: "get_c_cap (c_pause m pd s) m pd sl = get_c_cap s m pd sl"
      "plat_ok (phantom_machine_state_'' (c_pause m pd s))" "pd < pd_cnt (c_pause m pd s) m"
      "suspensions_C (get_c_pd (c_pause m pd s) m pd) = 1" "failed_C (get_c_pd (c_pause m pd s) m pd) = 0"
      using pok pd dom by (simp_all add: c_pause_def)
    show ?thesis
      unfolding t using False p
      by simp (rule runs_to_weaken[OF paused[simplified]], auto intro!: last split: exception_or_result_splits)
  qed
  have words: "?r AND (NOT ?r OR MASK_WC) = ?r AND MASK_WC" "?r AND 0xFFFFFFF9 = ?r AND NOT MASK_WC"
    using cut_words(1)[of ?r MASK_WC] by simp_all
  show ?thesis
    unfolding cut_off'_def
    supply agentic_plat_cut_off'_ok[runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule sl65)
    subgoal by (rule pd16)
    subgoal by (rule mon_validD(1)[OF mv])
    subgoal by (rule mon_validD(3)[OF mv pd16 sl65])
    subgoal by (rule ob)
    unfolding array_ptr_index_obj_ptr[OF ob]
    apply (rule runs_to_weaken[OF must_wait'_spec[OF mv ob]])
    apply (clarsimp split: exception_or_result_splits)
    subgoal for v
      supply begin'_ok[OF mv pd16 dom pok, runs_to_vcg]
      apply (runs_to_vcg (nosplit))
      subgoal for t
        using pok by (simp split: if_splits)
      subgoal for t
        unfolding words
        apply (rule runs_to_weaken[OF finish[of t v, unfolded c_set_rights_def]])
        subgoal by (simp add: c_pause_def split: if_splits)
        apply (clarsimp split: exception_or_result_splits)
        done
      done
    done
qed

section \<open>The loop over a domain's slots\<close>

definition slots_done :: "monitor_state \<Rightarrow> cap_id set \<Rightarrow> nat \<Rightarrow> cap_id set" where
  "slots_done s B n = {cid \<in> B. \<exists>c. m_caps s cid = Some c \<and> c_slot c < n}"

context
  fixes cfg m t st pd sl X ap n
  assumes s: "cut_inv st" and rel: "op_state_rel cfg m {} {} t (cut_caps (c_pd_name cfg pd) X st)"
    and pd: "pd < pd_cnt t m" and sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd t m pd)"
    and ap: "m_pds st (c_pd_name cfg pd) = Some ap"
    and part: "partly_cut (c_pd_name cfg pd) (ruled_out (c_pd_name cfg pd) (p_taint ap) st)
      (slots_done st (ruled_out (c_pd_name cfg pd) (p_taint ap) st) (unat sl)) st X"
begin

abbreviation (input) "pdn \<equiv> c_pd_name cfg pd"
abbreviation (input) "B \<equiv> ruled_out pdn (p_taint ap) st"
abbreviation (input) "cc \<equiv> get_c_cap t m pd sl"
abbreviation (input) "u \<equiv> cut_caps pdn X st"

lemma part_holds: "X \<subseteq> holds st pdn"
  using part ruled_out_holds ends_left_holds unfolding partly_cut_def by blast

lemma part_base: "base_state_rel cfg m t u"
  using cut_caps_inv[OF s part_holds pd_name_monitor[OF rel pd]] rel
  by (intro base_state_relI) (simp_all add: cut_invD)

text \<open>The C code cuts a slot off if it finds an outbound right that the new taint rules out.\<close>

lemma slot_skipped:
  assumes ao: "m_objects u (c_obj_name cfg (object_C cc)) = Some ao"
    and skip: "live_C cc \<noteq> 0 \<Longrightarrow> rights_C cc AND MASK_WC \<noteq> 0 \<Longrightarrow> admits ao (p_taint ap)"
  shows "partly_cut pdn B (slots_done st B (Suc (unat sl))) st X"
proof -
  have "cid \<in> X" if cid: "cid \<in> B" and c: "m_caps st cid = Some c" "c_slot c = unat sl" for cid c
  proof (rule ccontr)
    assume out: "cid \<notin> X"
    then have cu: "m_caps u cid = Some c" using c(1) by (simp add: cut_caps_cap)
    from cid c(1) obtain ob where h: "c_holder c = pdn" and w: "Write \<in> c_rights c \<or> Call \<in> c_rights c"
      and ob: "m_objects st (c_obj c) = Some ob" "\<not> admits ob (p_taint ap)"
      unfolding ruled_out_def by auto
    note at = cap_at_slot(3,4)[OF rel pd cu h c(2)]
    have "rights_C cc AND MASK_WC \<noteq> 0"
      using w at(2) unfolding bits_to_rights_wc_iff cap_matches_def by simp
    moreover have "m_objects u (c_obj_name cfg (object_C cc)) = Some (cut_obj pdn X st (c_obj c) ob)"
      using ob(1) at(2) unfolding cap_matches_def by (simp add: cut_caps_object)
    ultimately show False using skip at(1) ob(2) ao by simp
  qed
  then have "slots_done st B (Suc (unat sl)) \<subseteq> slots_done st B (unat sl) \<union> X"
    unfolding slots_done_def less_Suc_eq by blast
  then show ?thesis using part unfolding partly_cut_def by blast
qed

lemma slot_cut:
  assumes ao: "m_objects u (c_obj_name cfg (object_C cc)) = Some ao"
    and live: "live_C cc \<noteq> 0" and w: "rights_C cc AND MASK_WC \<noteq> 0" and hit: "\<not> admits ao (p_taint ap)"
    and pok: "plat_ok (phantom_machine_state_'' t)"
  shows "cut_off' m pd sl (rights_C cc AND NOT MASK_WC) \<bullet> t
    \<lbrace> \<lambda>Res r t'. r = 1 \<and> plat_ok (phantom_machine_state_'' t') \<and>
        (\<exists>X'. partly_cut pdn B (slots_done st B (Suc (unat sl))) st X' \<and>
          op_state_rel cfg m {} {} t' (cut_caps pdn X' st)) \<rbrace>"
proof -
  obtain cid ac where ac: "m_caps u cid = Some ac" "cap_matches cfg u pd sl cc ac"
    using op_state_rel_capD(5)[OF rel pd sl] live by blast
  note am = ac(2)[unfolded cap_matches_def]
  from ac(1) obtain c where c: "m_caps st cid = Some c" "ac = (if cid \<in> X then disarm c else c)"
    by (rule cut_caps_capD)
  have wr: "Write \<in> c_rights ac \<or> Call \<in> c_rights ac" using w am unfolding bits_to_rights_wc_iff by simp
  then have out: "cid \<notin> X" and eq: "ac = c" using c(2) by (auto split: if_splits)
  obtain ob where ob: "m_objects st (c_obj c) = Some ob"
  proof (rule op_state_rel_obj[OF rel op_state_rel_capD(1)[OF rel pd sl]])
    fix ao assume "m_objects u (c_obj_name cfg (object_C cc)) = Some ao"
    then show thesis using that am eq by (auto simp: cut_caps_object)
  qed
  have "\<not> admits ob (p_taint ap)"
    using hit ob am eq ao by (auto simp: cut_caps_object)
  then have cid: "cid \<in> B" using c(1) ob wr eq am unfolding ruled_out_def by blast
  have only: "slots_done st B (Suc (unat sl)) \<subseteq> insert cid (slots_done st B (unat sl))"
  proof
    fix j assume "j \<in> slots_done st B (Suc (unat sl))"
    then obtain d where j: "j \<in> B" and d: "m_caps st j = Some d" "c_slot d < Suc (unat sl)"
      unfolding slots_done_def by blast
    show "j \<in> insert cid (slots_done st B (unat sl))"
    proof (cases "c_slot d = unat sl")
      case True
      obtain d' where d': "m_caps u j = Some d'" "c_slot d' = c_slot d" "c_holder d' = c_holder d"
        using d(1) by (cases "j \<in> X") (simp_all add: cut_caps_cap)
      have "c_holder d = pdn" using j d(1) unfolding ruled_out_def by auto
      then have "j = cid"
        using slot_order_unique[OF op_state_relD(6)[OF rel] d'(1) ac(1)] d' am True pd_name_monitor[OF rel pd]
        by simp
      then show ?thesis by simp
    next
      case False
      then show ?thesis using j d unfolding slots_done_def by simp
    qed
  qed
  have inv: "cut_inv u" by (rule cut_caps_inv[OF s part_holds pd_name_monitor[OF rel pd]])
  obtain X' where X': "partly_cut pdn B (insert cid (slots_done st B (unat sl))) st X'"
    "cut_and_leave pdn cid u = cut_caps pdn X' st"
    by (rule partly_cut_step[OF s part ruled_out_holds cid pd_name_monitor[OF rel pd]])
  have "leave_servers u (cut_cap ac u) = cut_caps pdn X' st"
    using cut_and_leave_eq[OF inv ac(1) _ pd_name_monitor[OF rel pd]] am X'(2) by simp
  moreover have "partly_cut pdn B (slots_done st B (Suc (unat sl))) st X'"
    using X'(1) only unfolding partly_cut_def by blast
  ultimately show ?thesis
    by (intro runs_to_weaken[OF cut_off'_refines[OF part_base pd sl live ac pok]])
      (auto split: exception_or_result_splits)
qed

end

section \<open>Raising a domain's taint\<close>

theorem raise_taint'_refines:
  assumes rel: "state_rel cfg m s st" and pd: "pd < pd_cnt s m" and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "raise_taint' m pd ls \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> plat_ok (phantom_machine_state_'' s') \<and>
        state_rel cfg m s' (tainted (c_pd_name cfg pd) (bits_to_label (c_lbl_name cfg) ls) st) \<and>
        (\<exists>p. m_pds st (c_pd_name cfg pd) = Some p \<and>
          bits_to_label (c_lbl_name cfg) (taint_C (get_c_pd s' m pd)) =
            p_taint p \<union> bits_to_label (c_lbl_name cfg) ls) \<rbrace>"
proof -
  let ?pd = "c_pd_name cfg pd" and ?l = "bits_to_label (c_lbl_name cfg) ls"
  let ?st = "raise ?pd ?l st" and ?n = "slots_C (get_c_pd s m pd)"
  let ?s = "dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (taint_C_update (\<lambda>a. a OR ls))) s"
  note base = state_rel_base[OF rel]
  note op = base_state_rel_op[OF base]
  have mon: "?pd \<noteq> monitor_pd" by (rule pd_name_monitor[OF op pd])
  have pd16: "pd < 16" and n64: "?n \<le> 64"
    using pd op_state_relD(7)[OF op] op_state_rel_slots[OF op pd] by simp_all
  have s: "cut_inv st" by (rule base_state_rel_cut_inv[OF base])
  obtain p where p: "m_pds st ?pd = Some p" "p_slots p = unat ?n"
    using base_state_rel_pdD(5)[OF base pd] by blast
  define ap where "ap = p\<lparr>p_taint := p_taint p \<union> ?l\<rparr>"
  have ap: "m_pds ?st ?pd = Some ap" "p_slots ap = unat ?n" and tap: "p_taint ap = p_taint p \<union> ?l"
    using p by (simp_all add: raise_def ap_def)
  have s1: "cut_inv ?st" by (rule raise_inv[OF s p(1)])
  let ?B = "ruled_out ?pd (p_taint ap) ?st"
  have B: "?B = ruled_out ?pd (p_taint p \<union> ?l) st" by (simp add: ruled_out_def tap)
  define I where "I = (\<lambda>(ok :: 8 word, sl) t. ok = 1 \<and> 1 \<le> sl \<and> sl \<le> ?n + 1 \<and> plat_ok (phantom_machine_state_'' t) \<and>
    (\<exists>X. partly_cut ?pd ?B (slots_done ?st ?B (unat sl)) ?st X \<and> op_state_rel cfg m {} {} t (cut_caps ?pd X ?st)))"
  have slots: "slots_C (get_c_pd t m pd) = ?n" "pd < pd_cnt t m"
    "p_taint ap = bits_to_label (c_lbl_name cfg) (taint_C (get_c_pd t m pd))"
    if t: "op_state_rel cfg m {} {} t (cut_caps ?pd X ?st)" for t X
  proof -
    have "?pd \<in> insert monitor_pd (c_pd_name cfg ` {q. q < pd_cnt t m})"
      using op_state_relD(9)[OF t] ap(1) by auto
    then obtain q where q: "q < pd_cnt t m" "?pd = c_pd_name cfg q" using mon by blast
    have "q < 16" using q(1) op_state_relD(7)[OF t] by simp
    then have "pd = q"
      using q(2) pd16 op_state_relD(3)[OF op] unfolding c_cfg_ok_def inj_on_def by simp
    then show pdt: "pd < pd_cnt t m" using q(1) by simp
    obtain ap' where "m_pds (cut_caps ?pd X ?st) ?pd = Some ap'"
      "pd_rel cfg (phantom_machine_state_'' t) (pd \<in> {}) pd (get_c_pd t m pd) ap'"
      by (rule op_state_rel_pd[OF t pdt])
    then have "pd_rel cfg (phantom_machine_state_'' t) (pd \<in> {}) pd (get_c_pd t m pd) ap" using ap(1) by simp
    then have a: "p_slots ap = unat (slots_C (get_c_pd t m pd))"
      "p_taint ap = bits_to_label (c_lbl_name cfg) (taint_C (get_c_pd t m pd))"
      unfolding pd_rel_def by blast+
    show "slots_C (get_c_pd t m pd) = ?n" using a(1) unfolding ap(2) by (rule unat_inj[symmetric])
    show "p_taint ap = bits_to_label (c_lbl_name cfg) (taint_C (get_c_pd t m pd))" by (rule a(2))
  qed
  have slot: "1 \<le> c_slot c \<and> c_slot c \<le> unat ?n" if c: "cid \<in> ?B" "m_caps ?st cid = Some c" for cid c
  proof -
    have h: "c_holder c = ?pd" and c': "m_caps st cid = Some c" using c unfolding ruled_out_def by auto
    then have "c_holder c \<noteq> monitor_pd" using mon by simp
    then obtain q sl where "cap_matches cfg st q sl (get_c_cap s m q sl) c"
      using op_state_rel_cap_slot[OF op c'] by blast
    then have sl: "c_slot c = unat sl" unfolding cap_matches_def by simp
    show ?thesis using cap_at_slot(1,2)[OF op pd c' h sl] unfolding sl word_le_nat_alt by simp
  qed
  have start: "op_state_rel cfg m {} {} ?s ?st" by (rule raise_refines[OF op pd])
  have "slots_done ?st ?B (unat (1 :: 32 word)) = {}" using slot unfolding slots_done_def by fastforce
  then have init: "I (1, 1) ?s"
    unfolding I_def using start partly_cut_empty[of ?pd ?B ?st] pok loop_start[OF n64]
    by (auto intro!: exI[of _ "{}"])
  have final: "state_rel cfg m t (tainted ?pd ?l st)" if I: "I (ok, sl) t" and sl: "\<not> sl \<le> ?n" for ok sl t
  proof -
    obtain X where X: "partly_cut ?pd ?B (slots_done ?st ?B (unat sl)) ?st X"
      and t: "op_state_rel cfg m {} {} t (cut_caps ?pd X ?st)" using I unfolding I_def by auto
    have "slots_done ?st ?B (unat sl) = ?B"
    proof -
      have "\<exists>c. m_caps ?st cid = Some c \<and> c_slot c < unat sl" if cid: "cid \<in> ?B" for cid
      proof -
        obtain c where c: "m_caps ?st cid = Some c" using cid unfolding ruled_out_def by blast
        have "unat ?n < unat sl" using sl by (simp add: word_le_nat_alt)
        then show ?thesis using slot[OF cid c] c by (intro exI[of _ c]) simp
      qed
      then show ?thesis unfolding slots_done_def by blast
    qed
    then have eq: "cut_caps ?pd X ?st = tainted ?pd ?l st"
      using partly_cut_all[of ?pd ?B ?st X] X tainted_cut_caps[OF s state_rel_flow[OF rel] p(1) mon] B by simp
    have X': "X \<subseteq> holds ?st ?pd"
      using X ruled_out_holds ends_left_holds unfolding partly_cut_def by blast
    have core: "core_inv (tainted ?pd ?l st)"
      unfolding tainted_def by (intro leave_core do_taint_core state_rel_core_inv[OF rel])
    show ?thesis
      using cut_invD[OF cut_caps_inv[OF s1 X' mon]] t core
      unfolding eq state_rel_def core_inv_def by (blast intro: base_state_relI)
  qed
  have same: "slots_C (get_c_pd t m pd) = ?n" if "I (ok, sl) t" for ok sl t
    using that slots(1) unfolding I_def by blast
  have label: "bits_to_label (c_lbl_name cfg) (taint_C (get_c_pd t m pd)) = p_taint p \<union> ?l"
    if "I (ok, sl) t" for ok sl t
    using that slots(3) unfolding I_def tap by auto
  have step: "sl < 0x41" "IS_VALID(agentic_cap_C) t (cap_ptr m pd sl)" "object_C (get_c_cap t m pd sl) < 0x20"
    if I: "I (ok, sl) t" and le: "sl \<le> ?n" for ok sl t
  proof -
    obtain X where X: "partly_cut ?pd ?B (slots_done ?st ?B (unat sl)) ?st X"
      and t: "op_state_rel cfg m {} {} t (cut_caps ?pd X ?st)"
      and ge: "1 \<le> sl" and pokt: "plat_ok (phantom_machine_state_'' t)" using I unfolding I_def by auto
    note st = slots[OF t]
    have le': "sl \<le> slots_C (get_c_pd t m pd)" using le st(1) by simp
    note ctx = s1 t st(2) ge le' ap(1) X
    note next_slot = loop_step(1-3)[OF le n64]
    have sl64: "unat (sl + 1) = Suc (unat sl)" by (rule unat_Suc_32[OF order_trans[OF le n64]])
    show sl65: "sl < 0x41" by (rule next_slot(1))
    show "IS_VALID(agentic_cap_C) t (cap_ptr m pd sl)" by (rule mon_validD(3)[OF op_state_relD(1)[OF t] pd16 sl65])
    have ob: "object_C (get_c_cap t m pd sl) < obj_cnt t m" by (rule op_state_rel_capD(1)[OF t st(2) ge le'])
    then show "object_C (get_c_cap t m pd sl) < 0x20" using op_state_relD(8)[OF t] by simp
  qed
  have body: "\<exists>hit. (hit \<longrightarrow> live_C (get_c_cap t m pd sl) \<noteq> 0 \<and> rights_C (get_c_cap t m pd sl) AND MASK_WC \<noteq> 0) \<and>
      (live_C (get_c_cap t m pd sl) \<noteq> 0 \<longrightarrow> rights_C (get_c_cap t m pd sl) AND MASK_WC \<noteq> 0 \<longrightarrow>
        admits' (obj_ptr m (object_C (get_c_cap t m pd sl))) (taint_C (get_c_pd t m pd)) \<bullet> t
          \<lbrace> \<lambda>Res r t'. t' = t \<and> (r = 0 \<longleftrightarrow> hit) \<rbrace>) \<and>
      (hit \<longrightarrow> (cut_off' m pd sl (rights_C (get_c_cap t m pd sl) AND NOT MASK_WC) \<bullet> t
        \<lbrace> \<lambda>Res r t'. r = 1 \<and> I (1, sl + 1) t' \<rbrace>)) \<and>
      (\<not> hit \<longrightarrow> I (1, sl + 1) t)"
    if I: "I (ok, sl) t" and le: "sl \<le> ?n" for ok sl t
  proof -
    obtain X where X: "partly_cut ?pd ?B (slots_done ?st ?B (unat sl)) ?st X"
      and t: "op_state_rel cfg m {} {} t (cut_caps ?pd X ?st)"
      and ge: "1 \<le> sl" and pokt: "plat_ok (phantom_machine_state_'' t)" using I unfolding I_def by auto
    note st = slots[OF t]
    have le': "sl \<le> slots_C (get_c_pd t m pd)" using le st(1) by simp
    note ctx = s1 t st(2) ge le' ap(1) X
    note next_slot = loop_step(2,3)[OF le n64]
    have sl64: "Suc (unat sl) = unat (sl + 1)" by (rule unat_Suc_32[symmetric, OF order_trans[OF le n64]])
    have ob: "object_C (get_c_cap t m pd sl) < obj_cnt t m" by (rule op_state_rel_capD(1)[OF t st(2) ge le'])
    obtain ao where ao: "m_objects (cut_caps ?pd X ?st) (c_obj_name cfg (object_C (get_c_cap t m pd sl))) = Some ao"
      by (rule op_state_rel_obj[OF t ob])
    note adm = admits'_spec[OF part_base[OF ctx] ob ao, of "taint_C (get_c_pd t m pd)", folded st(3)]
    let ?hit = "live_C (get_c_cap t m pd sl) \<noteq> 0 \<and> rights_C (get_c_cap t m pd sl) AND MASK_WC \<noteq> 0 \<and>
      \<not> admits ao (p_taint ap)"
    have cut: "cut_off' m pd sl (rights_C (get_c_cap t m pd sl) AND NOT MASK_WC) \<bullet> t
        \<lbrace> \<lambda>Res r t'. r = 1 \<and> I (1, sl + 1) t' \<rbrace>" if ?hit
      by (rule runs_to_weaken[OF slot_cut[OF ctx ao _ _ _ pokt, unfolded sl64]])
        (use that next_slot in \<open>auto simp: I_def split: exception_or_result_splits\<close>)
    have skip: "I (1, sl + 1) t" if "\<not> ?hit"
      using slot_skipped[OF ctx ao, unfolded sl64] that next_slot pokt t unfolding I_def by blast
    show ?thesis
    proof (intro exI[of _ ?hit] conjI impI)
      assume "live_C (get_c_cap t m pd sl) \<noteq> 0" "rights_C (get_c_cap t m pd sl) AND MASK_WC \<noteq> 0"
      then show "admits' (obj_ptr m (object_C (get_c_cap t m pd sl))) (taint_C (get_c_pd t m pd)) \<bullet> t
          \<lbrace> \<lambda>Res r t'. t' = t \<and> (r = 0 \<longleftrightarrow> ?hit) \<rbrace>"
        by (intro runs_to_weaken[OF adm]) (auto split: exception_or_result_splits)
    qed (use cut skip in blast)+
  qed
  show ?thesis
    unfolding raise_taint'_def
    apply runs_to_vcg
    subgoal by (rule pd16)
    subgoal by (rule mon_validD(1)[OF op_state_relD(1)[OF op]])
    subgoal by (rule mon_validD(2)[OF op_state_relD(1)[OF op] pd16])
    apply (rule runs_to_whileLoop_res[where
        R="measure (\<lambda>((_, sl), _). Suc (unat ?n) - unat sl)" and I=I])
    subgoal for a t
      apply (cases a)
      subgoal for ok sl
        apply clarsimp
        subgoal premises p
        proof -
          have I: "I (ok, sl) t" using p by simp
          then have le: "sl \<le> ?n" using p same by simp
          have ok: "ok = 1" using I unfolding I_def by simp
          note bounds = step[OF I le]
          have less: "Suc (unat ?n) - unat (sl + 1) < Suc (unat ?n) - unat sl" by (rule loop_step(5)[OF le n64])
          obtain hit where hit: "hit \<Longrightarrow> live_C (get_c_cap t m pd sl) \<noteq> 0"
            "hit \<Longrightarrow> rights_C (get_c_cap t m pd sl) AND MASK_WC \<noteq> 0"
            and adm: "live_C (get_c_cap t m pd sl) \<noteq> 0 \<Longrightarrow> rights_C (get_c_cap t m pd sl) AND MASK_WC \<noteq> 0 \<Longrightarrow>
              admits' (obj_ptr m (object_C (get_c_cap t m pd sl))) (taint_C (get_c_pd t m pd)) \<bullet> t
                \<lbrace> \<lambda>Res r t'. t' = t \<and> (r = 0 \<longleftrightarrow> hit) \<rbrace>"
            and cut: "hit \<Longrightarrow> cut_off' m pd sl (rights_C (get_c_cap t m pd sl) AND NOT MASK_WC) \<bullet> t
              \<lbrace> \<lambda>Res r t'. r = 1 \<and> I (1, sl + 1) t' \<rbrace>"
            and skip: "\<not> hit \<Longrightarrow> I (1, sl + 1) t"
            using body[OF I le] by blast
          show ?thesis
            unfolding field_lvalue_caps_nest[OF pd16 bounds(1)] ok mask_consts_eq
            apply runs_to_vcg
            subgoal by (rule bounds(1))
            subgoal by (rule bounds(2))
            subgoal by (rule bounds(3))
            subgoal
              unfolding array_ptr_index_obj_ptr[OF bounds(3)]
              apply (rule runs_to_weaken[OF adm], assumption, assumption)
              apply (clarsimp split: exception_or_result_splits)
              apply (cases hit)
              subgoal
                apply simp
                apply runs_to_vcg
                apply (rule runs_to_weaken[OF cut[simplified]], assumption)
                using less by (auto split: exception_or_result_splits)
              subgoal
                using less skip by simp
              done
            using less hit skip by blast+
        qed
        done
      done
    subgoal for a t
      using final[of "fst a" "snd a" t] same[of "fst a" "snd a" t] label[of "fst a" "snd a" t] p(1)
      by (cases a) (auto simp: I_def)
    subgoal by (rule wf_measure)
    subgoal by (rule init)
    done
qed

section \<open>The operation\<close>

theorem agentic_taint'_refines:
  assumes rel: "state_rel cfg m s st" and pd: "pd < pd_cnt s m" and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_taint' m pd ls \<bullet> s
    \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and> plat_ok (phantom_machine_state_'' s') \<and>
        (\<exists>st'. exec_action (OpTaint monitor_pd (c_pd_name cfg pd) (bits_to_label (c_lbl_name cfg) ls)) st =
            Some (RetLabel (bits_to_label (c_lbl_name cfg) (value_C r)), st') \<and>
          state_rel cfg m s' st') \<rbrace>"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  have pd16: "pd < 16" using pd op_state_relD(7)[OF op] by simp
  have exec: "\<exists>st'. exec_action (OpTaint monitor_pd (c_pd_name cfg pd) (bits_to_label (c_lbl_name cfg) ls)) st =
      Some (RetLabel (p_taint p \<union> bits_to_label (c_lbl_name cfg) ls), st') \<and> state_rel cfg m t st'"
    if t: "state_rel cfg m t (tainted (c_pd_name cfg pd) (bits_to_label (c_lbl_name cfg) ls) st)"
      and p: "m_pds st (c_pd_name cfg pd) = Some p" for t p
    using t
      exec_taint[OF base_state_rel_cut_inv[OF state_rel_base[OF rel]] state_rel_flow[OF rel] p pd_name_monitor[OF op pd]]
    by blast
  show ?thesis
    unfolding agentic_taint'_def
    supply raise_taint'_refines[OF rel pd pok, runs_to_vcg] reply'_spec[runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule mon_validD(1)[OF op_state_relD(1)[OF op]])
    using pd pd16 by (simp_all add: exec pds_C_heap_monitor_eq[OF pd16])
qed

text \<open>A request about a domain that does not exist changes nothing.\<close>

theorem agentic_taint'_no_such_domain:
  assumes mv: "mon_valid s m" and pd: "\<not> pd < pd_cnt s m"
  shows "agentic_taint' m pd ls \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> status_C r = AGENTIC_NO_SUCH_OBJECT \<and> value_C r = 0 \<rbrace>"
  unfolding agentic_taint'_def
  supply reply'_spec[runs_to_vcg]
  using mon_validD(1)[OF mv] pd by (runs_to_vcg) simp_all

end
