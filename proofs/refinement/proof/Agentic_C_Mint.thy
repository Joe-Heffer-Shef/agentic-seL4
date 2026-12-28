(*
 * agentic_mint and agentic_declassify do what the abstract model does when every platform call
 * succeeds and the holder has a slot left. The theory also covers the requests that they refuse.
 *)

theory Agentic_C_Mint
  imports Agentic_C_Revoke_Narrow
begin

section \<open>Marking a badge as used\<close>

definition c_mark_badge :: "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_mark_badge m ob b s = heap_agentic_object_C_update (\<lambda>h. h(obj_ptr m ob :=
    badge_used_C_update (\<lambda>a. Arrays.update a b 1) (h (obj_ptr m ob)))) s"

lemma c_mark_badge_frames [simp]:
  "mon_valid (c_mark_badge m ob b s) m = mon_valid s m"
  "pd_cnt (c_mark_badge m ob b s) m = pd_cnt s m"
  "obj_cnt (c_mark_badge m ob b s) m = obj_cnt s m"
  "heap_agentic_cap_C (c_mark_badge m ob b s) = heap_agentic_cap_C s"
  "phantom_machine_state_'' (c_mark_badge m ob b s) = phantom_machine_state_'' s"
  "taint_C (get_c_pd (c_mark_badge m ob b s) m q) = taint_C (get_c_pd s m q)"
  "slots_C (get_c_pd (c_mark_badge m ob b s) m q) = slots_C (get_c_pd s m q)"
  "suspensions_C (get_c_pd (c_mark_badge m ob b s) m q) = suspensions_C (get_c_pd s m q)"
  "failed_C (get_c_pd (c_mark_badge m ob b s) m q) = failed_C (get_c_pd s m q)"
  "kind_C (get_c_obj (c_mark_badge m ob b s) m x) = kind_C (get_c_obj s m x)"
  "label_C (get_c_obj (c_mark_badge m ob b s) m x) = label_C (get_c_obj s m x)"
  "clearance_C (get_c_obj (c_mark_badge m ob b s) m x) = clearance_C (get_c_obj s m x)"
  "server_C (get_c_obj (c_mark_badge m ob b s) m x) = server_C (get_c_obj s m x)"
  "mapped_C (get_c_obj (c_mark_badge m ob b s) m x) = mapped_C (get_c_obj s m x)"
  "badge_first_C (get_c_obj (c_mark_badge m ob b s) m x) = badge_first_C (get_c_obj s m x)"
  "badge_last_C (get_c_obj (c_mark_badge m ob b s) m x) = badge_last_C (get_c_obj s m x)"
  by (simp_all add: c_mark_badge_def)

lemma mark_badge_refines:
  assumes rel: "op_state_rel cfg m D P s st" and ob: "ob < obj_cnt s m" and b: "1 \<le> b" "b \<le> 255"
  shows "op_state_rel cfg m D P (c_mark_badge m ob b s) (use_badge (c_obj_name cfg ob) b st)"
proof -
  let ?t = "c_mark_badge m ob b s"
  obtain ao where ao: "m_objects st (c_obj_name cfg ob) = Some ao"
    "obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) ob (get_c_obj s m ob) ao"
    by (rule op_state_rel_obj[OF rel ob])
  let ?ao = "ao\<lparr>o_badges := insert b (o_badges ao)\<rparr>"
  have eq: "use_badge (c_obj_name cfg ob) b st = st\<lparr>m_objects := (m_objects st)(c_obj_name cfg ob \<mapsto> ?ao)\<rparr>"
    using ao(1) by (simp add: use_badge_def)
  have used: "badge_used_C (get_c_obj ?t m ob).[x] = (if x = b then 1 else badge_used_C (get_c_obj s m ob).[x])"
    if "x \<le> 255" for x
    using that b by (simp add: c_mark_badge_def)
  have kernel: "kernel_rel P m ?t"
    using op_state_relD(2)[OF rel] c_memory_rights_cong[of ?t s m]
    by (simp add: kernel_rel_def Let_def)
  have obj: "obj_rel cfg (phantom_machine_state_'' ?t) (pd_cnt s m) ob (get_c_obj ?t m ob) ?ao"
    using ao(2) b used unfolding obj_rel_def by auto
  show ?thesis
    unfolding eq
    by (rule op_state_rel_object[OF rel ob _ _ _ _ _ _ _ _ _ _ _ _ _ _ kernel obj])
      (use op_state_relD(1,8)[OF rel] ob obj_ptr_eq_iff[of _ ob m] in \<open>auto simp: c_mark_badge_def\<close>)
qed

section \<open>Issuing a capability\<close>

definition c_issue :: "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow>
    lifted_globals \<Rightarrow> lifted_globals" where
  "c_issue m pd ob rs badge s = (let sl = slots_C (get_c_pd s m pd) + 1 in
    heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := agentic_cap_C 1 ob rs rs badge))
      (dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (slots_C_update (\<lambda>_. sl)))
        (s\<lparr>phantom_machine_state_'' := plat_do_install pd sl ob rs badge (phantom_machine_state_'' s)\<rparr>)))"

lemma c_issue_frames [simp]:
  "mon_valid (c_issue m pd ob rs badge s) m = mon_valid s m"
  "pd_cnt (c_issue m pd ob rs badge s) m = pd_cnt s m"
  "obj_cnt (c_issue m pd ob rs badge s) m = obj_cnt s m"
  "heap_agentic_object_C (c_issue m pd ob rs badge s) = heap_agentic_object_C s"
  "plat_ok (phantom_machine_state_'' (c_issue m pd ob rs badge s)) = plat_ok (phantom_machine_state_'' s)"
  "taint_C (get_c_pd (c_issue m pd ob rs badge s) m q) = taint_C (get_c_pd s m q)"
  "suspensions_C (get_c_pd (c_issue m pd ob rs badge s) m q) = suspensions_C (get_c_pd s m q)"
  "failed_C (get_c_pd (c_issue m pd ob rs badge s) m q) = failed_C (get_c_pd s m q)"
  by (simp_all add: c_issue_def Let_def)

lemma issue'_done:
  assumes mv: "mon_valid s m" and pd: "pd < 16" and room: "slots_C (get_c_pd s m pd) < 64"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "issue' m pd ob rs badge \<bullet> s \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and>
      value_C r = UCAST(32 \<rightarrow> 64) (slots_C (get_c_pd s m pd) + 1) \<and> s' = c_issue m pd ob rs badge s \<rbrace>"
proof -
  have cc: "live_C_update (\<lambda>_. 1) (object_C_update (\<lambda>_. ob) (rights_C_update (\<lambda>_. rs)
      (issued_C_update (\<lambda>_. rs) (badge_C_update (\<lambda>_. badge) c)))) = agentic_cap_C 1 ob rs rs badge" for c
    by (cases c) simp
  show ?thesis
    by (rule runs_to_weaken[OF issue'_ok[OF assms]])
      (auto simp: Let_def cc c_issue_def split: exception_or_result_splits)
qed

text \<open>
  The new capability has the largest identifier and the largest slot of its holder. Its badge must
  be new for the object, and the object must not be memory, so no mapping changes.
\<close>

lemma issue_refines:
  assumes rel: "op_state_rel cfg m D P s st" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and kind: "to_kind (kind_C (get_c_obj s m ob)) \<notin> {Buffer, Store}"
    and room: "slots_C (get_c_pd s m pd) < 64" and rs: "valid_rights_word rs"
    and badge: "badge \<noteq> 0" "badge \<le> 255"
    and fresh: "\<And>cid c. m_caps st cid = Some c \<Longrightarrow> c_obj c = c_obj_name cfg ob \<Longrightarrow> c_badge c \<noteq> Some (unat badge)"
    and orig: "m_originals st (c_obj_name cfg ob) = Some orig"
  shows "op_state_rel cfg m D P (c_issue m pd ob rs badge s)
    (snd (new_cap (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs) (Some (unat badge)) orig st))"
    (is "op_state_rel cfg m D P ?t ?st")
proof -
  let ?n = "slots_C (get_c_pd s m pd)" and ?pd = "c_pd_name cfg pd" and ?ob = "c_obj_name cfg ob"
  let ?sl = "?n + 1" and ?cc = "agentic_cap_C 1 ob rs rs badge" and ?cid = "m_next_id st"
  note r = op_state_relD[OF rel]
  have pd16: "pd < 16" using pd r(7) by simp
  have n64: "?n \<le> 64" using room by simp
  have usl: "unat ?sl = Suc (unat ?n)" by (rule unat_Suc_32[OF n64])
  have sl: "1 \<le> ?sl" "?sl < 65" "?n < ?sl" "k \<le> ?sl \<longleftrightarrow> k \<le> ?n \<or> k = ?sl" for k
    using room usl by (auto simp: word_nat le_Suc_eq)
  obtain ap where ap: "m_pds st ?pd = Some ap" "pd_rel cfg (phantom_machine_state_'' s) (pd \<in> D) pd (get_c_pd s m pd) ap"
    by (rule op_state_rel_pd[OF rel pd])
  have slots_ap: "p_slots ap = unat ?n" using ap(2) unfolding pd_rel_def by simp
  let ?c = "\<lparr>c_id = ?cid, c_slot = unat ?sl, c_holder = ?pd, c_obj = ?ob, c_rights = bits_to_rights rs,
    c_issued = bits_to_rights rs, c_badge = Some (unat badge), c_parent = Some orig\<rparr>"
  have st: "?st = st\<lparr>m_caps := (m_caps st)(?cid \<mapsto> ?c), m_next_id := Suc ?cid,
      m_pds := (m_pds st)(?pd \<mapsto> ap\<lparr>p_slots := unat ?sl\<rparr>)\<rparr>"
    using ap(1) slots_ap usl by (simp add: new_cap_def use_slot_def next_slot_def Let_def)
  have mon: "mon_valid ?t m" "pd_cnt ?t m = pd_cnt s m" "obj_cnt ?t m = obj_cnt s m"
    "heap_agentic_object_C ?t = heap_agentic_object_C s" using r(1) by simp_all
  have slots: "slots_C (get_c_pd ?t m q) = (if q = pd then ?sl else slots_C (get_c_pd s m q))" if "q < pd_cnt s m" for q
    using pd_ptr_eq_iff[of q pd m] that pd16 r(7) by (simp add: c_issue_def Let_def)
  have plat: "plat_running (phantom_machine_state_'' ?t) = plat_running (phantom_machine_state_'' s)"
    "plat_contents (phantom_machine_state_'' ?t) = plat_contents (phantom_machine_state_'' s)"
    "plat_queue (phantom_machine_state_'' ?t) = plat_queue (phantom_machine_state_'' s)"
    "plat_inflight (phantom_machine_state_'' ?t) = plat_inflight (phantom_machine_state_'' s)"
    "plat_access (phantom_machine_state_'' ?t) = plat_access (phantom_machine_state_'' s)"
    by (simp_all add: c_issue_def Let_def plat_do_install_def plat_set_cap_def)
  have pcaps: "plat_caps (phantom_machine_state_'' ?t) q k =
      (if q = pd \<and> k = ?sl then Some (ob, rs, badge) else plat_caps (phantom_machine_state_'' s) q k)" for q k
    by (simp add: c_issue_def Let_def plat_do_install_def plat_set_cap_def)
  have new_slot: "get_c_cap ?t m pd ?sl = ?cc" by (simp add: c_issue_def Let_def)
  have slot: "get_c_cap ?t m q k = get_c_cap s m q k" if q: "q < pd_cnt s m" and k: "k \<le> slots_C (get_c_pd s m q)" for q k
  proof -
    have "\<not> (q = pd \<and> k = ?sl)" using k sl(3) by auto
    then show ?thesis
      using cap_ptr_eq_iff[OF slot_facts(1)[OF rel that] pd16 slot_facts(2)[OF rel that] sl(2), of m]
      by (auto simp: c_issue_def Let_def)
  qed
  have rights: "c_memory_rights ?t m q x = c_memory_rights s m q x" if q: "q < pd_cnt s m" and x: "x \<noteq> ob" for q x
  proof -
    have old: "c_memory_rights_upto ?t m q x (unat (slots_C (get_c_pd s m q))) =
        c_memory_rights_upto s m q x (unat (slots_C (get_c_pd s m q)))"
      by (rule c_memory_rights_upto_cong) (simp only: slot[OF q index_slot(3)] Let_def simp_thms)
    show ?thesis
    proof (cases "q = pd")
      case True
      have last: "(of_nat (Suc (unat ?n)) :: 32 word) = ?sl" unfolding usl[symmetric] by simp
      have "c_memory_rights ?t m pd x = c_memory_rights_upto ?t m pd x (Suc (unat ?n))"
        unfolding c_memory_rights_def slots[OF pd] by (simp only: usl if_True simp_thms)
      also have "\<dots> = c_memory_rights_upto ?t m pd x (unat ?n)"
        unfolding c_memory_rights_upto.simps last new_slot using x by simp
      finally show ?thesis using old True by (simp add: c_memory_rights_def)
    next
      case False
      then show ?thesis using old by (simp add: c_memory_rights_def slots[OF q])
    qed
  qed
  have kernel: "kernel_rel P m ?t"
    unfolding kernel_rel_def Let_def mon plat
  proof (intro conjI allI impI, goal_cases)
    case (1 q k)
    then have q: "q < pd_cnt s m" "1 \<le> k" "k \<le> slots_C (get_c_pd ?t m q)" by simp_all
    show ?case
    proof (cases "q = pd \<and> k = ?sl")
      case True
      then show ?thesis using new_slot by (simp add: pcaps)
    next
      case False
      then have k: "k \<le> slots_C (get_c_pd s m q)" using q(3) sl(4) by (auto simp: slots[OF q(1)] split: if_splits)
      have "plat_caps (phantom_machine_state_'' s) q k = (let cc = get_c_cap s m q k in
          if live_C cc \<noteq> 0 then Some (object_C cc, rights_C cc, badge_C cc) else None)"
        using r(2) q(1,2) k unfolding kernel_rel_def Let_def by blast
      then show ?thesis unfolding slot[OF q(1) k] pcaps if_not_P[OF False] by (simp add: Let_def)
    qed
  next
    case (2 x q)
    then show ?case using r(2) unfolding kernel_rel_def Let_def by blast
  next
    case (3 x q)
    then have x: "x < obj_cnt s m" "q < pd_cnt s m" "to_kind (kind_C (get_c_obj s m x)) = Buffer"
        "q \<noteq> server_C (get_c_obj s m x)" "(q, x) \<notin> P" by simp_all
    have "x \<noteq> ob" using x(3) kind by auto
    then show ?case using r(2) x rights[OF x(2)] unfolding kernel_rel_def Let_def by simp
  qed
  have named: "c_id c = i \<and> i < ?cid" if "m_caps st i = Some c" for i c
    using r(4) that unfolding caps_named_def by blast
  have below: "c_slot c < unat ?sl" if c: "m_caps st i = Some c" "c_holder c = ?pd" for i c
  proof -
    have "c_holder c \<noteq> monitor_pd" using c(2) pd_name_monitor[OF rel pd] by simp
    then obtain q k where "cap_matches cfg st q k (get_c_cap s m q k) c"
      using op_state_rel_cap_slot[OF rel c(1)] by blast
    then have k: "c_slot c = unat k" unfolding cap_matches_def by simp
    show ?thesis using cap_at_slot(2)[OF rel pd c k] unfolding k usl by (simp add: word_le_nat_alt)
  qed
  have cases: "(i = ?cid \<and> c = ?c) \<or> (i < ?cid \<and> m_caps st i = Some c)" if "m_caps ?st i = Some c" for i c
    using that named unfolding st by (auto split: if_splits)
  have kept: "m_caps ?st i = Some c" if "m_caps st i = Some c" for i c
    using named[OF that] that unfolding st by simp
  have names: "caps_named ?st" "badge_owner ?st" "slot_order ?st"
  proof -
    show "caps_named ?st"
      unfolding caps_named_def using cases named by (fastforce simp: st)
    show "badge_owner ?st"
      unfolding badge_owner_def
    proof (intro allI impI, elim conjE)
      fix i c j d b
      assume c: "m_caps ?st i = Some c" "m_caps ?st j = Some d" "c_obj c = c_obj d" "c_badge c = Some b" "c_badge d = Some b"
      show "i = j"
        using cases[OF c(1)] cases[OF c(2)]
      proof (elim disjE conjE)
        assume "d = ?c" "m_caps st i = Some c"
        then show ?thesis using fresh[of i c] c(3-5) by simp
      next
        assume "c = ?c" "m_caps st j = Some d"
        then show ?thesis using fresh[of j d] c(3-5) by simp
      next
        assume "m_caps st i = Some c" "m_caps st j = Some d"
        then show ?thesis using r(5) c(3-5) unfolding badge_owner_def by blast
      qed simp
    qed
    show "slot_order ?st"
      unfolding slot_order_def
    proof (intro allI impI, elim conjE)
      fix i c j d
      assume c: "m_caps ?st i = Some c" "m_caps ?st j = Some d" "c_holder c = c_holder d" "c_holder c \<noteq> monitor_pd"
      show "i < j \<longleftrightarrow> c_slot c < c_slot d"
        using cases[OF c(1)] cases[OF c(2)] c(3,4) below[of i c] below[of j d] r(6)
        unfolding slot_order_def by (elim disjE) (auto dest: less_asym)
    qed
  qed
  have matches: "cap_matches cfg ?st = cap_matches cfg st" unfolding st by (intro ext) (simp add: cap_matches_def)
  have new: "cap_matches cfg st pd ?sl ?cc ?c" using badge(1) orig by (simp add: cap_matches_def)
  have new_cap: "m_caps ?st ?cid = Some ?c" unfolding st by simp
  show ?thesis
    unfolding op_state_rel_def mon matches
  proof (intro conjI)
    show "mon_valid ?t m" "kernel_rel P m ?t" "c_cfg_ok cfg" by (fact mon(1) kernel r(3))+
    show "caps_named ?st" "badge_owner ?st" "slot_order ?st" by (fact names)+
    show "pd_cnt s m \<le> 16" "obj_cnt s m \<le> 32" by (fact r(7,8))+
    show "dom (m_pds ?st) = insert monitor_pd (c_pd_name cfg ` {pd. pd < pd_cnt s m})" unfolding st using r(9) pd by auto
    show "dom (m_objects ?st) = c_obj_name cfg ` {ob. ob < obj_cnt s m}" unfolding st using r(10) by simp
    show "\<forall>q < pd_cnt s m. \<exists>ap. m_pds ?st (c_pd_name cfg q) = Some ap \<and>
        pd_rel cfg (phantom_machine_state_'' ?t) (q \<in> D) q (get_c_pd ?t m q) ap"
    proof (intro allI impI)
      fix q assume q: "q < pd_cnt s m"
      show "\<exists>ap. m_pds ?st (c_pd_name cfg q) = Some ap \<and>
          pd_rel cfg (phantom_machine_state_'' ?t) (q \<in> D) q (get_c_pd ?t m q) ap"
      proof (cases "q = pd")
        case True
        have "?sl \<le> 64" using room usl by (simp add: word_nat)
        then show ?thesis using ap(2) unfolding True st pd_rel_def slots[OF pd] plat by simp
      next
        case False
        obtain aq where "m_pds st (c_pd_name cfg q) = Some aq"
          "pd_rel cfg (phantom_machine_state_'' s) (q \<in> D) q (get_c_pd s m q) aq" by (rule op_state_rel_pd[OF rel q])
        then show ?thesis using False pd_name_eq[OF rel q pd] unfolding st pd_rel_def slots[OF q] plat by simp
      qed
    qed
    show "\<forall>x < obj_cnt s m. \<exists>ao. m_objects ?st (c_obj_name cfg x) = Some ao \<and>
        obj_rel cfg (phantom_machine_state_'' ?t) (pd_cnt s m) x (get_c_obj s m x) ao"
    proof (intro allI impI)
      fix x assume "x < obj_cnt s m"
      then obtain ax where "m_objects st (c_obj_name cfg x) = Some ax"
        "obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) x (get_c_obj s m x) ax" by (rule op_state_rel_obj[OF rel])
      then show "\<exists>ao. m_objects ?st (c_obj_name cfg x) = Some ao \<and>
          obj_rel cfg (phantom_machine_state_'' ?t) (pd_cnt s m) x (get_c_obj s m x) ao"
        unfolding st obj_rel_def plat by simp
    qed
    show "\<forall>q < pd_cnt s m. \<forall>k. 1 \<le> k \<and> k \<le> slots_C (get_c_pd ?t m q) \<longrightarrow>
      (let cc = get_c_cap ?t m q k in
       object_C cc < obj_cnt s m \<and> valid_rights_word (rights_C cc) \<and> valid_rights_word (issued_C cc) \<and>
       badge_C cc \<le> 255 \<and>
       (live_C cc \<noteq> 0 \<longrightarrow>
         ((badge_C cc = 0) \<longleftrightarrow> to_kind (kind_C (get_c_obj s m (object_C cc))) \<in> {Buffer, Store}) \<and>
         (\<exists>i ac. m_caps ?st i = Some ac \<and> cap_matches cfg st q k cc ac)))"
    proof (intro allI impI, elim conjE)
      fix q k assume a: "q < pd_cnt s m" "1 \<le> k" "k \<le> slots_C (get_c_pd ?t m q)"
      show "let cc = get_c_cap ?t m q k in
         object_C cc < obj_cnt s m \<and> valid_rights_word (rights_C cc) \<and> valid_rights_word (issued_C cc) \<and>
         badge_C cc \<le> 255 \<and>
         (live_C cc \<noteq> 0 \<longrightarrow>
           ((badge_C cc = 0) \<longleftrightarrow> to_kind (kind_C (get_c_obj s m (object_C cc))) \<in> {Buffer, Store}) \<and>
           (\<exists>i ac. m_caps ?st i = Some ac \<and> cap_matches cfg st q k cc ac))"
      proof (cases "q = pd \<and> k = ?sl")
        case True
        have e: "q = pd" "k = ?sl" using True by simp_all
        have ex: "\<exists>i ac. m_caps ?st i = Some ac \<and> cap_matches cfg st pd ?sl ?cc ac" using new_cap new by blast
        show ?thesis unfolding e new_slot Let_def using ob rs badge kind ex by simp
      next
        case False
        then have k: "k \<le> slots_C (get_c_pd s m q)" using a(3) sl(4)[of k] by (auto simp: slots[OF a(1)] split: if_splits)
        note c = op_state_rel_capD[OF rel a(1,2) k]
        have ex: "\<exists>i ac. m_caps ?st i = Some ac \<and> cap_matches cfg st q k (get_c_cap s m q k) ac"
          if "live_C (get_c_cap s m q k) \<noteq> 0" using c(5) that kept by blast
        show ?thesis unfolding slot[OF a(1) k] Let_def using c ex by simp
      qed
    qed
    show "\<forall>i d. m_caps ?st i = Some d \<and> c_holder d \<noteq> monitor_pd \<longrightarrow>
      (\<exists>q < pd_cnt s m. \<exists>k. 1 \<le> k \<and> k \<le> slots_C (get_c_pd ?t m q) \<and>
        live_C (get_c_cap ?t m q k) \<noteq> 0 \<and> cap_matches cfg st q k (get_c_cap ?t m q k) d)"
    proof (intro allI impI, elim conjE)
      fix i d assume d: "m_caps ?st i = Some d" and h: "c_holder d \<noteq> monitor_pd"
      from cases[OF d] show "\<exists>q < pd_cnt s m. \<exists>k. 1 \<le> k \<and> k \<le> slots_C (get_c_pd ?t m q) \<and>
          live_C (get_c_cap ?t m q k) \<noteq> 0 \<and> cap_matches cfg st q k (get_c_cap ?t m q k) d"
      proof (elim disjE conjE)
        assume "d = ?c"
        then have "?sl \<le> slots_C (get_c_pd ?t m pd)" "live_C (get_c_cap ?t m pd ?sl) \<noteq> 0"
          "cap_matches cfg st pd ?sl (get_c_cap ?t m pd ?sl) d" using new unfolding new_slot slots[OF pd] by simp_all
        then show ?thesis using pd sl(1) by blast
      next
        assume "m_caps st i = Some d"
        then obtain q k where q: "q < pd_cnt s m" "1 \<le> k" "k \<le> slots_C (get_c_pd s m q)"
          "live_C (get_c_cap s m q k) \<noteq> 0" "cap_matches cfg st q k (get_c_cap s m q k) d"
          using op_state_rel_cap_slot[OF rel _ h] by blast
        have "k \<le> slots_C (get_c_pd ?t m q)" using q(3) sl(4)[of k] by (auto simp: slots[OF q(1)])
        then show ?thesis using q unfolding slot[OF q(1,3), symmetric] by blast
      qed
    qed
  qed
qed

section \<open>What the model does\<close>

text \<open>The state after the model has marked a badge as used, and after it has also issued.\<close>

definition issued_as :: "pd_id \<Rightarrow> obj_id \<Rightarrow> right set \<Rightarrow> badge \<Rightarrow> cap_id \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "issued_as h x rs b orig st = snd (new_cap h x rs (Some b) orig (use_badge x b st))"

lemma issued_as_fields:
  assumes "m_objects st x = Some ob" "m_pds st h = Some p"
  shows "m_caps (issued_as h x rs b orig st) = (m_caps st)(m_next_id st \<mapsto>
      \<lparr>c_id = m_next_id st, c_slot = Suc (p_slots p), c_holder = h, c_obj = x, c_rights = rs, c_issued = rs,
        c_badge = Some b, c_parent = Some orig\<rparr>)"
    and "m_next_id (issued_as h x rs b orig st) = Suc (m_next_id st)"
    and "m_objects (issued_as h x rs b orig st) =
      (m_objects st)(x \<mapsto> ob\<lparr>o_badges := insert b (o_badges ob)\<rparr>)"
    and "m_pds (issued_as h x rs b orig st) = (m_pds st)(h \<mapsto> p\<lparr>p_slots := Suc (p_slots p)\<rparr>)"
  using assms by (simp_all add: issued_as_def new_cap_def use_badge_def use_slot_def next_slot_def Let_def)

lemma use_badge_fields [simp]:
  "m_caps (use_badge x b st) = m_caps st" "m_next_id (use_badge x b st) = m_next_id st"
  "m_pds (use_badge x b st) = m_pds st" "m_originals (use_badge x b st) = m_originals st"
  by (simp_all add: use_badge_def split: option.split)

lemma badge_free_iff: "m_objects st x = Some ob \<Longrightarrow> badge_free st x b \<longleftrightarrow> b \<notin> o_badges ob"
  by (simp add: badge_free_def)

lemma leave_servers_cong: "lost_buffer s t = lost_buffer s' t \<Longrightarrow> leave_servers s t = leave_servers s' t"
  unfolding leave_servers_def cut_off_def by (simp only:)

lemma badge_queue:
  assumes ob: "m_objects st x = Some ob" and q: "queue_has_write st"
  shows "queue_has_write (use_badge x b st)"
proof -
  have right: "has_badge_right (use_badge x b st) = has_badge_right st" by (rule has_badge_cong) simp_all
  have "\<exists>ob'. m_objects st y = Some ob' \<and> o_queue ob' = o_queue ob''" if "m_objects (use_badge x b st) y = Some ob''" for y ob''
    using that ob by (auto simp: use_badge_def split: if_splits)
  then show ?thesis using q unfolding queue_has_write_def right by metis
qed

context
  fixes st :: monitor_state and h :: pd_id and x :: obj_id and rs :: "right set" and b :: badge and orig :: cap_id
    and ob p
  assumes named: "caps_named st" and ob: "m_objects st x = Some ob" "o_kind ob \<noteq> Buffer" and p: "m_pds st h = Some p"
begin

private abbreviation "new \<equiv> issued_as h x rs b orig st"
private lemmas new = issued_as_fields[OF ob(1) p, of rs b orig]

lemma issued_bounded: "bounded new"
  using caps_namedD(2)[OF named] by (auto simp: bounded_def new less_Suc_eq)

lemma issued_kept: "m_caps st cid = Some c \<Longrightarrow> m_caps new cid = Some c"
  using caps_namedD(2)[OF named] by (auto simp: bounded_def new)

lemma issued_keeps_servers: "leave_servers st new = new"
proof (rule lost_buffer_none)
  fix pd srv
  show "\<not> lost_buffer st new pd srv"
    unfolding lost_buffer_def set_live_caps[OF caps_namedD(2)[OF named]] has_rw_cap_iff[OF issued_bounded] Bex_def
    using issued_kept by blast
qed

text \<open>What a later taint cuts off does not depend on whether we count from before or after issuing.\<close>

lemma issued_same_loss: "leave_servers st t = leave_servers new t"
proof (rule leave_servers_cong, intro ext)
  fix pd srv
  have obj: "(case m_objects new y of None \<Rightarrow> False | Some obj \<Rightarrow> o_kind obj = Buffer \<and> o_server obj = Some srv) \<longleftrightarrow>
      (case m_objects st y of None \<Rightarrow> False | Some obj \<Rightarrow> o_kind obj = Buffer \<and> o_server obj = Some srv)" for y
    using ob by (simp add: new)
  have caps: "(\<exists>cid. m_caps new cid = Some c) \<longleftrightarrow> (\<exists>cid. m_caps st cid = Some c) \<or> m_caps new (m_next_id st) = Some c" for c
  proof -
    have "m_caps st cid = Some c \<or> cid = m_next_id st" if "m_caps new cid = Some c" for cid
      using that by (auto simp: new split: if_splits)
    then show ?thesis using issued_kept by blast
  qed
  have none: "\<not> (case m_objects st x of None \<Rightarrow> False | Some obj \<Rightarrow> o_kind obj = Buffer \<and> o_server obj = Some srv)"
    using ob by simp
  show "lost_buffer st t pd srv = lost_buffer new t pd srv"
    unfolding lost_buffer_def set_live_caps[OF caps_namedD(2)[OF named]] set_live_caps[OF issued_bounded] Bex_def obj caps
    using none by (auto simp: new)
qed

lemma issued_queue: "queue_has_write st \<Longrightarrow> queue_has_write new"
proof -
  assume q: "queue_has_write st"
  have right: "has_badge_right new y b' r" if "has_badge_right st y b' r" for y b' r
    using that issued_kept unfolding has_badge_right_iff[OF caps_namedD(2)[OF named]] has_badge_right_iff[OF issued_bounded]
    by blast
  have "\<exists>ob'. m_objects st y = Some ob' \<and> o_queue ob' = o_queue ob''" if "m_objects new y = Some ob''" for y ob''
    using that ob by (auto simp: new split: if_splits)
  then show ?thesis using q right unfolding queue_has_write_def by metis
qed

lemma exec_declassify:
  assumes "h \<noteq> monitor_pd" "m_originals st x = Some orig" "o_kind ob = Sanitiser" "b \<noteq> 0" "b \<notin> o_badges ob"
    and "has_selected st h ob (Some b)" "rs = {Call}"
  shows "exec_action (OpDeclassify monitor_pd h x b) st = Some (RetCap (m_next_id st), new)"
  using assms ob p
  by (intro exec_via[OF _ issued_keeps_servers])
    (simp add: exec_raw_def ensure_pd_def badge_free_iff issued_as_def Let_def case_prod_beta)

lemma exec_declassify_denied:
  assumes "h \<noteq> monitor_pd" "m_originals st x = Some orig" "o_kind ob = Sanitiser" "b \<noteq> 0" "b \<notin> o_badges ob"
    and "\<not> has_selected st h ob (Some b)"
  shows "exec_action (OpDeclassify monitor_pd h x b) st = Some (RetDenied, use_badge x b st)"
  using assms ob p
  by (intro exec_via[OF _ leave_same_caps]) (simp_all add: exec_raw_def ensure_pd_def badge_free_iff Let_def case_prod_beta)

lemma exec_mint:
  assumes "h \<noteq> monitor_pd" "m_originals st x = Some orig" "o_kind ob = Tool" "b \<noteq> 0" "b \<notin> o_badges ob" "rs \<noteq> {}"
    and "has_selected st h ob (Some b)" and "Write \<in> rs \<or> Call \<in> rs \<Longrightarrow> admits ob (p_taint p)"
  shows "exec_action (OpMint monitor_pd h x rs b) st =
    Some (RetCap (m_next_id st), if Call \<in> rs then tainted h (o_label ob) new else new)"
proof -
  have adm: "Write \<in> rs \<or> Call \<in> rs \<longrightarrow> admits ob (p_taint p)" using assms(8) by blast
  have "exec_raw (OpMint monitor_pd h x rs b) st =
      Some (RetCap (m_next_id st), if Call \<in> rs then do_taint h (o_label ob) new else new)"
    using assms(1-7) adm ob p
    by (auto simp: exec_raw_def ensure_pd_def badge_free_iff issued_as_def Let_def case_prod_beta)
  then show ?thesis
    using issued_keeps_servers issued_same_loss[of "do_taint h (o_label ob) new"]
    by (cases "Call \<in> rs") (simp_all add: exec_action_def tainted_def)
qed

lemma exec_mint_denied:
  assumes "h \<noteq> monitor_pd" "m_originals st x = Some orig" "o_kind ob = Tool" "b \<noteq> 0" "b \<notin> o_badges ob" "rs \<noteq> {}"
    and "\<not> has_selected st h ob (Some b) \<or> (Write \<in> rs \<or> Call \<in> rs) \<and> \<not> admits ob (p_taint p)"
  shows "exec_action (OpMint monitor_pd h x rs b) st = Some (RetDenied, use_badge x b st)"
  using assms ob p
  by (intro exec_via[OF _ leave_same_caps]) (simp_all add: exec_raw_def ensure_pd_def badge_free_iff Let_def)

end

text \<open>A taint keeps the holder, the slot, the object and the badge of every capability.\<close>

lemma tainted_cap:
  assumes s: "cut_inv s" "inv_flow_admissible s" "m_pds s pd = Some p" "pd \<noteq> monitor_pd"
    and c: "m_caps s cid = Some c"
  shows "\<exists>c'. m_caps (tainted pd l s) cid = Some c' \<and> c_holder c' = c_holder c \<and> c_slot c' = c_slot c \<and>
    c_obj c' = c_obj c \<and> c_badge c' = c_badge c \<and> c_rights c' \<subseteq> c_rights c"
  using c by (auto simp: tainted_def leave_caps do_taint_cut_caps[OF s] cut_caps_cap raise_def cut_client_def split: if_splits)

section \<open>The two states after a badge is used and after a capability is issued\<close>

lemma use_badge_reaches:
  assumes rel: "state_rel cfg m s st" and ob: "ob < obj_cnt s m" and b: "1 \<le> b" "b \<le> 255"
  shows "state_rel cfg m (c_mark_badge m ob b s) (use_badge (c_obj_name cfg ob) b st)"
proof -
  note base = state_rel_base[OF rel]
  note op = base_state_rel_op[OF base]
  obtain ao where ao: "m_objects st (c_obj_name cfg ob) = Some ao"
    "obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) ob (get_c_obj s m ob) ao"
    by (rule op_state_rel_obj[OF op ob])
  have "core_inv (use_badge (c_obj_name cfg ob) b st)"
    by (rule reshape_core[OF state_rel_core_inv[OF rel] use_badge_reshape[OF ao(1)]])
  moreover have "queue_has_write (use_badge (c_obj_name cfg ob) b st)"
    by (rule badge_queue[OF ao(1) base_state_rel_parts(4)[OF base]])
  ultimately show ?thesis
    using mark_badge_refines[OF op ob b] unfolding state_rel_def core_inv_def by (blast intro: base_state_relI)
qed

lemma issue_reaches:
  assumes rel: "state_rel cfg m s st" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and b: "1 \<le> b" "b \<le> 255" and rs: "valid_rights_word rs"
    and kind: "to_kind (kind_C (get_c_obj s m ob)) \<notin> {Buffer, Store}"
    and room: "slots_C (get_c_pd s m pd) < 64"
    and ao: "m_objects st (c_obj_name cfg ob) = Some ao" "b \<notin> o_badges ao"
    and orig: "m_originals st (c_obj_name cfg ob) = Some orig"
    and p: "m_pds st (c_pd_name cfg pd) = Some p"
    and adm: "Write \<in> bits_to_rights rs \<or> Call \<in> bits_to_rights rs \<Longrightarrow> admits ao (p_taint p)"
  shows "state_rel cfg m (c_issue m pd ob rs (of_nat b) (c_mark_badge m ob b s))
    (issued_as (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs) b orig st)"
proof -
  note base = state_rel_base[OF rel]
  note op = base_state_rel_op[OF base]
  have core: "core_inv st" by (rule state_rel_core_inv[OF rel])
  have k: "o_kind ao \<noteq> Buffer"
  proof -
    obtain ao' where "m_objects st (c_obj_name cfg ob) = Some ao'"
      "obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) ob (get_c_obj s m ob) ao'" by (rule op_state_rel_obj[OF op ob])
    then show ?thesis using ao(1) kind unfolding obj_rel_def by simp
  qed
  have h: "c_pd_name cfg pd \<noteq> monitor_pd" by (rule pd_name_monitor[OF op pd])
  have free: "badge_free st (c_obj_name cfg ob) b" using ao by (simp add: badge_free_iff)
  have w: "unat (of_nat b :: 32 word) = b" using b(2) by (simp add: unat_of_nat)
  have wb: "(of_nat b :: 32 word) \<noteq> 0" "(of_nat b :: 32 word) \<le> 255" using w b by (auto simp: word_le_nat_alt)
  have op1: "op_state_rel cfg m {} {} (c_mark_badge m ob b s) (use_badge (c_obj_name cfg ob) b st)"
    by (rule mark_badge_refines[OF op ob b])
  have op2: "op_state_rel cfg m {} {} (c_issue m pd ob rs (of_nat b) (c_mark_badge m ob b s))
      (issued_as (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs) b orig st)"
    unfolding issued_as_def
    by (rule issue_refines[OF op1 _ _ _ _ rs wb, unfolded w])
      (use pd ob kind room orig badge_unused[OF core free] in simp_all)
  have "core_inv (issued_as (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs) b orig st)"
    unfolding issued_as_def
    by (rule badge_issue_core(2)[OF core h ao(1) k orig free]) (use p adm in \<open>auto simp: ensure_pd_def\<close>)
  moreover have "queue_has_write (issued_as (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs) b orig st)"
    by (rule issued_queue[OF op_state_relD(4)[OF op] ao(1) k p base_state_rel_parts(4)[OF base]])
  ultimately show ?thesis
    using op2 unfolding state_rel_def core_inv_def by (blast intro: base_state_relI)
qed

section \<open>What the C code reads\<close>

lemma kind_words:
  "to_kind k = Tool \<longleftrightarrow> k = AGENTIC_KIND_TOOL"
  "valid_kind_word k \<Longrightarrow> to_kind k = Sanitiser \<longleftrightarrow> k = AGENTIC_KIND_SANITISER"
  by (auto simp: to_kind_def valid_kind_word_def AGENTIC_KIND_BUFFER_def AGENTIC_KIND_STORE_def
      AGENTIC_KIND_TOOL_def AGENTIC_KIND_SANITISER_def split: if_splits)

lemma badge_word: "badge \<noteq> 0 \<Longrightarrow> badge \<le> 255 \<Longrightarrow>
    1 \<le> unat badge \<and> unat badge \<le> 255 \<and> UCAST(64 \<rightarrow> 32) badge = of_nat (unat (badge :: 64 word))"
  by (simp add: word_le_nat_alt Suc_le_eq unat_gt_0 ucast_nat_def)

text \<open>What the relation says about an existing object: its kind, its original and its used badges.\<close>

lemma object_known:
  assumes rel: "state_rel cfg m s st" and ob: "ob < obj_cnt s m"
  obtains ao orig where "m_objects st (c_obj_name cfg ob) = Some ao" "m_originals st (c_obj_name cfg ob) = Some orig"
    "o_kind ao = to_kind (kind_C (get_c_obj s m ob))" "valid_kind_word (kind_C (get_c_obj s m ob))"
    "o_label ao = bits_to_label (c_lbl_name cfg) (label_C (get_c_obj s m ob))"
    "\<And>b. 1 \<le> b \<Longrightarrow> b \<le> 255 \<Longrightarrow> b \<in> o_badges ao \<longleftrightarrow> badge_used_C (get_c_obj s m ob).[b] \<noteq> 0"
    "o_badges ao \<subseteq> {1..255}"
proof -
  obtain ao where ao: "m_objects st (c_obj_name cfg ob) = Some ao"
    "obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) ob (get_c_obj s m ob) ao"
    by (rule op_state_rel_obj[OF base_state_rel_op[OF state_rel_base[OF rel]] ob])
  obtain orig where "m_originals st (c_obj_name cfg ob) = Some orig"
    using wf_objD[OF core_wf[OF state_rel_core_inv[OF rel]] ao(1)] unfolding wf_obj_def by auto
  then show thesis using that ao unfolding obj_rel_def by blast
qed

lemma use_badge'_marks:
  assumes "mon_valid s m" "ob < 32" "badge \<noteq> 0" "badge \<le> 255" "badge_used_C (get_c_obj s m ob).[unat badge] = 0"
  shows "use_badge' (obj_ptr m ob) badge \<bullet> s \<lbrace> \<lambda>Res r t. r = sint AGENTIC_OK \<and> t = c_mark_badge m ob (unat badge) s \<rbrace>"
  by (rule runs_to_weaken[OF use_badge'_spec[OF assms(1,2)]])
    (use assms(3-5) in \<open>auto simp: c_mark_badge_def split: exception_or_result_splits\<close>)

text \<open>
  Does the holder have every buffer that a server uses for a badge? The C code goes through the
  objects, and the model through the live capabilities.
\<close>

definition c_lacks_buffer ::
  "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> bool" where
  "c_lacks_buffer s m pd srv b i \<equiv> let obc = get_c_obj s m i in
    server_C obc = srv \<and> badge_first_C obc \<noteq> 0 \<and> badge_first_C obc \<le> b \<and> b \<le> badge_last_C obc \<and>
    mapped_C obc.[unat pd] = 0"

definition c_has_buffer :: "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> bool" where
  "c_has_buffer s m pd srv b \<equiv> srv = 0xFFFFFFFF \<or> srv = pd \<or> (\<forall>i < obj_cnt s m. \<not> c_lacks_buffer s m pd srv b i)"

lemma mark_badge_same [simp]: "c_has_buffer (c_mark_badge m x n s) m = c_has_buffer s m"
  by (simp add: c_has_buffer_def c_lacks_buffer_def fun_eq_iff Let_def)

lemma has_buffer'_spec:
  assumes mv: "mon_valid s m" and pd: "pd < 16" and cnt: "obj_cnt s m \<le> 32"
  shows "has_buffer' m pd srv b \<bullet> s \<lbrace> \<lambda>Res r t. t = s \<and> r = (if c_has_buffer s m pd srv b then 1 else 0) \<rbrace>"
proof (cases "srv = 0xFFFFFFFF \<or> srv = pd")
  case True
  then show ?thesis unfolding has_buffer'_def c_has_buffer_def by runs_to_vcg auto
next
  case False
  let ?n = "obj_cnt s m" and ?bad = "c_lacks_buffer s m pd srv b"
  let ?I = "\<lambda>rv t. t = s \<and> (case rv of Result i \<Rightarrow> i \<le> ?n \<and> (\<forall>k < i. \<not> ?bad k)
    | Exn v \<Rightarrow> v = (0 :: 8 word) \<and> (\<exists>k < ?n. ?bad k))"
  have step: "i < 32" "i + 1 \<le> ?n" "k < i + 1 \<longleftrightarrow> k < i \<or> k = i" "unat ?n - unat (i + 1) < unat ?n - unat i"
    if "i < ?n" for i k
  proof -
    have u: "unat i < unat ?n" "unat ?n \<le> 32" using that cnt by (simp_all add: word_less_nat_alt word_le_nat_alt)
    then have s: "unat (i + 1) = Suc (unat i)" by (intro unat_Suc_32) (simp add: word_le_nat_alt)
    show "i < 32" "i + 1 \<le> ?n" "unat ?n - unat (i + 1) < unat ?n - unat i"
      using u by (simp_all add: word_less_nat_alt word_le_nat_alt s)
    show "k < i + 1 \<longleftrightarrow> k < i \<or> k = i" by (simp only: word_nat s less_Suc_eq)
  qed
  define v :: "8 word" where "v = (if c_has_buffer s m pd srv b then 1 else 0)"
  have yes: "v = 1" if "\<forall>k < ?n. \<not> ?bad k" using that unfolding v_def c_has_buffer_def by simp
  have no: "v = 0" if "\<exists>k < ?n. ?bad k" using that False unfolding v_def c_has_buffer_def by auto
  show ?thesis
    unfolding has_buffer'_def v_def[symmetric]
    apply runs_to_vcg
    subgoal using False by simp
    subgoal using False by simp
    subgoal using mon_validD(1)[OF mv] by simp
    apply (rule runs_to_whileLoop_exn'[where R="measure (\<lambda>(i, _). unat ?n - unat i)" and I="?I"])
    subgoal for i t
      apply clarsimp
      subgoal premises p
      proof -
        have i: "i < ?n" using p by blast
        have more: "\<forall>k < i + 1. \<not> ?bad k" if "\<not> ?bad i" using p that unfolding step(3)[OF i] by blast
        have hit: "\<exists>k < ?n. ?bad k" if "?bad i" using i that by blast
        note this_one = c_lacks_buffer_def[of s m pd srv b i, unfolded Let_def]
        show ?thesis
          apply runs_to_vcg
          using mon_validD(4)[OF mv step(1)[OF i]] step(1,2,4)[OF i] pd more hit
          apply (auto simp: this_one array_ptr_index_obj_ptr)
          done
      qed
      done
    subgoal for i t using yes by (auto simp: not_less)
    subgoal for i t using no by auto
    subgoal by (rule wf_measure)
    subgoal by simp
    done
qed

lemma has_buffer'_marked:
  assumes "mon_valid s m" "pd < 16" "obj_cnt s m \<le> 32"
  shows "has_buffer' m pd srv b \<bullet> (c_mark_badge m x n s)
    \<lbrace> \<lambda>Res r t. t = c_mark_badge m x n s \<and> r = (if c_has_buffer s m pd srv b then 1 else 0) \<rbrace>"
  using has_buffer'_spec[of "c_mark_badge m x n s" m pd srv b] assms by simp

lemma has_buffer_matches:
  assumes rel: "state_rel cfg m s st" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and ao: "m_objects st (c_obj_name cfg ob) = Some ao"
  shows "c_has_buffer s m pd (server_C (get_c_obj s m ob)) b \<longleftrightarrow> has_selected st (c_pd_name cfg pd) ao (Some (unat b))"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  let ?srv = "server_C (get_c_obj s m ob)" and ?h = "c_pd_name cfg pd"
  have inj: "inj_on (c_pd_name cfg) {pd. pd < 16}" using op_state_relD(3)[OF op] unfolding c_cfg_ok_def by simp
  have names: "c_pd_name cfg p = c_pd_name cfg q \<longleftrightarrow> p = q" if "p < pd_cnt s m" "q < pd_cnt s m" for p q
    using inj_onD[OF inj, of p q] that op_state_relD(7)[OF op] by auto
  have known: "\<exists>o1. m_objects st (c_obj_name cfg i) = Some o1 \<and> (server_C (get_c_obj s m i) = 0xFFFFFFFF \<or>
      server_C (get_c_obj s m i) < pd_cnt s m) \<and> o_server o1 = to_server (c_pd_name cfg) (server_C (get_c_obj s m i)) \<and>
      (badge_first_C (get_c_obj s m i) \<noteq> 0 \<longrightarrow> o_kind o1 = Buffer) \<and>
      o_selected_by o1 = badge_range (badge_first_C (get_c_obj s m i)) (badge_last_C (get_c_obj s m i)) \<and>
      (?h \<in> o_mapped o1 \<longleftrightarrow> mapped_C (get_c_obj s m i).[unat pd] \<noteq> 0)" if "i < obj_cnt s m" for i
    by (rule op_state_rel_obj[OF op that]) (use pd in \<open>auto simp: obj_rel_def\<close>)
  have srv: "?srv = 0xFFFFFFFF \<or> ?srv < pd_cnt s m" "o_server ao = to_server (c_pd_name cfg) ?srv"
    using known[OF ob] ao by auto
  show ?thesis
  proof (cases "?srv = 0xFFFFFFFF")
    case True
    then show ?thesis using srv(2) by (simp add: c_has_buffer_def has_selected_def to_server_def)
  next
    case False
    then have lt: "?srv < pd_cnt s m" and sv: "o_server ao = Some (c_pd_name cfg ?srv)"
      using srv by (simp_all add: to_server_def)
    let ?P = "\<lambda>y o1. o_kind o1 = Buffer \<and> o_server o1 = Some (c_pd_name cfg ?srv) \<and> unat b \<in> o_selected_by o1 \<longrightarrow> ?h \<in> o_mapped o1"
    have one: "?P (c_obj_name cfg i) o1 \<longleftrightarrow> \<not> c_lacks_buffer s m pd ?srv b i"
      if "i < obj_cnt s m" "m_objects st (c_obj_name cfg i) = Some o1" for i o1
      using known[OF that(1)] that(2) names[OF _ lt] False
      by (auto simp: c_lacks_buffer_def Let_def unat_in_badge_range to_server_def split: if_split_asm)
    have "(\<forall>i < obj_cnt s m. \<not> c_lacks_buffer s m pd ?srv b i) \<longleftrightarrow> (\<forall>y o1. m_objects st y = Some o1 \<longrightarrow> ?P y o1)"
      (is "?L \<longleftrightarrow> ?R")
    proof
      assume L: ?L
      have "?P y o1" if y: "m_objects st y = Some o1" for y o1
      proof -
        have "y \<in> c_obj_name cfg ` {ob. ob < obj_cnt s m}" using y op_state_relD(10)[OF op] by blast
        then obtain i where "i < obj_cnt s m" "y = c_obj_name cfg i" by blast
        then show ?thesis using one[of i o1] L y by blast
      qed
      then show ?R by blast
    next
      assume R: ?R
      have "\<not> c_lacks_buffer s m pd ?srv b i" if i: "i < obj_cnt s m" for i
        using R known[OF i] one[OF i] by blast
      then show ?L by blast
    qed
    then show ?thesis
      unfolding c_has_buffer_def has_selected_def sv
      using every_object[OF core_wf[OF state_rel_core_inv[OF rel]], of ?P] names[OF pd lt] False by auto
  qed
qed

lemma has_buffer_badge:
  fixes badge :: "64 word"
  assumes "state_rel cfg m s st" "pd < pd_cnt s m" "ob < obj_cnt s m" "m_objects st (c_obj_name cfg ob) = Some ao"
    and "badge \<le> 255"
  shows "c_has_buffer s m pd (server_C (get_c_obj s m ob)) (UCAST(64 \<rightarrow> 32) badge) \<longleftrightarrow>
    has_selected st (c_pd_name cfg pd) ao (Some (unat badge))"
proof -
  have "unat badge \<le> 255" using assms(5) by (simp add: word_le_nat_alt)
  moreover have "n \<le> 255 \<Longrightarrow> unat (of_nat n :: 32 word) = n" for n by (simp add: unat_of_nat)
  moreover have "UCAST(64 \<rightarrow> 32) badge = of_nat (unat badge)" by (simp add: ucast_nat_def)
  ultimately have "unat (UCAST(64 \<rightarrow> 32) badge) = unat badge" by metis
  then show ?thesis using has_buffer_matches[OF assms(1-4), of "UCAST(64 \<rightarrow> 32) badge"] by simp
qed

lemma slot_word: "slots < 64 \<Longrightarrow> unat (UCAST(32 \<rightarrow> 64) (slots + 1)) = Suc (unat slots)"
  using unat_Suc_32[of slots] by (simp add: unat_ucast_up_simp)

lemma valid_rights'_is:
  "valid_rights' rs \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> r = (if rs \<noteq> 0 \<and> valid_rights_word rs then 1 else 0) \<rbrace>"
  unfolding valid_rights'_def by runs_to_vcg (auto simp: mask_consts_eq valid_rights_word_def)

lemmas status_words = AGENTIC_OK_def AGENTIC_DENIED_def AGENTIC_NO_SUCH_OBJECT_def AGENTIC_BADGE_IN_USE_def
  AGENTIC_BAD_RIGHTS_def

section \<open>Declassifying\<close>

text \<open>
  The value that the C code returns is the slot of the capability that the model issues. The theorem
  asks for a badge of at most 255 and a free slot, which the model does not. What happens without
  them is proved further down.
\<close>

theorem agentic_declassify'_refines:
  assumes rel: "state_rel cfg m s st" and pok: "plat_ok (phantom_machine_state_'' s)"
    and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and kind: "kind_C (get_c_obj s m ob) = AGENTIC_KIND_SANITISER"
    and badge: "badge \<noteq> 0" "badge \<le> 255" and unused: "badge_used_C (get_c_obj s m ob).[unat badge] = 0"
    and room: "slots_C (get_c_pd s m pd) < 64"
    and buffer: "c_has_buffer s m pd (server_C (get_c_obj s m ob)) (UCAST(64 \<rightarrow> 32) badge)"
  shows "agentic_declassify' m pd ob badge \<bullet> s
    \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and> plat_ok (phantom_machine_state_'' s') \<and>
        (\<exists>cid st' c. exec_action (OpDeclassify monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (unat badge)) st =
              Some (RetCap cid, st') \<and>
            state_rel cfg m s' st' \<and>
            m_caps st' cid = Some c \<and> c_holder c = c_pd_name cfg pd \<and> c_slot c = unat (value_C r) \<and>
            c_obj c = c_obj_name cfg ob \<and> c_badge c = Some (unat badge) \<and> c_rights c = {Call}) \<rbrace>"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  note mv = op_state_relD(1)[OF op]
  let ?h = "c_pd_name cfg pd" and ?x = "c_obj_name cfg ob" and ?b = "unat badge"
  have b: "pd < 16" "ob < 32" using pd ob op_state_relD(7,8)[OF op] by simp_all
  note w = badge_word[OF badge]
  obtain ao orig where ao: "m_objects st ?x = Some ao" "m_originals st ?x = Some orig"
    "o_kind ao = to_kind (kind_C (get_c_obj s m ob))" "valid_kind_word (kind_C (get_c_obj s m ob))"
    "\<And>b. 1 \<le> b \<Longrightarrow> b \<le> 255 \<Longrightarrow> b \<in> o_badges ao \<longleftrightarrow> badge_used_C (get_c_obj s m ob).[b] \<noteq> 0"
    by (rule object_known[OF rel ob]) blast
  have k: "to_kind (kind_C (get_c_obj s m ob)) = Sanitiser" using kind_words(2)[OF ao(4)] kind by simp
  have free: "?b \<notin> o_badges ao" using ao(5) w unused by blast
  obtain p where p: "m_pds st ?h = Some p" "pd_rel cfg (phantom_machine_state_'' s) (pd \<in> {}) pd (get_c_pd s m pd) p"
    by (rule op_state_rel_pd[OF op pd])
  have clear: "o_clearance ao = None"
    using wf_objD[OF core_wf[OF state_rel_core_inv[OF rel]] ao(1)] k ao(3) by (simp add: wf_obj_def)
  have adm: "admits ao l" for l using clear k ao(3) by (simp add: admits_def eff_clearance_def)
  let ?t = "c_mark_badge m ob ?b s"
  let ?new = "issued_as ?h ?x {Call} ?b orig st"
  have call: "SCAST(32 signed \<rightarrow> 32) AGENTIC_RIGHT_CALL = (4 :: 32 word)" by (simp add: mask_consts_eq)
  have fin: "state_rel cfg m (c_issue m pd ob 4 (UCAST(64 \<rightarrow> 32) badge) ?t) ?new"
    unfolding w[THEN conjunct2, THEN conjunct2] bits_to_rights_4[symmetric]
    by (rule issue_reaches[OF rel pd ob _ _ _ _ room ao(1) free ao(2) p(1) adm])
      (use w k in \<open>simp_all add: valid_rights_word_def\<close>)
  have not_buffer: "o_kind ao \<noteq> Buffer" using k ao(3) by simp
  have exec: "exec_action (OpDeclassify monitor_pd ?h ?x ?b) st = Some (RetCap (m_next_id st), ?new)"
    by (rule exec_declassify[OF op_state_relD(4)[OF op] ao(1) not_buffer p(1) pd_name_monitor[OF op pd] ao(2) _ _ free])
      (use k ao(3) w has_buffer_badge[OF rel pd ob ao(1) badge(2)] buffer in auto)
  have slot: "unat (UCAST(32 \<rightarrow> 64) (slots_C (get_c_pd s m pd) + 1)) = Suc (p_slots p)"
    using p(2) slot_word[OF room] unfolding pd_rel_def by simp
  have use: "use_badge' (obj_ptr m ob) badge \<bullet> s \<lbrace> \<lambda>Res r t. r = sint AGENTIC_OK \<and> t = ?t \<rbrace>"
    by (rule use_badge'_marks[OF mv b(2) badge unused])
  have issue: "issue' m pd ob 4 (UCAST(64 \<rightarrow> 32) badge) \<bullet> ?t \<lbrace> \<lambda>Res r t. status_C r = AGENTIC_OK \<and>
      value_C r = UCAST(32 \<rightarrow> 64) (slots_C (get_c_pd s m pd) + 1) \<and> t = c_issue m pd ob 4 (UCAST(64 \<rightarrow> 32) badge) ?t \<rbrace>"
    using issue'_done[of ?t m pd ob 4 "UCAST(64 \<rightarrow> 32) badge"] mv b(1) room pok by simp
  show ?thesis
    unfolding agentic_declassify'_def call
    supply use[runs_to_vcg] issue[runs_to_vcg]
      has_buffer'_marked[OF mv b(1) op_state_relD(8)[OF op], runs_to_vcg]
    apply (runs_to_vcg (nosplit))
    using mon_validD(1)[OF mv] pd ob kind b mon_validD(4)[OF mv b(2)] pok fin slot buffer
    by (auto simp: exec issued_as_fields[OF ao(1) p(1)] dest: leD)
qed

section \<open>Issuing a capability to a tool\<close>

lemma admits_badges [simp]: "admits (ob\<lparr>o_badges := bs\<rparr>) = admits ob"
  by (simp add: admits_def eff_clearance_def fun_eq_iff)

lemma outbound_rights:
  "rs AND SCAST(32 signed \<rightarrow> 32) (AGENTIC_RIGHT_WRITE OR AGENTIC_RIGHT_CALL) \<noteq> 0 \<longleftrightarrow>
    Write \<in> bits_to_rights rs \<or> Call \<in> bits_to_rights rs"
  "rs AND SCAST(32 signed \<rightarrow> 32) AGENTIC_RIGHT_CALL \<noteq> 0 \<longleftrightarrow> Call \<in> bits_to_rights rs"
  using bits_to_rights_wc_iff[of rs] by (auto simp: mask_consts_eq)

text \<open>After the badge has been used, the C code asks the same question about the taint as the model.\<close>

lemma admits'_marked:
  assumes rel: "state_rel cfg m s st" and ob: "ob < obj_cnt s m" and b: "1 \<le> b" "b \<le> 255"
    and ao: "m_objects st (c_obj_name cfg ob) = Some ao"
  shows "admits' (obj_ptr m ob) tw \<bullet> (c_mark_badge m ob b s)
    \<lbrace> \<lambda>Res r t. t = c_mark_badge m ob b s \<and> (r \<noteq> 0 \<longleftrightarrow> admits ao (bits_to_label (c_lbl_name cfg) tw)) \<rbrace>"
  using admits'_spec[OF state_rel_base[OF use_badge_reaches[OF rel ob b]], of ob _ tw] ob ao
  by (simp add: use_badge_def)

text \<open>
  With call among the rights, the C code raises the taint of the holder after it has issued the
  capability, as the model does. The taint can cut off other capabilities of the holder, and can cut
  the holder off from the server of the tool. Then the new capability loses rights too, so the last
  part of the theorem says only that it has no more rights than were asked for.
\<close>

theorem agentic_mint'_refines:
  assumes rel: "state_rel cfg m s st" and pok: "plat_ok (phantom_machine_state_'' s)"
    and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and kind: "kind_C (get_c_obj s m ob) = AGENTIC_KIND_TOOL"
    and rs: "rs \<noteq> 0" "valid_rights_word rs"
    and badge: "badge \<noteq> 0" "badge \<le> 255" and unused: "badge_used_C (get_c_obj s m ob).[unat badge] = 0"
    and room: "slots_C (get_c_pd s m pd) < 64"
    and buffer: "c_has_buffer s m pd (server_C (get_c_obj s m ob)) (UCAST(64 \<rightarrow> 32) badge)"
    and ao: "m_objects st (c_obj_name cfg ob) = Some ao" and p: "m_pds st (c_pd_name cfg pd) = Some p"
    and adm: "Write \<in> bits_to_rights rs \<or> Call \<in> bits_to_rights rs \<Longrightarrow> admits ao (p_taint p)"
  shows "agentic_mint' m pd ob rs badge \<bullet> s
    \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and> plat_ok (phantom_machine_state_'' s') \<and>
        (\<exists>cid st' c. exec_action (OpMint monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs) (unat badge)) st =
              Some (RetCap cid, st') \<and>
            state_rel cfg m s' st' \<and>
            m_caps st' cid = Some c \<and> c_holder c = c_pd_name cfg pd \<and> c_slot c = unat (value_C r) \<and>
            c_obj c = c_obj_name cfg ob \<and> c_badge c = Some (unat badge) \<and> c_rights c \<subseteq> bits_to_rights rs) \<rbrace>"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  note mv = op_state_relD(1)[OF op]
  let ?h = "c_pd_name cfg pd" and ?x = "c_obj_name cfg ob" and ?b = "unat badge" and ?rs = "bits_to_rights rs"
  have b: "pd < 16" "ob < 32" using pd ob op_state_relD(7,8)[OF op] by simp_all
  note w = badge_word[OF badge]
  obtain ao' orig where ao': "m_objects st ?x = Some ao'" "m_originals st ?x = Some orig"
    "o_kind ao' = to_kind (kind_C (get_c_obj s m ob))"
    "o_label ao' = bits_to_label (c_lbl_name cfg) (label_C (get_c_obj s m ob))"
    "\<And>b. 1 \<le> b \<Longrightarrow> b \<le> 255 \<Longrightarrow> b \<in> o_badges ao' \<longleftrightarrow> badge_used_C (get_c_obj s m ob).[b] \<noteq> 0"
    by (rule object_known[OF rel ob]) blast
  have eq: "ao' = ao" using ao ao'(1) by simp
  note known = ao'(2-5)[unfolded eq]
  have k: "to_kind (kind_C (get_c_obj s m ob)) = Tool" using kind_words(1) kind by simp
  have free: "?b \<notin> o_badges ao" using known(4) w unused by blast
  have prel: "pd_rel cfg (phantom_machine_state_'' s) (pd \<in> {}) pd (get_c_pd s m pd) p"
    using op_state_rel_pd[OF op pd] p by (metis option.inject)
  have h: "?h \<noteq> monitor_pd" by (rule pd_name_monitor[OF op pd])
  have not_buffer: "o_kind ao \<noteq> Buffer" using k known(2) by simp
  have some: "?rs \<noteq> {}" using rs bits_to_rights_empty_iff[of rs] unfolding valid_rights_word_def by simp
  let ?t = "c_mark_badge m ob ?b s" and ?new = "issued_as ?h ?x ?rs ?b orig st"
  let ?u = "c_issue m pd ob rs (UCAST(64 \<rightarrow> 32) badge) ?t"
  let ?fin = "if Call \<in> ?rs then tainted ?h (o_label ao) ?new else ?new"
  have fin: "state_rel cfg m ?u ?new"
    unfolding w[THEN conjunct2, THEN conjunct2]
    by (rule issue_reaches[OF rel pd ob _ _ rs(2) _ room ao free known(1) p adm]) (use w k in simp_all)
  have exec: "exec_action (OpMint monitor_pd ?h ?x ?rs ?b) st = Some (RetCap (m_next_id st), ?fin)"
    by (rule exec_mint[OF op_state_relD(4)[OF op] ao not_buffer p h known(1) _ _ free some _ adm])
      (use k known(2) w has_buffer_badge[OF rel pd ob ao badge(2)] buffer in auto)
  have slot: "unat (UCAST(32 \<rightarrow> 64) (slots_C (get_c_pd s m pd) + 1)) = Suc (p_slots p)"
    using prel slot_word[OF room] unfolding pd_rel_def by simp
  note new = issued_as_fields[OF ao p, of ?rs ?b orig]
  have cap: "\<exists>c. m_caps ?fin (m_next_id st) = Some c \<and> c_holder c = ?h \<and> c_slot c = Suc (p_slots p) \<and> c_obj c = ?x \<and>
      c_badge c = Some ?b \<and> c_rights c \<subseteq> ?rs"
    using tainted_cap[OF base_state_rel_cut_inv[OF state_rel_base[OF fin]] state_rel_flow[OF fin]
        new(4)[THEN fun_cong, of ?h, simplified] h new(1)[THEN fun_cong, of "m_next_id st", simplified], of "o_label ao"]
    by (cases "Call \<in> ?rs") (simp_all add: new)
  have taint: "p_taint p = bits_to_label (c_lbl_name cfg) (taint_C (get_c_pd s m pd))"
    using prel unfolding pd_rel_def by simp
  have issue: "issue' m pd ob rs (UCAST(64 \<rightarrow> 32) badge) \<bullet> ?t \<lbrace> \<lambda>Res r t. status_C r = AGENTIC_OK \<and>
      value_C r = UCAST(32 \<rightarrow> 64) (slots_C (get_c_pd s m pd) + 1) \<and> t = ?u \<rbrace>"
    using issue'_done[of ?t m pd ob rs "UCAST(64 \<rightarrow> 32) badge"] mv b(1) room pok by simp
  have raise: "raise_taint' m pd (label_C (get_c_obj s m ob)) \<bullet> ?u \<lbrace> \<lambda>Res r t. r = 1 \<and>
      plat_ok (phantom_machine_state_'' t) \<and> state_rel cfg m t (tainted ?h (o_label ao) ?new) \<rbrace>"
    by (rule runs_to_weaken[OF raise_taint'_refines[OF fin]])
      (use pd pok known(3) in \<open>auto split: exception_or_result_splits\<close>)
  have adm': "rs AND 2 \<noteq> 0 \<or> rs AND 4 \<noteq> 0 \<longrightarrow> admits ao (bits_to_label (c_lbl_name cfg) (taint_C (get_c_pd s m pd)))"
    using adm unfolding taint by simp
  show ?thesis
    unfolding agentic_mint'_def outbound_rights
    supply use_badge'_marks[OF mv b(2) badge unused, runs_to_vcg] issue[runs_to_vcg] raise[runs_to_vcg]
      admits'_marked[OF rel ob w[THEN conjunct1] w[THEN conjunct2, THEN conjunct1] ao, runs_to_vcg]
      valid_rights'_is[runs_to_vcg] has_buffer'_marked[OF mv b(1) op_state_relD(8)[OF op], runs_to_vcg]
    apply (runs_to_vcg (nosplit))
    using mon_validD(1)[OF mv] pd ob kind b mon_validD(4)[OF mv b(2)] pok slot rs adm' cap fin buffer
    by (auto simp: exec dest: leD)
qed

section \<open>A request that is denied after the badge is used\<close>

text \<open>
  The badge selects a buffer that the domain does not have, or the taint of the domain rules out the
  tool. Both sides answer that the request is denied, and both have used up the badge.
\<close>

theorem agentic_declassify'_no_buffer:
  assumes rel: "state_rel cfg m s st"
    and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and kind: "kind_C (get_c_obj s m ob) = AGENTIC_KIND_SANITISER"
    and badge: "badge \<noteq> 0" "badge \<le> 255" and unused: "badge_used_C (get_c_obj s m ob).[unat badge] = 0"
    and buffer: "\<not> c_has_buffer s m pd (server_C (get_c_obj s m ob)) (UCAST(64 \<rightarrow> 32) badge)"
  shows "agentic_declassify' m pd ob badge \<bullet> s
    \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_DENIED \<and> value_C r = 0 \<and> s' = c_mark_badge m ob (unat badge) s \<and>
        (\<exists>st'. exec_action (OpDeclassify monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (unat badge)) st =
              Some (RetDenied, st') \<and>
            state_rel cfg m s' st' \<and> m_caps st' = m_caps st \<and> \<not> badge_free st' (c_obj_name cfg ob) (unat badge)) \<rbrace>"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  note mv = op_state_relD(1)[OF op]
  let ?h = "c_pd_name cfg pd" and ?x = "c_obj_name cfg ob" and ?b = "unat badge"
  have b: "pd < 16" "ob < 32" using pd ob op_state_relD(7,8)[OF op] by simp_all
  note w = badge_word[OF badge]
  obtain ao orig where ao: "m_objects st ?x = Some ao" "m_originals st ?x = Some orig"
    "o_kind ao = to_kind (kind_C (get_c_obj s m ob))" "valid_kind_word (kind_C (get_c_obj s m ob))"
    "\<And>b. 1 \<le> b \<Longrightarrow> b \<le> 255 \<Longrightarrow> b \<in> o_badges ao \<longleftrightarrow> badge_used_C (get_c_obj s m ob).[b] \<noteq> 0"
    by (rule object_known[OF rel ob]) blast
  have k: "o_kind ao = Sanitiser" using ao(3) kind_words(2)[OF ao(4)] kind by simp
  have not_buffer: "o_kind ao \<noteq> Buffer" using k by simp
  have free: "?b \<notin> o_badges ao" using ao(5) w unused by blast
  obtain p where p: "m_pds st ?h = Some p" by (rule op_state_rel_pd[OF op pd])
  have exec: "exec_action (OpDeclassify monitor_pd ?h ?x ?b) st = Some (RetDenied, use_badge ?x ?b st)"
    by (rule exec_declassify_denied[OF op_state_relD(4)[OF op] ao(1) not_buffer p pd_name_monitor[OF op pd] ao(2) k _ free])
      (use w has_buffer_badge[OF rel pd ob ao(1) badge(2)] buffer in auto)
  have fin: "state_rel cfg m (c_mark_badge m ob ?b s) (use_badge ?x ?b st)"
    by (rule use_badge_reaches[OF rel ob]) (use w in simp_all)
  have used: "\<not> badge_free (use_badge ?x ?b st) ?x ?b" using ao(1) by (simp add: badge_free_def use_badge_def)
  show ?thesis
    unfolding agentic_declassify'_def
    supply use_badge'_marks[OF mv b(2) badge unused, runs_to_vcg] reply'_spec[runs_to_vcg]
      has_buffer'_marked[OF mv b(1) op_state_relD(8)[OF op], runs_to_vcg]
    apply (runs_to_vcg (nosplit))
    using mon_validD(1)[OF mv] pd ob kind b mon_validD(4)[OF mv b(2)] buffer fin used
    by (auto simp: exec dest: leD)
qed

theorem agentic_mint'_denied:
  assumes rel: "state_rel cfg m s st"
    and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and kind: "kind_C (get_c_obj s m ob) = AGENTIC_KIND_TOOL" and rs: "rs \<noteq> 0" "valid_rights_word rs"
    and badge: "badge \<noteq> 0" "badge \<le> 255" and unused: "badge_used_C (get_c_obj s m ob).[unat badge] = 0"
    and ao: "m_objects st (c_obj_name cfg ob) = Some ao" and p: "m_pds st (c_pd_name cfg pd) = Some p"
    and deny: "\<not> c_has_buffer s m pd (server_C (get_c_obj s m ob)) (UCAST(64 \<rightarrow> 32) badge) \<or>
      (Write \<in> bits_to_rights rs \<or> Call \<in> bits_to_rights rs) \<and> \<not> admits ao (p_taint p)"
  shows "agentic_mint' m pd ob rs badge \<bullet> s
    \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_DENIED \<and> value_C r = 0 \<and> s' = c_mark_badge m ob (unat badge) s \<and>
        (\<exists>st'. exec_action (OpMint monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs) (unat badge)) st =
              Some (RetDenied, st') \<and>
            state_rel cfg m s' st' \<and> m_caps st' = m_caps st \<and> \<not> badge_free st' (c_obj_name cfg ob) (unat badge)) \<rbrace>"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  note mv = op_state_relD(1)[OF op]
  let ?h = "c_pd_name cfg pd" and ?x = "c_obj_name cfg ob" and ?b = "unat badge" and ?rs = "bits_to_rights rs"
  have b: "pd < 16" "ob < 32" using pd ob op_state_relD(7,8)[OF op] by simp_all
  note w = badge_word[OF badge]
  obtain ao' orig where ao': "m_objects st ?x = Some ao'" "m_originals st ?x = Some orig"
    "o_kind ao' = to_kind (kind_C (get_c_obj s m ob))"
    "\<And>b. 1 \<le> b \<Longrightarrow> b \<le> 255 \<Longrightarrow> b \<in> o_badges ao' \<longleftrightarrow> badge_used_C (get_c_obj s m ob).[b] \<noteq> 0"
    by (rule object_known[OF rel ob]) blast
  have eq: "ao' = ao" using ao ao'(1) by simp
  note known = ao'(2-4)[unfolded eq]
  have k: "o_kind ao = Tool" using kind_words(1) kind known(2) by simp
  have free: "?b \<notin> o_badges ao" using known(3) w unused by blast
  have "pd_rel cfg (phantom_machine_state_'' s) (pd \<in> {}) pd (get_c_pd s m pd) p"
    using op_state_rel_pd[OF op pd] p by (metis option.inject)
  then have taint: "p_taint p = bits_to_label (c_lbl_name cfg) (taint_C (get_c_pd s m pd))"
    unfolding pd_rel_def by simp
  have not_buffer: "o_kind ao \<noteq> Buffer" using k by simp
  have some: "?rs \<noteq> {}" using rs bits_to_rights_empty_iff[of rs] unfolding valid_rights_word_def by simp
  have exec: "exec_action (OpMint monitor_pd ?h ?x ?rs ?b) st = Some (RetDenied, use_badge ?x ?b st)"
    by (rule exec_mint_denied[OF op_state_relD(4)[OF op] ao not_buffer p pd_name_monitor[OF op pd] known(1) k _ free some])
      (use w has_buffer_badge[OF rel pd ob ao badge(2)] deny in auto)
  have fin: "state_rel cfg m (c_mark_badge m ob ?b s) (use_badge ?x ?b st)"
    by (rule use_badge_reaches[OF rel ob]) (use w in simp_all)
  have used: "\<not> badge_free (use_badge ?x ?b st) ?x ?b" using ao by (simp add: badge_free_def use_badge_def)
  show ?thesis
    unfolding agentic_mint'_def outbound_rights
    supply use_badge'_marks[OF mv b(2) badge unused, runs_to_vcg] reply'_spec[runs_to_vcg]
      admits'_marked[OF rel ob w[THEN conjunct1] w[THEN conjunct2, THEN conjunct1] ao, runs_to_vcg]
      valid_rights'_is[runs_to_vcg] has_buffer'_marked[OF mv b(1) op_state_relD(8)[OF op], runs_to_vcg]
    apply (runs_to_vcg (nosplit))
    using mon_validD(1)[OF mv] pd ob kind b mon_validD(4)[OF mv b(2)] rs deny[unfolded taint] fin used
    by (auto simp: exec dest: leD)
qed

section \<open>Requests that are refused\<close>

text \<open>
  These refusals come before the C code writes anything. The next two theorems say which answer it
  gives, in the order of its checks, and that the state does not change.
\<close>

lemma use_badge'_refuses:
  assumes "mon_valid s m" "ob < 32"
    and "badge = 0 \<or> 255 < badge \<or> badge_used_C (get_c_obj s m ob).[unat badge] \<noteq> 0"
  shows "use_badge' (obj_ptr m ob) badge \<bullet> s \<lbrace> \<lambda>Res r t. t = s \<and>
      r = (if badge = 0 \<or> 255 < badge then sint AGENTIC_DENIED else sint AGENTIC_BADGE_IN_USE) \<rbrace>"
  by (rule runs_to_weaken[OF use_badge'_spec[OF assms(1,2)]])
    (use assms(3) in \<open>auto split: exception_or_result_splits if_splits\<close>)

theorem agentic_declassify'_refused:
  assumes mv: "mon_valid s m" and cnt: "obj_cnt s m \<le> 32"
    and bad: "\<not> pd < pd_cnt s m \<or> \<not> ob < obj_cnt s m \<or> kind_C (get_c_obj s m ob) \<noteq> AGENTIC_KIND_SANITISER \<or>
      badge = 0 \<or> 255 < badge \<or> badge_used_C (get_c_obj s m ob).[unat badge] \<noteq> 0"
  shows "agentic_declassify' m pd ob badge \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> value_C r = 0 \<and> status_C r =
        (if \<not> pd < pd_cnt s m \<or> \<not> ob < obj_cnt s m then AGENTIC_NO_SUCH_OBJECT
         else if kind_C (get_c_obj s m ob) \<noteq> AGENTIC_KIND_SANITISER \<or> badge = 0 \<or> 255 < badge then AGENTIC_DENIED
         else AGENTIC_BADGE_IN_USE) \<rbrace>"
proof (cases "pd < pd_cnt s m \<and> ob < obj_cnt s m")
  case True
  then have b: "ob < 32" using less_le_trans[OF _ cnt] by blast
  show ?thesis
  proof (cases "kind_C (get_c_obj s m ob) = AGENTIC_KIND_SANITISER")
    case san: True
    then have bad': "badge = 0 \<or> 255 < badge \<or> badge_used_C (get_c_obj s m ob).[unat badge] \<noteq> 0"
      using bad True by blast
    show ?thesis
      unfolding agentic_declassify'_def
      supply use_badge'_refuses[OF mv b bad', runs_to_vcg] reply'_spec[runs_to_vcg]
      apply (runs_to_vcg (nosplit))
      using mon_validD(1)[OF mv] True b mon_validD(4)[OF mv b] san
      by (auto simp: status_words dest: leD split: if_splits)
  next
    case False
    then show ?thesis
      unfolding agentic_declassify'_def
      supply reply'_spec[runs_to_vcg]
      apply (runs_to_vcg (nosplit))
      using mon_validD(1)[OF mv] True b mon_validD(4)[OF mv b] by (auto dest: leD)
  qed
next
  case False
  then show ?thesis
    unfolding agentic_declassify'_def
    supply reply'_spec[runs_to_vcg]
    apply (runs_to_vcg (nosplit))
    using mon_validD(1)[OF mv] by (auto simp: not_less)
qed

theorem agentic_mint'_refused:
  assumes mv: "mon_valid s m" and cnt: "obj_cnt s m \<le> 32"
    and bad: "\<not> pd < pd_cnt s m \<or> \<not> ob < obj_cnt s m \<or> rs = 0 \<or> \<not> valid_rights_word rs \<or>
      kind_C (get_c_obj s m ob) \<noteq> AGENTIC_KIND_TOOL \<or> badge = 0 \<or> 255 < badge \<or>
      badge_used_C (get_c_obj s m ob).[unat badge] \<noteq> 0"
  shows "agentic_mint' m pd ob rs badge \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> value_C r = 0 \<and> status_C r =
        (if \<not> pd < pd_cnt s m \<or> \<not> ob < obj_cnt s m then AGENTIC_NO_SUCH_OBJECT
         else if rs = 0 \<or> \<not> valid_rights_word rs then AGENTIC_BAD_RIGHTS
         else if kind_C (get_c_obj s m ob) \<noteq> AGENTIC_KIND_TOOL \<or> badge = 0 \<or> 255 < badge then AGENTIC_DENIED
         else AGENTIC_BADGE_IN_USE) \<rbrace>"
proof (cases "pd < pd_cnt s m \<and> ob < obj_cnt s m")
  case True
  then have b: "ob < 32" using less_le_trans[OF _ cnt] by blast
  consider "rs = 0 \<or> \<not> valid_rights_word rs" | "rs \<noteq> 0 \<and> valid_rights_word rs" by blast
  then show ?thesis
  proof cases
    case 1
    then show ?thesis
      unfolding agentic_mint'_def
      supply reply'_spec[runs_to_vcg] valid_rights'_is[runs_to_vcg]
      apply (runs_to_vcg (nosplit))
      using mon_validD(1)[OF mv] True by (auto simp: status_words dest: leD)
  next
    case 2
    show ?thesis
    proof (cases "kind_C (get_c_obj s m ob) = AGENTIC_KIND_TOOL")
      case tool: True
      have bad': "badge = 0 \<or> 255 < badge \<or> badge_used_C (get_c_obj s m ob).[unat badge] \<noteq> 0"
        using bad True 2 tool by blast
      show ?thesis
        unfolding agentic_mint'_def
        supply reply'_spec[runs_to_vcg] valid_rights'_is[runs_to_vcg] use_badge'_refuses[OF mv b bad', runs_to_vcg]
        apply (runs_to_vcg (nosplit))
        using mon_validD(1)[OF mv] True b mon_validD(4)[OF mv b] 2 tool by (auto simp: status_words dest: leD split: if_splits)
    next
      case False
      then show ?thesis
        unfolding agentic_mint'_def
        supply reply'_spec[runs_to_vcg] valid_rights'_is[runs_to_vcg]
        apply (runs_to_vcg (nosplit))
        using mon_validD(1)[OF mv] True b mon_validD(4)[OF mv b] 2 by (auto simp: status_words dest: leD)
    qed
  qed
next
  case False
  then show ?thesis
    unfolding agentic_mint'_def
    supply reply'_spec[runs_to_vcg]
    apply (runs_to_vcg (nosplit))
    using mon_validD(1)[OF mv] by (auto simp: not_less)
qed

text \<open>
  The model refuses too when the object does not exist or is of the wrong kind, when the badge is 0
  or in use, and when a mint names no rights.
\<close>

lemma no_object_name:
  assumes rel: "state_rel cfg m s st" and ob: "\<not> ob < obj_cnt s m" "ob < 32"
  shows "m_objects st (c_obj_name cfg ob) = None"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  have inj: "inj_on (c_obj_name cfg) {ob. ob < 32}" using op_state_relD(3)[OF op] unfolding c_cfg_ok_def by simp
  have "c_obj_name cfg ob \<noteq> c_obj_name cfg x" if "x < obj_cnt s m" for x
  proof
    assume "c_obj_name cfg ob = c_obj_name cfg x"
    moreover have "x < 32" using that op_state_relD(8)[OF op] by simp
    ultimately have "ob = x" using inj_onD[OF inj] ob(2) by simp
    then show False using ob(1) that by simp
  qed
  then show ?thesis using op_state_relD(10)[OF op] by blast
qed

lemma used_badge:
  fixes badge :: "64 word"
  assumes rel: "state_rel cfg m s st" and ob: "ob < obj_cnt s m" and badge: "badge \<noteq> 0" "badge \<le> 255"
    and used: "badge_used_C (get_c_obj s m ob).[unat badge] \<noteq> 0"
  shows "\<not> badge_free st (c_obj_name cfg ob) (unat badge)"
proof -
  obtain ao where ao: "m_objects st (c_obj_name cfg ob) = Some ao"
    "\<And>b. 1 \<le> b \<Longrightarrow> b \<le> 255 \<Longrightarrow> b \<in> o_badges ao \<longleftrightarrow> badge_used_C (get_c_obj s m ob).[b] \<noteq> 0"
    by (rule object_known[OF rel ob]) blast
  have "unat badge \<in> o_badges ao" using ao(2) badge_word[OF badge] used by blast
  then show ?thesis using badge_free_iff[OF ao(1)] by blast
qed

theorem declassify_refused_by_both:
  assumes rel: "state_rel cfg m s st"
    and bad: "\<not> ob < obj_cnt s m \<and> ob < 32 \<or>
      ob < obj_cnt s m \<and> (kind_C (get_c_obj s m ob) \<noteq> AGENTIC_KIND_SANITISER \<or>
        badge \<le> 255 \<and> badge_used_C (get_c_obj s m ob).[unat badge] \<noteq> 0) \<or> badge = 0"
  shows "agentic_declassify' m pd ob badge \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> status_C r \<noteq> AGENTIC_OK \<and> value_C r = 0 \<rbrace>"
    and "exec_action (OpDeclassify monitor_pd h (c_obj_name cfg ob) (unat badge)) st = None"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  show "agentic_declassify' m pd ob badge \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> status_C r \<noteq> AGENTIC_OK \<and> value_C r = 0 \<rbrace>"
    by (rule runs_to_weaken[OF agentic_declassify'_refused[OF op_state_relD(1,8)[OF op]]])
      (use bad in \<open>auto simp: status_words split: exception_or_result_splits if_splits\<close>)
  consider "m_objects st (c_obj_name cfg ob) = None" | "badge = 0"
    | ao where "m_objects st (c_obj_name cfg ob) = Some ao" "o_kind ao \<noteq> Sanitiser"
    | "\<not> badge_free st (c_obj_name cfg ob) (unat badge)"
  proof (cases "ob < obj_cnt s m")
    case True
    obtain ao where ao: "m_objects st (c_obj_name cfg ob) = Some ao" "o_kind ao = to_kind (kind_C (get_c_obj s m ob))"
      "valid_kind_word (kind_C (get_c_obj s m ob))" by (rule object_known[OF rel True]) blast
    have "o_kind ao \<noteq> Sanitiser \<or> badge = 0 \<or> \<not> badge_free st (c_obj_name cfg ob) (unat badge)"
      using used_badge[OF rel True, of badge] bad True ao(2) kind_words(2)[OF ao(3)] by auto
    then show thesis by (elim disjE) (rule that, (rule ao(1))?, assumption)+
  next
    case False
    then have "ob < 32 \<or> badge = 0" using bad by blast
    then show thesis using that(1)[OF no_object_name[OF rel False]] that(2) by (elim disjE)
  qed
  then show "exec_action (OpDeclassify monitor_pd h (c_obj_name cfg ob) (unat badge)) st = None"
    by cases (simp_all add: exec_action_def exec_raw_def split: option.split)
qed

theorem mint_refused_by_both:
  assumes rel: "state_rel cfg m s st"
    and bad: "\<not> ob < obj_cnt s m \<and> ob < 32 \<or>
      ob < obj_cnt s m \<and> (kind_C (get_c_obj s m ob) \<noteq> AGENTIC_KIND_TOOL \<or>
        badge \<le> 255 \<and> badge_used_C (get_c_obj s m ob).[unat badge] \<noteq> 0) \<or> badge = 0 \<or> bits_to_rights rs = {}"
  shows "agentic_mint' m pd ob rs badge \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> status_C r \<noteq> AGENTIC_OK \<and> value_C r = 0 \<rbrace>"
    and "exec_action (OpMint monitor_pd h (c_obj_name cfg ob) (bits_to_rights rs) (unat badge)) st = None"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  have none: "bits_to_rights rs = {} \<Longrightarrow> rs = 0 \<or> \<not> valid_rights_word rs"
    using bits_to_rights_empty_iff[of rs] unfolding valid_rights_word_def by auto
  show "agentic_mint' m pd ob rs badge \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> status_C r \<noteq> AGENTIC_OK \<and> value_C r = 0 \<rbrace>"
    by (rule runs_to_weaken[OF agentic_mint'_refused[OF op_state_relD(1,8)[OF op]]])
      (use bad none in \<open>auto simp: status_words split: exception_or_result_splits if_splits\<close>)
  consider "m_objects st (c_obj_name cfg ob) = None" | "badge = 0" | "bits_to_rights rs = {}"
    | ao where "m_objects st (c_obj_name cfg ob) = Some ao" "o_kind ao \<noteq> Tool"
    | "\<not> badge_free st (c_obj_name cfg ob) (unat badge)"
  proof (cases "ob < obj_cnt s m")
    case True
    obtain ao where ao: "m_objects st (c_obj_name cfg ob) = Some ao" "o_kind ao = to_kind (kind_C (get_c_obj s m ob))"
      by (rule object_known[OF rel True]) blast
    have "o_kind ao \<noteq> Tool \<or> badge = 0 \<or> bits_to_rights rs = {} \<or>
        \<not> badge_free st (c_obj_name cfg ob) (unat badge)"
      using used_badge[OF rel True, of badge] bad True ao(2) kind_words(1) by auto
    then show thesis by (elim disjE) (rule that, (rule ao(1))?, assumption)+
  next
    case False
    then have "ob < 32 \<or> badge = 0 \<or> bits_to_rights rs = {}" using bad by blast
    then show thesis using that(1)[OF no_object_name[OF rel False]] that(2,3) by (elim disjE)
  qed
  then show "exec_action (OpMint monitor_pd h (c_obj_name cfg ob) (bits_to_rights rs) (unat badge)) st = None"
    by cases (simp_all add: exec_action_def exec_raw_def split: option.split)
qed

section \<open>Where the C code is stricter than the model\<close>

text \<open>
  The model does not refuse these four requests, and the C code does. In each case the C code gives
  out less than the model allows.

  \<^item> The badge is above 255. The model has no largest badge.
  \<^item> The rights word has a bit that stands for no right, as well as one that does. The model never sees
    the word, only the set of rights.
  \<^item> The domain does not exist. The model creates it, and issues the capability if the badge selects no
    buffer.
  \<^item> The holder has used all its 64 slots. The model has no limit on slots.
\<close>

lemma model_declassifies:
  assumes "m_objects st x = Some ob" "o_kind ob = Sanitiser" "m_originals st x = Some orig"
    and "badge_free st x b" "b \<noteq> 0" "h \<noteq> monitor_pd"
  shows "exec_action (OpDeclassify monitor_pd h x b) st \<noteq> None"
    and "has_selected st h ob (Some b) \<Longrightarrow>
      \<exists>cid st'. exec_action (OpDeclassify monitor_pd h x b) st = Some (RetCap cid, st') \<and> m_pds st' h \<noteq> None"
proof -
  show "exec_action (OpDeclassify monitor_pd h x b) st \<noteq> None"
    using assms by (auto simp: exec_action_def exec_raw_def Let_def new_cap_def split: option.split)
  assume sel: "has_selected st h ob (Some b)"
  have "\<exists>cid t. exec_raw (OpDeclassify monitor_pd h x b) st = Some (RetCap cid, t) \<and> m_pds t h \<noteq> None"
    using assms sel by (auto simp: exec_raw_def Let_def new_cap_def use_slot_def next_slot_def use_badge_def ensure_pd_def
      split: option.split)
  then show "\<exists>cid st'. exec_action (OpDeclassify monitor_pd h x b) st = Some (RetCap cid, st') \<and> m_pds st' h \<noteq> None"
    unfolding exec_action_def by (fastforce simp: leave_fields)
qed

lemma model_mints:
  assumes "m_objects st x = Some ob" "o_kind ob = Tool" "m_originals st x = Some orig"
    and "badge_free st x b" "b \<noteq> 0" "h \<noteq> monitor_pd" "rs \<noteq> {}"
  shows "exec_action (OpMint monitor_pd h x rs b) st \<noteq> None"
  using assms by (auto simp: exec_action_def exec_raw_def Let_def new_cap_def use_badge_def ensure_pd_def
      split: option.split)

lemma large_badge:
  fixes badge :: "64 word"
  assumes rel: "state_rel cfg m s st" and ob: "ob < obj_cnt s m" and badge: "255 < badge"
  shows "badge_free st (c_obj_name cfg ob) (unat badge)"
proof -
  obtain ao where "m_objects st (c_obj_name cfg ob) = Some ao" "o_badges ao \<subseteq> {1..255}"
    by (rule object_known[OF rel ob]) blast
  moreover have "255 < unat badge" using badge by (simp add: word_less_nat_alt)
  ultimately show ?thesis by (auto simp: badge_free_def)
qed

theorem badge_limit:
  fixes badge :: "64 word"
  assumes rel: "state_rel cfg m s st" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m" and badge: "255 < badge"
  shows "kind_C (get_c_obj s m ob) = AGENTIC_KIND_SANITISER \<Longrightarrow>
      exec_action (OpDeclassify monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (unat badge)) st \<noteq> None"
    and "kind_C (get_c_obj s m ob) = AGENTIC_KIND_TOOL \<Longrightarrow> bits_to_rights rs \<noteq> {} \<Longrightarrow>
      exec_action (OpMint monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs) (unat badge)) st \<noteq> None"
proof -
  have h: "c_pd_name cfg pd \<noteq> monitor_pd" by (rule pd_name_monitor[OF base_state_rel_op[OF state_rel_base[OF rel]] pd])
  have b: "unat badge \<noteq> 0" using badge by (auto simp: unat_eq_0)
  obtain ao orig where a: "m_objects st (c_obj_name cfg ob) = Some ao" "m_originals st (c_obj_name cfg ob) = Some orig"
    "o_kind ao = to_kind (kind_C (get_c_obj s m ob))" "valid_kind_word (kind_C (get_c_obj s m ob))"
    by (rule object_known[OF rel ob]) blast
  show "exec_action (OpDeclassify monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (unat badge)) st \<noteq> None"
    if "kind_C (get_c_obj s m ob) = AGENTIC_KIND_SANITISER"
    using model_declassifies(1)[OF a(1) _ a(2) large_badge[OF rel ob badge] b h] that a(3) kind_words(2)[OF a(4)] by auto
  show "exec_action (OpMint monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs) (unat badge)) st \<noteq> None"
    if "kind_C (get_c_obj s m ob) = AGENTIC_KIND_TOOL" "bits_to_rights rs \<noteq> {}"
    by (rule model_mints[OF a(1) _ a(2) large_badge[OF rel ob badge] b h that(2)]) (use that(1) a(3) kind_words(1) in simp)
qed

text \<open>The word 18 is Write and a stray bit. The C code refuses it, and the model sees only Write.\<close>

lemma mint_stray_bit: "\<not> valid_rights_word 18" "bits_to_rights 18 = {Write}"
  by (simp_all add: valid_rights_word_def bits_to_rights_def)

theorem mint_stray_bit_accepted:
  assumes rel: "state_rel cfg m s st" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and kind: "kind_C (get_c_obj s m ob) = AGENTIC_KIND_TOOL"
    and badge: "badge \<noteq> 0" "badge \<le> 255" and unused: "badge_used_C (get_c_obj s m ob).[unat badge] = 0"
  shows "agentic_mint' m pd ob 18 badge \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> status_C r = AGENTIC_BAD_RIGHTS \<rbrace>"
    and "exec_action (OpMint monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights 18) (unat badge)) st \<noteq> None"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  show "agentic_mint' m pd ob 18 badge \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> status_C r = AGENTIC_BAD_RIGHTS \<rbrace>"
    by (rule runs_to_weaken[OF agentic_mint'_refused[OF op_state_relD(1,8)[OF op]]])
      (use pd ob mint_stray_bit(1) in \<open>auto split: exception_or_result_splits\<close>)
  obtain ao orig where a: "m_objects st (c_obj_name cfg ob) = Some ao" "m_originals st (c_obj_name cfg ob) = Some orig"
    "o_kind ao = to_kind (kind_C (get_c_obj s m ob))"
    "\<And>b. 1 \<le> b \<Longrightarrow> b \<le> 255 \<Longrightarrow> b \<in> o_badges ao \<longleftrightarrow> badge_used_C (get_c_obj s m ob).[b] \<noteq> 0"
    by (rule object_known[OF rel ob]) blast
  note w = badge_word[OF badge]
  have free: "badge_free st (c_obj_name cfg ob) (unat badge)" using badge_free_iff[OF a(1)] a(4) w unused by blast
  show "exec_action (OpMint monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights 18) (unat badge)) st \<noteq> None"
    by (rule model_mints[OF a(1) _ a(2) free _ pd_name_monitor[OF op pd]])
      (use w a(3) kind kind_words(1) mint_stray_bit(2) in simp_all)
qed

text \<open>The model has no domain with the name of a C domain that does not exist.\<close>

lemma no_domain_name:
  assumes rel: "state_rel cfg m s st" and pd: "\<not> pd < pd_cnt s m" "pd < 16"
  shows "m_pds st (c_pd_name cfg pd) = None" "c_pd_name cfg pd \<noteq> monitor_pd"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  have inj: "inj_on (c_pd_name cfg) {pd. pd < 16}" using op_state_relD(3)[OF op] unfolding c_cfg_ok_def by simp
  show mon: "c_pd_name cfg pd \<noteq> monitor_pd" using op_state_relD(3)[OF op] pd(2) unfolding c_cfg_ok_def by blast
  have "c_pd_name cfg pd \<noteq> c_pd_name cfg q" if "q < pd_cnt s m" for q
  proof
    assume "c_pd_name cfg pd = c_pd_name cfg q"
    moreover have "q < 16" using that op_state_relD(7)[OF op] by simp
    ultimately have "pd = q" using inj_onD[OF inj] pd(2) by simp
    then show False using pd(1) that by simp
  qed
  then show "m_pds st (c_pd_name cfg pd) = None" using op_state_relD(9)[OF op] mon by blast
qed

theorem missing_domain:
  assumes "m_objects st x = Some ob" "m_originals st x = Some orig" "badge_free st x b" "b \<noteq> 0"
    and "h \<noteq> monitor_pd" "m_pds st h = None"
  shows "o_kind ob = Sanitiser \<Longrightarrow> has_selected st h ob (Some b) \<Longrightarrow> \<exists>cid st'. exec_action (OpDeclassify monitor_pd h x b) st = Some (RetCap cid, st') \<and>
      m_pds st' h \<noteq> None"
    and "o_kind ob = Tool \<Longrightarrow> rs \<noteq> {} \<Longrightarrow> exec_action (OpMint monitor_pd h x rs b) st \<noteq> None"
  using model_declassifies(2)[OF assms(1) _ assms(2-5)] model_mints[OF assms(1) _ assms(2-5)] by blast+

section \<open>A holder with no slot left\<close>

text \<open>
  The C code marks the badge before it looks for a slot. So a holder with a full table loses the
  badge and gets no capability. The C state then matches the model state in which only the badge
  has been used. The model itself would have issued the capability.
\<close>

theorem agentic_declassify'_no_space:
  assumes rel: "state_rel cfg m s st" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and kind: "kind_C (get_c_obj s m ob) = AGENTIC_KIND_SANITISER"
    and badge: "badge \<noteq> 0" "badge \<le> 255" and unused: "badge_used_C (get_c_obj s m ob).[unat badge] = 0"
    and full: "64 \<le> slots_C (get_c_pd s m pd)"
    and buffer: "c_has_buffer s m pd (server_C (get_c_obj s m ob)) (UCAST(64 \<rightarrow> 32) badge)"
  shows "agentic_declassify' m pd ob badge \<bullet> s
    \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_NO_SPACE \<and> value_C r = 0 \<and> s' = c_mark_badge m ob (unat badge) s \<and>
        state_rel cfg m s' (use_badge (c_obj_name cfg ob) (unat badge) st) \<rbrace>"
    and "\<exists>cid st'. exec_action (OpDeclassify monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (unat badge)) st =
      Some (RetCap cid, st')"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  note mv = op_state_relD(1)[OF op]
  have b: "pd < 16" "ob < 32" using pd ob op_state_relD(7,8)[OF op] by simp_all
  note w = badge_word[OF badge]
  have fin: "state_rel cfg m (c_mark_badge m ob (unat badge) s) (use_badge (c_obj_name cfg ob) (unat badge) st)"
    by (rule use_badge_reaches[OF rel ob]) (use w in simp_all)
  have issue: "issue' m pd ob rs w \<bullet> (c_mark_badge m ob (unat badge) s)
      \<lbrace> \<lambda>Res r t. t = c_mark_badge m ob (unat badge) s \<and> status_C r = AGENTIC_NO_SPACE \<and> value_C r = 0 \<rbrace>" for rs w
    by (rule issue'_no_space) (use mv b full in simp_all)
  show "agentic_declassify' m pd ob badge \<bullet> s
    \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_NO_SPACE \<and> value_C r = 0 \<and> s' = c_mark_badge m ob (unat badge) s \<and>
        state_rel cfg m s' (use_badge (c_obj_name cfg ob) (unat badge) st) \<rbrace>"
    unfolding agentic_declassify'_def
    supply use_badge'_marks[OF mv b(2) badge unused, runs_to_vcg] issue[runs_to_vcg]
      has_buffer'_marked[OF mv b(1) op_state_relD(8)[OF op], runs_to_vcg]
    apply (runs_to_vcg (nosplit))
    using mon_validD(1)[OF mv] pd ob kind b mon_validD(4)[OF mv b(2)] buffer fin by (auto dest: leD)
  obtain ao orig where a: "m_objects st (c_obj_name cfg ob) = Some ao" "m_originals st (c_obj_name cfg ob) = Some orig"
    "o_kind ao = to_kind (kind_C (get_c_obj s m ob))" "valid_kind_word (kind_C (get_c_obj s m ob))"
    "\<And>b. 1 \<le> b \<Longrightarrow> b \<le> 255 \<Longrightarrow> b \<in> o_badges ao \<longleftrightarrow> badge_used_C (get_c_obj s m ob).[b] \<noteq> 0"
    by (rule object_known[OF rel ob]) blast
  have free: "badge_free st (c_obj_name cfg ob) (unat badge)" using badge_free_iff[OF a(1)] a(5) w unused by blast
  have k: "o_kind ao = Sanitiser" using a(3) kind_words(2)[OF a(4)] kind by simp
  have selected: "has_selected st (c_pd_name cfg pd) ao (Some (unat badge))"
    using has_buffer_badge[OF rel pd ob a(1) badge(2)] buffer by simp
  show "\<exists>cid st'. exec_action (OpDeclassify monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (unat badge)) st =
      Some (RetCap cid, st')"
    using model_declassifies(2)[OF a(1) k a(2) free _ pd_name_monitor[OF op pd] selected] w by fastforce
qed

theorem agentic_mint'_no_space:
  assumes rel: "state_rel cfg m s st" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and kind: "kind_C (get_c_obj s m ob) = AGENTIC_KIND_TOOL"
    and rs: "rs \<noteq> 0" "valid_rights_word rs"
    and badge: "badge \<noteq> 0" "badge \<le> 255" and unused: "badge_used_C (get_c_obj s m ob).[unat badge] = 0"
    and full: "64 \<le> slots_C (get_c_pd s m pd)"
    and buffer: "c_has_buffer s m pd (server_C (get_c_obj s m ob)) (UCAST(64 \<rightarrow> 32) badge)"
    and ao: "m_objects st (c_obj_name cfg ob) = Some ao" and p: "m_pds st (c_pd_name cfg pd) = Some p"
    and adm: "Write \<in> bits_to_rights rs \<or> Call \<in> bits_to_rights rs \<Longrightarrow> admits ao (p_taint p)"
  shows "agentic_mint' m pd ob rs badge \<bullet> s
    \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_NO_SPACE \<and> value_C r = 0 \<and> s' = c_mark_badge m ob (unat badge) s \<and>
        state_rel cfg m s' (use_badge (c_obj_name cfg ob) (unat badge) st) \<rbrace>"
    and "\<exists>cid st'. exec_action (OpMint monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs)
      (unat badge)) st = Some (RetCap cid, st')"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  note mv = op_state_relD(1)[OF op]
  have b: "pd < 16" "ob < 32" using pd ob op_state_relD(7,8)[OF op] by simp_all
  note w = badge_word[OF badge]
  have fin: "state_rel cfg m (c_mark_badge m ob (unat badge) s) (use_badge (c_obj_name cfg ob) (unat badge) st)"
    by (rule use_badge_reaches[OF rel ob]) (use w in simp_all)
  have issue: "issue' m pd ob rs w \<bullet> (c_mark_badge m ob (unat badge) s)
      \<lbrace> \<lambda>Res r t. t = c_mark_badge m ob (unat badge) s \<and> status_C r = AGENTIC_NO_SPACE \<and> value_C r = 0 \<rbrace>" for rs w
    by (rule issue'_no_space) (use mv b full in simp_all)
  have "pd_rel cfg (phantom_machine_state_'' s) (pd \<in> {}) pd (get_c_pd s m pd) p"
    using op_state_rel_pd[OF op pd] p by (metis option.inject)
  then have adm': "rs AND 2 \<noteq> 0 \<or> rs AND 4 \<noteq> 0 \<longrightarrow> admits ao (bits_to_label (c_lbl_name cfg) (taint_C (get_c_pd s m pd)))"
    using adm unfolding pd_rel_def by simp
  show "agentic_mint' m pd ob rs badge \<bullet> s
    \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_NO_SPACE \<and> value_C r = 0 \<and> s' = c_mark_badge m ob (unat badge) s \<and>
        state_rel cfg m s' (use_badge (c_obj_name cfg ob) (unat badge) st) \<rbrace>"
    unfolding agentic_mint'_def outbound_rights
    supply use_badge'_marks[OF mv b(2) badge unused, runs_to_vcg] issue[runs_to_vcg]
      admits'_marked[OF rel ob w[THEN conjunct1] w[THEN conjunct2, THEN conjunct1] ao, runs_to_vcg]
      valid_rights'_is[runs_to_vcg] has_buffer'_marked[OF mv b(1) op_state_relD(8)[OF op], runs_to_vcg]
    apply (runs_to_vcg (nosplit))
    using mon_validD(1)[OF mv] pd ob kind b mon_validD(4)[OF mv b(2)] rs adm' buffer fin
    by (auto simp: AGENTIC_NO_SPACE_def AGENTIC_OK_def dest: leD)
  obtain ao' orig where a: "m_objects st (c_obj_name cfg ob) = Some ao'" "m_originals st (c_obj_name cfg ob) = Some orig"
    "o_kind ao' = to_kind (kind_C (get_c_obj s m ob))"
    "\<And>b. 1 \<le> b \<Longrightarrow> b \<le> 255 \<Longrightarrow> b \<in> o_badges ao' \<longleftrightarrow> badge_used_C (get_c_obj s m ob).[b] \<noteq> 0"
    by (rule object_known[OF rel ob]) blast
  have eq: "ao' = ao" using ao a(1) by simp
  have free: "unat badge \<notin> o_badges ao" using a(4) w unused unfolding eq by blast
  have k: "o_kind ao = Tool" using a(3) kind_words(1) kind unfolding eq by simp
  have some: "bits_to_rights rs \<noteq> {}" using rs bits_to_rights_empty_iff[of rs] unfolding valid_rights_word_def by simp
  have "o_kind ao \<noteq> Buffer" "unat badge \<noteq> 0" using k w by simp_all
  moreover have "has_selected st (c_pd_name cfg pd) ao (Some (unat badge))"
    using has_buffer_badge[OF rel pd ob ao badge(2)] buffer by simp
  ultimately show "\<exists>cid st'. exec_action (OpMint monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs)
      (unat badge)) st = Some (RetCap cid, st')"
    using exec_mint[OF op_state_relD(4)[OF op] ao _ p pd_name_monitor[OF op pd] a(2) k _ free some _ adm] by blast
qed

section \<open>The theorems apply to a second witness\<close>

text \<open>
  The first witness has no sanitiser, so we use another reachable state with the same names. The
  domain \<open>d\<close> may only write to the buffer \<open>o\<close>. The server \<open>d1\<close> serves the buffer, a tool \<open>o1\<close> and
  a sanitiser \<open>o11\<close>, and carries the label \<open>l\<close>. The tool has the label \<open>l1\<close>, which is also all that
  it accepts.
\<close>

definition v_tool :: obj_state where
  "v_tool \<equiv> (w_object ''o1'' Tool {''l1''})\<lparr>o_clearance := Some {''l1''}\<rparr>"

definition v_san :: obj_state where
  "v_san \<equiv> w_object ''o11'' Sanitiser {}"

definition v_monitor :: "pd_state option \<Rightarrow> label \<Rightarrow> pd_id set \<Rightarrow> cap option \<Rightarrow> nat \<Rightarrow> monitor_state" where
  "v_monitor p l ps c n \<equiv> \<lparr>m_objects = [''o'' \<mapsto> w_buffer ''o'' ps '''', ''o1'' \<mapsto> v_tool, ''o11'' \<mapsto> v_san],
     m_pds = (Map.empty(''d'' := p))(monitor_pd \<mapsto> w_pd monitor_pd {} 3, ''d1'' \<mapsto> w_pd ''d1'' l 0),
     m_caps = ([1 \<mapsto> w_original 1 ''o'', 2 \<mapsto> w_original 2 ''o1'', 3 \<mapsto> w_original 3 ''o11''])(4 := c),
     m_originals = [''o'' \<mapsto> 1, ''o1'' \<mapsto> 2, ''o11'' \<mapsto> 3], m_next_id = n\<rparr>"

abbreviation "vc \<equiv> w_cap 1 ''o'' {Write} None"

definition v_state :: monitor_state where
  "v_state \<equiv> v_monitor (Some (w_pd ''d'' {} 1)) {''l''} {''d'', ''d1''} (Some vc) 5"

lemmas v_defs = w_defs v_tool_def v_san_def v_monitor_def

lemma v_reachable: "reachable v_state"
proof -
  let ?boot = "the (add_object v_san (the (add_object v_tool (the (add_object (w_object ''o'' Buffer {''l''}) init_state)))))"
  have n: "o_name (w_object x k l) = x" "o_name v_tool = ''o1''" "o_name v_san = ''o11''" for x k l
    by (simp_all add: w_object_def v_tool_def v_san_def)
  have "booted ?boot" by (intro boot_step booted_init) (simp_all add: n init_state_def)
  moreover have "?boot = v_monitor None {} {''d1''} None 4"
    by (auto simp: add_object_def init_state_def Let_def ensure_pd_def slot_defs v_defs fun_eq_iff numeral_eq_Suc)
  ultimately have r0: "reachable (v_monitor None {} {''d1''} None 4)" unfolding reachable_def by auto
  have "exec_action (OpTaint monitor_pd ''d1'' {''l''}) (v_monitor None {} {''d1''} None 4) =
      Some (RetLabel {''l''}, v_monitor None {''l''} {''d1''} None 4)"
    by (rule exec_via[OF _ leave_same_caps]) (simp_all add: w_exec v_defs upt_rec fun_eq_iff)
  note r1 = reachable_exec[OF r0 this]
  have b: "bounded (v_monitor None {''l''} {''d1''} None 4)" "bounded v_state"
    by (auto simp: bounded_def v_state_def v_monitor_def split: if_split_asm)
  have "exec_raw (OpGrant monitor_pd ''d'' ''o'' {Write}) (v_monitor None {''l''} {''d1''} None 4) = Some (RetCap 4, v_state)"
    unfolding v_state_def
    apply (simp add: w_exec v_defs upt_rec)
    apply (auto simp: fun_eq_iff)
    done
  moreover have "leave_servers (v_monitor None {''l''} {''d1''} None 4) v_state = v_state"
    by (rule leave_kept_caps[OF b]) (auto simp: v_state_def v_monitor_def w_original_def split: if_split_asm)
  ultimately show ?thesis by (rule reachable_exec[OF r1 exec_via])
qed

subsection \<open>The matching C state\<close>

definition v_plat :: plat_state where
  "v_plat \<equiv> \<lparr>plat_ok = True, plat_can_stop = True, plat_running = \<lambda>_. True, plat_contents = \<lambda>_. '''', plat_queue = \<lambda>_. [],
    plat_inflight = \<lambda>_. [], plat_access = \<lambda>ob pd. if pd = 0 \<and> ob = 0 then 2 else 0,
    plat_caps = \<lambda>pd sl. if pd = 0 \<and> sl = 1 then Some (0, 2, 0) else None\<rparr>"

definition v_c_tool :: agentic_object_C where
  "v_c_tool \<equiv> agentic_object_C AGENTIC_KIND_TOOL 2 2 1 (ARRAY _. 0) (ARRAY _. 0) 0 0"

definition v_c_san :: agentic_object_C where
  "v_c_san \<equiv> agentic_object_C AGENTIC_KIND_SANITISER 0 (-1) 1 (ARRAY _. 0) (ARRAY _. 0) 0 0"

definition v_c_state :: lifted_globals where
  "v_c_state \<equiv> undefined\<lparr>phantom_machine_state_'' := v_plat,
    heap_typing := ptr_force_type w_mon undefined,
    heap_agentic_cap_C := \<lambda>_. agentic_cap_C 1 0 2 2 0,
    heap_agentic_object_C := (\<lambda>_. w_c_buffer)(obj_ptr w_mon 1 := v_c_tool, obj_ptr w_mon 2 := v_c_san),
    dedicated_heap_agentic_pd_C := (\<lambda>_. agentic_pd_C 1 0 0 0 (ARRAY _. undefined))
      (pd_ptr w_mon 0 := agentic_pd_C 0 0 0 1 (ARRAY _. undefined)),
    dedicated_heap_agentic_monitor_C := \<lambda>_. agentic_monitor_C 2 3 (ARRAY _. undefined) (ARRAY _. undefined)\<rparr>"

lemma v_counts: "phantom_machine_state_'' v_c_state = v_plat" "pd_cnt v_c_state w_mon = 2" "obj_cnt v_c_state w_mon = 3"
  by (simp_all add: heap_agentic_monitor_C_def v_c_state_def)

lemma v_pds:
  "get_c_pd v_c_state w_mon 0 = caps_C_update (\<lambda>_. caps_C (get_c_pd v_c_state w_mon 0)) (agentic_pd_C 0 0 0 1 (ARRAY _. undefined))"
  "get_c_pd v_c_state w_mon 1 = caps_C_update (\<lambda>_. caps_C (get_c_pd v_c_state w_mon 1)) (agentic_pd_C 1 0 0 0 (ARRAY _. undefined))"
  using pd_ptr_eq_iff[of 1 0 w_mon] by (simp_all add: heap_agentic_pd_C_def v_c_state_def)

lemma v_pd_fields: "taint_C (get_c_pd v_c_state w_mon 0) = 0" "suspensions_C (get_c_pd v_c_state w_mon 0) = 0"
  "failed_C (get_c_pd v_c_state w_mon 0) = 0" "slots_C (get_c_pd v_c_state w_mon 0) = 1"
  "taint_C (get_c_pd v_c_state w_mon 1) = 1" "suspensions_C (get_c_pd v_c_state w_mon 1) = 0"
  "failed_C (get_c_pd v_c_state w_mon 1) = 0" "slots_C (get_c_pd v_c_state w_mon 1) = 0"
  by (subst v_pds, simp)+

lemma v_objs: "get_c_obj v_c_state w_mon 0 = w_c_buffer" "get_c_obj v_c_state w_mon 1 = v_c_tool"
  "get_c_obj v_c_state w_mon 2 = v_c_san"
  using obj_ptr_eq_iff[of 0 1 w_mon] obj_ptr_eq_iff[of 0 2 w_mon] obj_ptr_eq_iff[of 1 2 w_mon] by (simp_all add: v_c_state_def)

lemma v_cap: "heap_agentic_cap_C v_c_state q = agentic_cap_C 1 0 2 2 0"
  by (simp add: v_c_state_def)

lemmas v_reads = v_counts v_pd_fields v_objs v_cap

lemmas v_reads' = v_reads v_reads[simplified]

lemma v_look: "m_objects v_state ''o'' = Some (w_buffer ''o'' {''d'', ''d1''} '''')"
  "m_objects v_state ''o1'' = Some v_tool" "m_objects v_state ''o11'' = Some v_san"
  "m_pds v_state ''d'' = Some (w_pd ''d'' {} 1)" "m_pds v_state ''d1'' = Some (w_pd ''d1'' {''l''} 0)"
  "m_caps v_state 4 = Some vc" "m_next_id v_state = 5"
  "m_originals v_state ''o'' = Some 1" "m_originals v_state ''o1'' = Some 2" "m_originals v_state ''o11'' = Some 3"
  by (simp_all add: v_state_def v_monitor_def monitor_pd_def)

lemma v_cap_cases:
  assumes "m_caps v_state cid = Some c"
  shows "(cid \<in> {1, 2, 3} \<and> c_holder c = monitor_pd \<and> c_id c = cid \<and> c_badge c = None) \<or> (cid = 4 \<and> c = vc)"
  using assms by (auto simp: v_state_def v_monitor_def w_original_def split: if_split_asm)

lemma one_word: "(1 :: 32 word) \<le> x \<and> x \<le> 1 \<longleftrightarrow> x = 1" by unat_arith

lemma v_op: "op_state_rel w_cfg w_mon {} {} v_c_state v_state"
proof -
  have names: "caps_named v_state" "badge_owner v_state" "slot_order v_state"
  proof -
    have c: "c_id c = cid \<and> cid < 5 \<and> c_badge c = None \<and> (c_holder c \<noteq> monitor_pd \<longrightarrow> cid = 4)"
      if "m_caps v_state cid = Some c" for cid c
      using v_cap_cases[OF that] by (auto simp: w_cap_def)
    show "caps_named v_state" unfolding caps_named_def v_look using c by blast
    show "badge_owner v_state" unfolding badge_owner_def using c by fastforce
    show "slot_order v_state" unfolding slot_order_def using c by (metis less_irrefl option.inject)
  qed
  have two: "{pd :: 32 word. pd < 2} = {0, 1}" "{ob :: 32 word. ob < 3} = {0, 1, 2}" using word_cases by auto
  have doms: "dom (m_pds v_state) = insert monitor_pd (c_pd_name w_cfg ` {pd. pd < 2})"
    "dom (m_objects v_state) = c_obj_name w_cfg ` {ob. ob < 3}"
    unfolding two by (auto simp: w_names w_names[simplified] v_state_def v_monitor_def split: if_split_asm)
  have match: "cap_matches w_cfg v_state 0 1 (agentic_cap_C 1 0 2 2 0) vc"
    by (simp add: cap_matches_def w_cap_def w_names w_names[simplified] v_look w_rights)
  have one: "unat (slots_C (get_c_pd v_c_state w_mon 0)) = Suc 0" by (simp add: v_reads')
  have memory: "c_memory_rights v_c_state w_mon 0 0 = 2"
    unfolding c_memory_rights_def one by (simp add: Let_def v_reads')
  have slot: "pd = 0 \<and> sl = 1" if "pd < 2" "1 \<le> sl" "sl \<le> slots_C (get_c_pd v_c_state w_mon pd)" for pd sl
    using that word_cases(1)[of pd] one_word[of sl] by (auto simp: v_reads')
  have kernel: "kernel_rel {} w_mon v_c_state"
    unfolding kernel_rel_def v_counts Let_def
    apply (intro conjI allI impI)
    subgoal for pd sl using slot[of pd sl] by (simp add: v_reads' v_plat_def)
    subgoal for ob pd unfolding word_cases
      by (elim conjE disjE) (auto simp: v_reads' v_plat_def memory memory[simplified] v_c_tool_def v_c_san_def w_c_buffer_def)
    subgoal for ob pd unfolding word_cases
      by (elim conjE disjE) (auto simp: v_reads' v_plat_def memory memory[simplified] v_c_tool_def v_c_san_def w_c_buffer_def)
    done
  have l0: "bits_to_label f 0 = {}" for f by (simp add: bits_to_label_def)
  have pds: "\<exists>ap. m_pds v_state (c_pd_name w_cfg pd) = Some ap \<and>
      pd_rel w_cfg v_plat (pd \<in> {}) pd (get_c_pd v_c_state w_mon pd) ap" if "pd < 2" for pd
    using that unfolding word_cases by (elim disjE) (simp_all add: w_names w_names[simplified] v_look pd_rel_def v_reads'
      w_pd_def v_plat_def w_labels w_labels[simplified] l0)
  have less: "unat pd < 16 \<and> \<not> unat pd < 2" if "2 \<le> pd" "pd < 16" for pd :: "32 word" using that by unat_arith
  have im: "c_pd_name w_cfg ` {pd. pd < 2} = {''d'', ''d1''}" using w_names(1,2) unfolding two by auto
  have objs: "\<exists>ao. m_objects v_state (c_obj_name w_cfg ob) = Some ao \<and>
      obj_rel w_cfg v_plat 2 ob (get_c_obj v_c_state w_mon ob) ao" if "ob < 3" for ob
    using that unfolding obj_rel_def im unfolding word_cases
    by (elim disjE) (auto simp: v_reads' w_names w_names[simplified] v_look w_c_buffer_def v_c_tool_def v_c_san_def w_buffer_def
      v_tool_def v_san_def w_object_def a_store_def w_labels w_labels[simplified] less to_clearance_def to_server_def
      valid_kind_word_def v_plat_def l0)
  have slots: "let cc = get_c_cap v_c_state w_mon pd sl in
       object_C cc < 3 \<and> valid_rights_word (rights_C cc) \<and> valid_rights_word (issued_C cc) \<and> badge_C cc \<le> 255 \<and>
       (live_C cc \<noteq> 0 \<longrightarrow>
         ((badge_C cc = 0) \<longleftrightarrow> to_kind (kind_C (get_c_obj v_c_state w_mon (object_C cc))) \<in> {Buffer, Store}) \<and>
         (\<exists>cid ac. m_caps v_state cid = Some ac \<and> cap_matches w_cfg v_state pd sl cc ac))"
    if "pd < 2" "1 \<le> sl" "sl \<le> slots_C (get_c_pd v_c_state w_mon pd)" for pd sl
  proof -
    have e: "pd = 0" "sl = 1" using slot[OF that] by simp_all
    have "\<exists>cid ac. m_caps v_state cid = Some ac \<and> cap_matches w_cfg v_state 0 1 (agentic_cap_C 1 0 2 2 0) ac"
      using v_look(6) match by blast
    then show ?thesis unfolding e v_cap Let_def by (simp add: v_objs v_objs[simplified] w_rights w_c_buffer_def)
  qed
  have in_slots: "\<exists>pd < 2. \<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd v_c_state w_mon pd) \<and>
      live_C (get_c_cap v_c_state w_mon pd sl) \<noteq> 0 \<and> cap_matches w_cfg v_state pd sl (get_c_cap v_c_state w_mon pd sl) ac"
    if "m_caps v_state cid = Some ac" "c_holder ac \<noteq> monitor_pd" for cid ac
  proof -
    have "ac = vc" using v_cap_cases[OF that(1)] that(2) by blast
    moreover have "(0 :: 32 word) < 2" "(1 :: 32 word) \<le> 1" by simp_all
    moreover have "1 \<le> slots_C (get_c_pd v_c_state w_mon 0)" unfolding v_pd_fields by simp
    moreover have "live_C (agentic_cap_C 1 0 2 2 0) \<noteq> 0" by simp
    ultimately show ?thesis unfolding v_cap using match by blast
  qed
  show ?thesis
    unfolding op_state_rel_def v_counts
    apply (intro conjI kernel w_cfg_ok names doms)
    subgoal by (rule w_mon_valid[of _ undefined]) (simp add: v_c_state_def)
    subgoal by simp
    subgoal by simp
    subgoal by (intro allI impI) (rule pds)
    subgoal by (intro allI impI) (rule objs)
    subgoal by (intro allI impI, elim conjE) (rule slots)
    subgoal by (intro allI impI, elim conjE) (rule in_slots)
    done
qed

lemma v_state_rel: "state_rel w_cfg w_mon v_c_state v_state"
proof -
  have "queue_has_write v_state"
    unfolding queue_has_write_def by (auto simp: v_state_def v_defs split: if_split_asm)
  then show ?thesis
    using v_op reachable_core[OF v_reachable] unfolding state_rel_def core_inv_def by (blast intro: base_state_relI)
qed

subsection \<open>What the two operations do to it\<close>

text \<open>No badge selects a buffer in this state, so the domain needs none.\<close>

lemma v_no_range: "m_objects v_state x = Some ob \<Longrightarrow> o_selected_by ob = {}"
  by (auto simp: v_state_def v_defs a_store_def split: if_split_asm)

lemma v_selected: "has_selected v_state h v_san b" "has_selected v_state h v_tool b"
  using no_badge_selects v_no_range by blast+

lemma v_has_buffer: "c_has_buffer v_c_state w_mon pd srv b"
proof -
  have "badge_first_C (get_c_obj v_c_state w_mon i) = 0" for i
    by (simp add: v_c_state_def w_c_buffer_def v_c_tool_def v_c_san_def)
  then show ?thesis by (simp add: c_has_buffer_def c_lacks_buffer_def Let_def)
qed

lemma v_exec_declassify: "\<exists>st'. exec_action (OpDeclassify monitor_pd ''d'' ''o11'' 9) v_state = Some (RetCap 5, st') \<and>
    map_option c_rights (m_caps st' 5) = Some {Call}"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF v_state_rel]]
  have x: "o_kind v_san \<noteq> Buffer" "o_kind v_san = Sanitiser" "9 \<notin> o_badges v_san"
    by (simp_all add: v_san_def w_object_def a_store_def)
  show ?thesis
    using exec_declassify[OF op_state_relD(4)[OF op] v_look(3) x(1) v_look(4) _ v_look(10) x(2) _ x(3) v_selected(1) refl]
    by (simp add: v_look(7) issued_as_fields[OF v_look(3,4)] monitor_pd_def)
qed

lemma v_exec_mint: "\<exists>st'. exec_action (OpMint monitor_pd ''d'' ''o1'' {Write, Call} 9) v_state = Some (RetCap 5, st') \<and>
    map (\<lambda>cid. map_option c_rights (m_caps st' cid)) [4, 5] = [Some {}, Some {}]"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF v_state_rel]]
  have x: "o_kind v_tool \<noteq> Buffer" "o_kind v_tool = Tool" "9 \<notin> o_badges v_tool" "o_label v_tool = {''l1''}"
    "admits v_tool l \<longleftrightarrow> l \<subseteq> {''l1''}" for l
    by (simp_all add: v_tool_def w_object_def a_store_def admits_def eff_clearance_def)
  let ?new = "issued_as ''d'' ''o1'' {Write, Call} 9 2 v_state"
  let ?p = "w_pd ''d'' {} 1"
  note new = issued_as_fields[OF v_look(2,4), of "{Write, Call}" 9 2, unfolded v_look(7)]
  have exec: "exec_action (OpMint monitor_pd ''d'' ''o1'' {Write, Call} 9) v_state = Some (RetCap 5, tainted ''d'' {''l1''} ?new)"
    using exec_mint[OF op_state_relD(4)[OF op] v_look(2) x(1) v_look(4) _ v_look(9) x(2) _ x(3) _ v_selected(2), of "{Write, Call}"]
    by (simp add: v_look(7) x monitor_pd_def w_pd_def)
  let ?c = "\<lparr>c_id = 5, c_slot = Suc (p_slots ?p), c_holder = ''d'', c_obj = ''o1'', c_rights = {Write, Call},
    c_issued = {Write, Call}, c_badge = Some 9, c_parent = Some 2\<rparr>"
  have rel: "\<exists>s. state_rel w_cfg w_mon s ?new"
  proof -
    have "state_rel w_cfg w_mon (c_issue w_mon 0 1 6 (of_nat 9) (c_mark_badge w_mon 1 9 v_c_state))
        (issued_as (c_pd_name w_cfg 0) (c_obj_name w_cfg 1) (bits_to_rights 6) 9 2 v_state)"
      by (rule issue_reaches[OF v_state_rel, where ao = v_tool and p = ?p])
        (simp_all add: v_reads' w_names w_names[simplified] v_look x w_rights v_c_tool_def w_pd_def)
    then show ?thesis unfolding w_names w_rights by blast
  qed
  then obtain s where rel: "state_rel w_cfg w_mon s ?new" by blast
  have p: "m_pds ?new ''d'' = Some (?p\<lparr>p_slots := Suc (p_slots ?p)\<rparr>)" unfolding new by simp
  have caps: "m_caps ?new 4 = Some vc" "m_caps ?new 5 = Some ?c" unfolding new using v_look(6) by simp_all
  have cap_cases: "c_holder c = monitor_pd \<or> cid = 4 \<and> c = vc \<or> cid = 5 \<and> c = ?c" if "m_caps ?new cid = Some c" for cid c
    using that v_cap_cases[of cid c] unfolding new by (auto split: if_split_asm)
  have objs: "m_objects ?new ''o'' = Some (w_buffer ''o'' {''d'', ''d1''} '''')"
    "m_objects ?new ''o1'' = Some (v_tool\<lparr>o_badges := insert 9 (o_badges v_tool)\<rparr>)"
    unfolding new using v_look by simp_all
  have out: "ruled_out ''d'' {''l1''} ?new = {4}"
  proof -
    have "cid = 4" if "cid \<in> ruled_out ''d'' {''l1''} ?new" for cid
    proof -
      from that obtain c ob where c: "m_caps ?new cid = Some c" "c_holder c = ''d''"
        "m_objects ?new (c_obj c) = Some ob" "\<not> admits ob {''l1''}" unfolding ruled_out_def by blast
      show ?thesis using cap_cases[OF c(1)] c(2-) by (elim disjE) (auto simp: monitor_pd_def objs x)
    qed
    moreover have "4 \<in> ruled_out ''d'' {''l1''} ?new"
      unfolding ruled_out_def using caps(1) objs(1) by (auto simp: w_cap_def w_admits)
    ultimately show ?thesis by blast
  qed
  let ?t = "do_taint ''d'' {''l1''} ?new"
  have t: "?t = cut_caps ''d'' {4} (raise ''d'' {''l1''} ?new)"
    using do_taint_cut_caps[OF base_state_rel_cut_inv[OF state_rel_base[OF rel]] state_rel_flow[OF rel] p, of "{''l1''}"]
    by (simp add: monitor_pd_def w_pd_def out)
  have tcaps: "m_caps ?t cid = (if cid = 4 then map_option disarm (m_caps ?new cid) else m_caps ?new cid)" for cid
    unfolding t cut_caps_cap by simp
  have b: "bounded ?new" using op_state_relD(4)[OF base_state_rel_op[OF state_rel_base[OF rel]]] by (rule caps_namedD(2))
  have bt: "bounded ?t" using b unfolding bounded_def tcaps by (auto simp: t cut_caps_def split: if_split_asm)
  have live: "vc \<in> set (live_caps ?new)" unfolding set_live_caps[OF b] using caps(1) by blast
  have "\<not> has_rw_cap ?t ''d'' ''o''"
  proof
    assume "has_rw_cap ?t ''d'' ''o''"
    then obtain cid c where c: "m_caps ?t cid = Some c" "c_holder c = ''d''" "c_obj c = ''o''"
      "Read \<in> c_rights c \<or> Write \<in> c_rights c" unfolding has_rw_cap_iff[OF bt] by (elim exE conjE)
    obtain c0 where c0: "m_caps ?new cid = Some c0" "c = (if cid = 4 then disarm c0 else c0)"
      by (rule cut_caps_capD[OF c(1)[unfolded t], unfolded singleton_iff raise_same])
    show False using cap_cases[OF c0(1)] c(2-4) unfolding c0(2)
      by (elim disjE) (simp_all add: w_cap_def monitor_pd_def split: if_split_asm)
  qed
  then have lost: "lost_buffer ?new ?t ''d'' ''d1''"
    unfolding lost_buffer_def
    by (intro conjI bexI[OF _ live]) (simp_all add: objs(1) monitor_pd_def w_cap_def w_buffer_def w_object_def)
  have "\<exists>ob. m_objects ?t ''o1'' = Some ob \<and> o_kind ob = Tool \<and> o_server ob = Some ''d1''"
    unfolding t cut_caps_object raise_same objs by (simp add: cut_obj_def v_tool_def w_object_def)
  then have "cut_off ?new ?t ?c" using lost unfolding cut_off_def by (elim exE conjE) simp
  then have five: "m_caps (tainted ''d'' {''l1''} ?new) 5 = Some (?c\<lparr>c_rights := {}\<rparr>)"
    unfolding tainted_def leave_caps tcaps caps by (simp add: cut_client_def)
  have "\<exists>c. m_caps (tainted ''d'' {''l1''} ?new) 4 = Some c \<and> c_rights c = {}"
    unfolding tainted_def leave_caps tcaps caps by (simp add: cut_client_def w_cap_def)
  then have "map (\<lambda>cid. map_option c_rights (m_caps (tainted ''d'' {''l1''} ?new) cid)) [4, 5] = [Some {}, Some {}]"
    using five by (elim exE conjE) simp
  then show ?thesis by (intro exI conjI) (rule exec)
qed

text \<open>
  A mint with call on the tool gives the domain the label \<open>l1\<close>. It may then no longer write to the
  buffer, which was all it had from the server. So the server is cut off, and the new capability
  loses both its rights at once. The C code and the model agree on this.
\<close>

theorem mint_and_declassify_witness:
  "\<exists>cfg m s st st1 st2 st3. reachable st \<and> state_rel cfg m s st \<and>
    (agentic_mint' m 0 1 6 9 \<bullet> s \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and> state_rel cfg m s' st1 \<rbrace>) \<and>
    map (\<lambda>cid. map_option c_rights (m_caps st cid)) [4, 5] = [Some {Write}, None] \<and>
    map (\<lambda>cid. map_option c_rights (m_caps st1 cid)) [4, 5] = [Some {}, Some {}] \<and>
    (agentic_mint' m 1 1 6 9 \<bullet> s \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_DENIED \<and> state_rel cfg m s' st2 \<rbrace>) \<and>
    m_caps st2 = m_caps st \<and> badge_free st (c_obj_name cfg 1) 9 \<and> \<not> badge_free st2 (c_obj_name cfg 1) 9 \<and>
    (agentic_declassify' m 0 2 9 \<bullet> s \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and> state_rel cfg m s' st3 \<rbrace>) \<and>
    map_option c_rights (m_caps st3 5) = Some {Call}"
proof -
  have x: "admits v_tool l \<longleftrightarrow> l \<subseteq> {''l1''}" "o_badges v_tool = {}" for l
    by (simp_all add: v_tool_def w_object_def a_store_def admits_def eff_clearance_def)
  obtain st1 where st1: "exec_action (OpMint monitor_pd ''d'' ''o1'' {Write, Call} 9) v_state = Some (RetCap 5, st1)"
    "map (\<lambda>cid. map_option c_rights (m_caps st1 cid)) [4, 5] = [Some {}, Some {}]" using v_exec_mint by (elim exE conjE)
  obtain st3 where st3: "exec_action (OpDeclassify monitor_pd ''d'' ''o11'' 9) v_state = Some (RetCap 5, st3)"
    "map_option c_rights (m_caps st3 5) = Some {Call}" using v_exec_declassify by (elim exE conjE)
  let ?st2 = "use_badge ''o1'' 9 v_state"
  have mint: "agentic_mint' w_mon 0 1 6 9 \<bullet> v_c_state
      \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and> state_rel w_cfg w_mon s' st1 \<rbrace>"
    by (rule runs_to_weaken[OF agentic_mint'_refines[OF v_state_rel, where ao = v_tool and p = "w_pd ''d'' {} 1"]])
      (auto simp: v_has_buffer v_reads' v_plat_def v_c_tool_def w_rights w_names w_names[simplified] v_look x w_pd_def st1(1)
        split: exception_or_result_splits)
  have denied: "agentic_mint' w_mon 1 1 6 9 \<bullet> v_c_state
      \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_DENIED \<and> state_rel w_cfg w_mon s' ?st2 \<rbrace>"
  proof -
    have "state_rel w_cfg w_mon (c_mark_badge w_mon 1 9 v_c_state) (use_badge (c_obj_name w_cfg 1) 9 v_state)"
      by (rule use_badge_reaches[OF v_state_rel]) (simp_all add: v_reads')
    then show ?thesis
      by (intro runs_to_weaken[OF agentic_mint'_denied[OF v_state_rel, where ao = v_tool and p = "w_pd ''d1'' {''l''} 0"]])
        (auto simp: v_reads' v_c_tool_def w_rights w_names w_names[simplified] v_look x w_pd_def
          split: exception_or_result_splits)
  qed
  have declassify: "agentic_declassify' w_mon 0 2 9 \<bullet> v_c_state
      \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and> state_rel w_cfg w_mon s' st3 \<rbrace>"
    by (rule runs_to_weaken[OF agentic_declassify'_refines[OF v_state_rel]])
      (auto simp: v_has_buffer v_reads' v_plat_def v_c_san_def w_names w_names[simplified] st3(1) split: exception_or_result_splits)
  have badges: "badge_free v_state ''o1'' 9" "\<not> badge_free ?st2 ''o1'' 9"
    by (simp_all add: badge_free_def use_badge_def v_look x)
  have before: "map (\<lambda>cid. map_option c_rights (m_caps v_state cid)) [4, 5] = [Some {Write}, None]"
    by (simp add: v_state_def v_monitor_def w_cap_def)
  show ?thesis
    apply (rule exI[of _ w_cfg], rule exI[of _ w_mon], rule exI[of _ v_c_state], rule exI[of _ v_state], rule exI[of _ st1],
        rule exI[of _ ?st2], rule exI[of _ st3])
    unfolding w_names
    by (intro conjI v_reachable v_state_rel mint before st1(2) denied badges declassify st3(2)) simp
qed

end
