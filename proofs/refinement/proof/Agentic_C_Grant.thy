(*
 * agentic_grant does what the abstract model does when every platform call succeeds and the holder has
 * a slot left. The theory also covers the requests that it refuses, and applies the results to a state
 * in which a buffer changes hands.
 *)

theory Agentic_C_Grant
  imports Agentic_C_Grant_Order
begin

section \<open>Issuing a capability to memory\<close>

text \<open>
  As @{thm [source] issue_refines}, but for every kind of object. A capability to memory has no badge.
  If it lets the holder read or write a buffer, the mapping of the holder still has to be settled.
\<close>

lemma issue_any_refines:
  assumes rel: "op_state_rel cfg m D P s st" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and room: "slots_C (get_c_pd s m pd) < 64" and rs: "valid_rights_word rs"
    and badge: "badge \<le> 255" "badge = 0 \<longleftrightarrow> to_kind (kind_C (get_c_obj s m ob)) \<in> {Buffer, Store}"
    and fresh: "\<And>cid c. badge \<noteq> 0 \<Longrightarrow> m_caps st cid = Some c \<Longrightarrow> c_obj c = c_obj_name cfg ob \<Longrightarrow> c_badge c \<noteq> Some (unat badge)"
    and orig: "m_originals st (c_obj_name cfg ob) = Some orig"
    and P': "to_kind (kind_C (get_c_obj s m ob)) = Buffer \<Longrightarrow> rs AND MASK_RW \<noteq> 0 \<Longrightarrow> (pd, ob) \<in> P'" "P \<subseteq> P'"
  shows "op_state_rel cfg m D P' (c_issue m pd ob rs badge s)
    (snd (new_cap (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs)
      (if badge = 0 then None else Some (unat badge)) orig st))"
    (is "op_state_rel cfg m D P' ?t ?st")
proof -
  let ?n = "slots_C (get_c_pd s m pd)" and ?pd = "c_pd_name cfg pd" and ?ob = "c_obj_name cfg ob"
  let ?sl = "?n + 1" and ?cc = "agentic_cap_C 1 ob rs rs badge" and ?cid = "m_next_id st"
  let ?b = "if badge = 0 then None else Some (unat badge)"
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
    c_issued = bits_to_rights rs, c_badge = ?b, c_parent = Some orig\<rparr>"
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
  have rights: "c_memory_rights ?t m q x = c_memory_rights s m q x"
    if q: "q < pd_cnt s m" and x: "x \<noteq> ob \<or> q \<noteq> pd \<or> rs AND MASK_RW = 0" for q x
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
        unfolding c_memory_rights_upto.simps last new_slot using x True by (auto simp: Let_def)
      finally show ?thesis using old True by (simp add: c_memory_rights_def)
    next
      case False
      then show ?thesis using old by (simp add: c_memory_rights_def slots[OF q])
    qed
  qed
  have kernel: "kernel_rel P' m ?t"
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
        "q \<noteq> server_C (get_c_obj s m x)" "(q, x) \<notin> P'" by simp_all
    have "x \<noteq> ob \<or> q \<noteq> pd \<or> rs AND MASK_RW = 0" using x(3,5) P'(1) by blast
    moreover have "(q, x) \<notin> P" using x(5) P'(2) by blast
    ultimately show ?case using r(2) x rights[OF x(2)] unfolding kernel_rel_def Let_def by simp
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
        then show ?thesis using fresh[of i c] c(3-5) by (simp split: if_splits)
      next
        assume "c = ?c" "m_caps st j = Some d"
        then show ?thesis using fresh[of j d] c(3-5) by (simp split: if_splits)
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
  have new: "cap_matches cfg st pd ?sl ?cc ?c" using orig by (simp add: cap_matches_def)
  have new_cap: "m_caps ?st ?cid = Some ?c" unfolding st by simp
  show ?thesis
    unfolding op_state_rel_def mon matches
  proof (intro conjI)
    show "mon_valid ?t m" "kernel_rel P' m ?t" "c_cfg_ok cfg" by (fact mon(1) kernel r(3))+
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
        show ?thesis unfolding e new_slot Let_def using ob rs badge ex by simp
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

text \<open>What issuing and mapping a buffer do to the C state.\<close>

definition c_give :: "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> bool \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_give m pd ob rs maps s = (let t = c_issue m pd ob rs 0 s in
    if maps then c_set_mapping m pd ob 1 (c_memory_rights t m pd ob) t else t)"

lemma give_refines:
  assumes rel: "op_state_rel cfg m D {} s st" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and kind: "to_kind (kind_C (get_c_obj s m ob)) \<in> {Buffer, Store}"
    and room: "slots_C (get_c_pd s m pd) < 64" and rs: "valid_rights_word rs"
    and orig: "m_originals st (c_obj_name cfg ob) = Some orig"
    and maps: "maps \<longleftrightarrow> to_kind (kind_C (get_c_obj s m ob)) = Buffer \<and> rs AND MASK_RW \<noteq> 0"
  shows "op_state_rel cfg m D {} (c_give m pd ob rs maps s)
    (issue (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs) None orig st)"
proof -
  let ?t = "c_issue m pd ob rs 0 s"
  let ?st = "snd (new_cap (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs) None orig st)"
  obtain ao where ao: "m_objects st (c_obj_name cfg ob) = Some ao"
    "obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) ob (get_c_obj s m ob) ao" by (rule op_state_rel_obj[OF rel ob])
  have k: "o_kind ao = to_kind (kind_C (get_c_obj s m ob))" using ao(2) unfolding obj_rel_def by simp
  have obj: "m_objects ?st (c_obj_name cfg ob) = Some ao" using ao(1) by (simp add: new_cap_def use_slot_def Let_def split: option.split)
  have rw: "Read \<in> bits_to_rights rs \<or> Write \<in> bits_to_rights rs \<longleftrightarrow> rs AND MASK_RW \<noteq> 0" by (rule bits_to_rights_rw_iff[symmetric])
  have issued: "op_state_rel cfg m D (if maps then {(pd, ob)} else {}) ?t ?st"
    using issue_any_refines[OF rel pd ob room rs, of 0 orig "if maps then {(pd, ob)} else {}"] kind orig maps by simp
  show ?thesis
  proof (cases maps)
    case True
    have "op_state_rel cfg m D ({(pd, ob)} - {(pd, ob)}) (c_set_mapping m pd ob 1 (c_memory_rights ?t m pd ob) ?t)
      (?st\<lparr>m_objects := (m_objects ?st)(c_obj_name cfg ob \<mapsto>
        ao\<lparr>o_mapped := (if (1 :: 8 word) = 0 then o_mapped ao - {c_pd_name cfg pd} else insert (c_pd_name cfg pd) (o_mapped ao))\<rparr>)\<rparr>)"
      by (rule set_mapping_refines) (use issued True pd ob obj in simp_all)
    moreover have "issue (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs) None orig st =
        ?st\<lparr>m_objects := (m_objects ?st)(c_obj_name cfg ob \<mapsto> ao\<lparr>o_mapped := insert (c_pd_name cfg pd) (o_mapped ao)\<rparr>)\<rparr>"
      using True maps rw k obj by (simp add: issue_def map_buffer_if_rw_def)
    ultimately show ?thesis using True by (simp add: c_give_def Let_def)
  next
    case False
    then have "issue (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs) None orig st = ?st"
      using maps rw k obj by (auto simp: issue_def map_buffer_if_rw_def)
    then show ?thesis using issued False by (simp add: c_give_def Let_def)
  qed
qed

section \<open>\<open>map_grant\<close>\<close>

lemma map_grant'_ok:
  assumes mv: "mon_valid s m" and b: "pd < 16" "ob < 32" and slots: "slots_C (get_c_pd s m pd) \<le> 64"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "map_grant' m pd ob sl \<bullet> s \<lbrace> \<lambda>Res r t. r = sint AGENTIC_OK \<and>
    t = c_set_mapping m pd ob 1 (c_memory_rights s m pd ob) s \<rbrace>"
proof -
  have eq: "heap_agentic_monitor_C_map m
      (\<lambda>_. objects_C_update (fupdate (unat ob) (mapped_C_update (\<lambda>a. Arrays.update a (unat pd) 1)))
        (heap_agentic_monitor_C t m)) t = c_set_mapping m pd ob 1 acc s"
    if "t = s\<lparr>phantom_machine_state_'' := plat_do_map pd ob acc (phantom_machine_state_'' s)\<rparr>" for t acc
    unfolding monitor_map_one_object[OF b(2)] that c_set_mapping_def ..
  show ?thesis
    unfolding map_grant'_def
    supply memory_rights'_spec[OF mv b(1) slots, runs_to_vcg] agentic_plat_map'_ok[OF pok, runs_to_vcg]
    apply runs_to_vcg
    using b mon_validD(1)[OF mv] eq by (auto simp: AGENTIC_OK_def)
qed

section \<open>\<open>give_memory\<close>\<close>

lemma maps_iff: "kind_C obc = AGENTIC_KIND_BUFFER \<longleftrightarrow> to_kind (kind_C obc) = Buffer"
  by (auto simp: to_kind_def AGENTIC_KIND_BUFFER_def AGENTIC_KIND_STORE_def AGENTIC_KIND_TOOL_def
      AGENTIC_KIND_SANITISER_def split: if_splits)

lemma rights_bits:
  "rs AND SCAST(32 signed \<rightarrow> 32) (AGENTIC_RIGHT_READ OR AGENTIC_RIGHT_WRITE) \<noteq> 0 \<longleftrightarrow> rs AND MASK_RW \<noteq> 0"
  "rs AND SCAST(32 signed \<rightarrow> 32) AGENTIC_RIGHT_READ \<noteq> 0 \<longleftrightarrow> Read \<in> bits_to_rights rs"
  "rs AND SCAST(32 signed \<rightarrow> 32) AGENTIC_RIGHT_WRITE \<noteq> 0 \<longleftrightarrow> Write \<in> bits_to_rights rs"
  by (simp_all add: mask_consts_eq)

lemma c_give_frames [simp]:
  "mon_valid (c_give m pd ob rs maps s) m = mon_valid s m"
  "pd_cnt (c_give m pd ob rs maps s) m = pd_cnt s m"
  "obj_cnt (c_give m pd ob rs maps s) m = obj_cnt s m"
  "label_C (get_c_obj (c_give m pd ob rs maps s) m x) = label_C (get_c_obj s m x)"
  "plat_ok (phantom_machine_state_'' (c_give m pd ob rs maps s)) = plat_ok (phantom_machine_state_'' s)"
  by (simp_all add: c_give_def c_set_mapping_def Let_def plat_do_map_def)

text \<open>A domain that the model knows is a domain of the C code.\<close>

lemma known_domain:
  assumes rel: "state_rel cfg m t su" and pd: "pd < 16" and known: "m_pds su (c_pd_name cfg pd) \<noteq> None"
  shows "pd < pd_cnt t m"
  using no_domain_name(1)[OF rel _ pd] known by blast

lemma give_memory'_refines:
  assumes rel: "state_rel cfg m s st" and pok: "plat_ok (phantom_machine_state_'' s)"
    and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and kind: "to_kind (kind_C (get_c_obj s m ob)) \<in> {Buffer, Store}"
    and rs: "valid_rights_word rs" "Call \<notin> bits_to_rights rs"
    and room: "slots_C (get_c_pd s m pd) < 64"
    and ao: "m_objects st (c_obj_name cfg ob) = Some ao" and p: "m_pds st (c_pd_name cfg pd) = Some p"
    and orig: "m_originals st (c_obj_name cfg ob) = Some orig"
    and adm: "Write \<in> bits_to_rights rs \<Longrightarrow> admits ao (p_taint p)"
    and maps: "maps \<noteq> 0 \<longleftrightarrow> to_kind (kind_C (get_c_obj s m ob)) = Buffer \<and> rs AND MASK_RW \<noteq> 0"
    and client: "o_kind ao = Buffer \<Longrightarrow> Read \<in> bits_to_rights rs \<or> Write \<in> bits_to_rights rs \<Longrightarrow>
      c_pd_name cfg pd \<in> server_set ao \<or> o_mapped ao - server_set ao \<subseteq> {c_pd_name cfg pd}"
    and s2: "s2 = issue (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs) None orig st"
  shows "cut_inv s2 \<and> inv_flow_admissible s2 \<and>
    (give_memory' m pd ob rs maps \<bullet> s \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and>
      unat (value_C r) = Suc (p_slots p) \<and> plat_ok (phantom_machine_state_'' s') \<and>
      state_rel cfg m s' (if Read \<in> bits_to_rights rs then tainted (c_pd_name cfg pd) (o_label ao) s2 else s2) \<rbrace>)"
proof -
  let ?h = "c_pd_name cfg pd" and ?x = "c_obj_name cfg ob" and ?rs = "bits_to_rights rs"
  note base = state_rel_base[OF rel]
  note op = base_state_rel_op[OF base]
  note r = op_state_relD[OF op]
  have b: "pd < 16" "ob < 32" using pd ob r(7,8) by simp_all
  have h: "?h \<noteq> monitor_pd" by (rule pd_name_monitor[OF op pd])
  have prel: "pd_rel cfg (phantom_machine_state_'' s) (pd \<in> {}) pd (get_c_pd s m pd) p"
    using op_state_rel_pd[OF op pd] p by (metis option.inject)
  have lab: "o_label ao = bits_to_label (c_lbl_name cfg) (label_C (get_c_obj s m ob))"
    using op_state_rel_obj[OF op ob] ao unfolding obj_rel_def by (metis option.inject)
  let ?i = "c_issue m pd ob rs 0 s" and ?g = "c_give m pd ob rs (maps \<noteq> 0) s"
  have fin: "state_rel cfg m ?g s2"
  proof -
    have "op_state_rel cfg m {} {} ?g s2" unfolding s2 by (rule give_refines[OF op pd ob kind room rs(1) orig maps])
    moreover have "core_inv s2"
      unfolding s2 by (rule issue_original[OF state_rel_core_inv[OF rel] h p ao orig]) (use rs(2) adm client in auto)
    moreover have "queue_has_write s2"
      unfolding s2 by (rule issue_queue[OF r(4) ao p base_state_rel_parts(4)[OF base]])
    ultimately show ?thesis unfolding state_rel_def core_inv_def by (blast intro: base_state_relI)
  qed
  have slot: "unat (UCAST(32 \<rightarrow> 64) (slots_C (get_c_pd s m pd) + 1)) = Suc (p_slots p)"
    using prel slot_word[OF room] unfolding pd_rel_def by simp
  have islots: "slots_C (get_c_pd ?i m pd) \<le> 64"
  proof -
    have "slots_C (get_c_pd ?i m pd) = slots_C (get_c_pd s m pd) + 1" by (simp add: c_issue_def Let_def)
    then show ?thesis using room by unat_arith
  qed
  have mi: "mon_valid ?i m" "plat_ok (phantom_machine_state_'' ?i)" using r(1) pok by simp_all
  have map: "map_grant' m pd ob sl \<bullet> ?i \<lbrace> \<lambda>Res r t. r = sint AGENTIC_OK \<and> t = ?g \<rbrace>" if "maps \<noteq> 0" for sl
    by (rule runs_to_weaken[OF map_grant'_ok[OF mi(1) b islots mi(2)]])
      (use that in \<open>auto simp: c_give_def Let_def split: exception_or_result_splits\<close>)
  have none: "?i = ?g" if "maps = 0" using that by (simp add: c_give_def Let_def)
  have gpd: "pd < pd_cnt ?g m" and gok: "plat_ok (phantom_machine_state_'' ?g)" and gmv: "mon_valid ?g m"
    using pd pok r(1) by simp_all
  let ?end = "if Read \<in> ?rs then tainted ?h (o_label ao) s2 else s2"
  have raise: "raise_taint' m pd (label_C (get_c_obj s m ob)) \<bullet> ?g \<lbrace> \<lambda>Res r t. r = 1 \<and>
      plat_ok (phantom_machine_state_'' t) \<and> state_rel cfg m t (tainted ?h (o_label ao) s2) \<rbrace>"
    by (rule runs_to_weaken[OF raise_taint'_refines[OF fin gpd gok]])
      (use lab in \<open>auto split: exception_or_result_splits\<close>)
  have fin': "end' m pd 0 1 \<bullet> t \<lbrace> \<lambda>Res r t'. r = 1 \<and> t' = t \<rbrace>"
    if t: "state_rel cfg m t su" "plat_ok (phantom_machine_state_'' t)" "m_pds su ?h \<noteq> None" for t su
  proof -
    note baset = state_rel_base[OF t(1)]
    have pdt: "pd < pd_cnt t m" by (rule known_domain[OF t(1) b(1) t(3)])
    note d = base_state_rel_pdD(2,3)[OF baset pdt]
    show ?thesis
      by (rule runs_to_weaken[OF end'_ok[OF op_state_relD(1)[OF base_state_rel_op[OF baset]] b(1) _ d(2) t(2)]])
        (use d(1) in \<open>auto split: exception_or_result_splits\<close>)
  qed
  have pd2: "m_pds s2 ?h \<noteq> None" unfolding s2 using issue_fields(4)[OF ao p, of ?rs None orig] by simp
  have pd3: "m_pds (tainted ?h (o_label ao) s2) ?h \<noteq> None"
    using pd2 h unfolding tainted_def leave_fields
      do_taint_cut_caps[OF base_state_rel_cut_inv[OF state_rel_base[OF fin]] state_rel_flow[OF fin] option.collapse[symmetric, OF pd2] h]
    by (simp add: raise_def)
  define ready where "ready t \<longleftrightarrow> plat_ok (phantom_machine_state_'' t) \<and> (\<exists>su. state_rel cfg m t su \<and> m_pds su ?h \<noteq> None)" for t
  have stop: "end' m pd 0 w \<bullet> t \<lbrace> \<lambda>Res r t'. r = 1 \<and> t' = t \<rbrace>" if "w = 1" "ready t" for w t
    using that fin' unfolding ready_def by blast
  have go: "ready ?g" using fin gok pd2 unfolding ready_def by blast
  have raise': "raise_taint' m pd ls \<bullet> t \<lbrace> \<lambda>Res r t. r = 1 \<and> ready t \<and> plat_ok (phantom_machine_state_'' t) \<and>
      state_rel cfg m t (tainted ?h (o_label ao) s2) \<rbrace>" if "ls = label_C (get_c_obj s m ob)" "t = ?g" for ls t
    unfolding that by (rule runs_to_weaken[OF raise])
      (use pd3 in \<open>auto simp: ready_def split: exception_or_result_splits\<close>)
  have words: "AGENTIC_OK \<noteq> AGENTIC_CLEANUP_FAILED" by (simp add: AGENTIC_OK_def AGENTIC_CLEANUP_FAILED_def)
  have run: "give_memory' m pd ob rs maps \<bullet> s \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and>
      unat (value_C r) = Suc (p_slots p) \<and> plat_ok (phantom_machine_state_'' s') \<and> state_rel cfg m s' ?end \<rbrace>"
    unfolding give_memory'_def rights_bits
    supply issue'_done[OF r(1) b(1) room pok, runs_to_vcg] map[runs_to_vcg] raise'[runs_to_vcg] stop[runs_to_vcg]
    apply (runs_to_vcg (nosplit))
    using mon_validD(1)[OF gmv] b slot fin gok go words none
    by auto
  show ?thesis using run base_state_rel_cut_inv[OF state_rel_base[OF fin]] state_rel_flow[OF fin] by simp
qed

section \<open>Granting memory\<close>

text \<open>
  A request that passes the first checks. \<open>now\<close> is the model's state once the buffer has changed hands,
  and \<open>mid t\<close> says that the C code has got as far as that.
\<close>

locale grant_call =
  fixes cfg m s st pd ob rs ao p orig
  assumes rel: "state_rel cfg m s st" and pok: "plat_ok (phantom_machine_state_'' s)"
    and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and kind: "to_kind (kind_C (get_c_obj s m ob)) \<in> {Buffer, Store}"
    and rs: "rs \<noteq> 0" "valid_rights_word rs" "Call \<notin> bits_to_rights rs"
    and ao: "m_objects st (c_obj_name cfg ob) = Some ao" and p: "m_pds st (c_pd_name cfg pd) = Some p"
    and orig: "m_originals st (c_obj_name cfg ob) = Some orig"
begin

abbreviation "h \<equiv> c_pd_name cfg pd"
abbreviation "x \<equiv> c_obj_name cfg ob"
abbreviation "rights \<equiv> bits_to_rights rs"
abbreviation "s1 \<equiv> client_step x h rights ao st"
abbreviation "now \<equiv> leave_servers st s1"
abbreviation "s2 \<equiv> issue h x rights None orig now"
abbreviation "maps \<equiv> to_kind (kind_C (get_c_obj s m ob)) = Buffer \<and> rs AND MASK_RW \<noteq> 0"

definition mid :: "lifted_globals \<Rightarrow> bool" where
  "mid t \<longleftrightarrow> plat_ok (phantom_machine_state_'' t) \<and> same_tables m ob s t \<and> state_rel cfg m t now"

lemmas op = base_state_rel_op[OF state_rel_base[OF rel]]
lemmas core = state_rel_core_inv[OF rel]
lemmas mv = op_state_relD(1)[OF op]
lemmas mon = pd_name_monitor[OF op pd]

lemma b: "pd < 16" "ob < 32" using pd ob op_state_relD(7,8)[OF op] by simp_all

lemma orel: "obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) ob (get_c_obj s m ob) ao"
  using op_state_rel_obj[OF op ob] ao by (metis option.inject)

lemma prel: "pd_rel cfg (phantom_machine_state_'' s) (pd \<in> {}) pd (get_c_pd s m pd) p"
  using op_state_rel_pd[OF op pd] p by (metis option.inject)

lemma known: "o_kind ao = to_kind (kind_C (get_c_obj s m ob))" "monitor_pd \<notin> o_mapped ao"
  "p_taint p = bits_to_label (c_lbl_name cfg) (taint_C (get_c_pd s m pd))"
proof -
  show "o_kind ao = to_kind (kind_C (get_c_obj s m ob))" using orel unfolding obj_rel_def by simp
  have "o_mapped ao \<subseteq> c_pd_name cfg ` {q. q < pd_cnt s m}" using orel unfolding obj_rel_def by simp
  then show "monitor_pd \<notin> o_mapped ao" using pd_name_monitor[OF op] by fastforce
  show "p_taint p = bits_to_label (c_lbl_name cfg) (taint_C (get_c_pd s m pd))" using prel unfolding pd_rel_def by simp
qed

lemma some: "rights \<noteq> {}"
  using rs(1,2) bits_to_rights_empty_iff[of rs] unfolding valid_rights_word_def by simp

lemma server: "pd = server_C (get_c_obj s m ob) \<longleftrightarrow> h \<in> server_set ao"
proof -
  have srv: "o_server ao = to_server (c_pd_name cfg) (server_C (get_c_obj s m ob))"
    "server_C (get_c_obj s m ob) = 0xFFFFFFFF \<or> server_C (get_c_obj s m ob) < pd_cnt s m"
    using orel unfolding obj_rel_def by simp_all
  show ?thesis using server_name_eq[OF op pd srv(2)] unfolding server_set_def srv(1) by (auto split: option.splits)
qed

lemma moves: "o_kind ao = Buffer \<and> (Read \<in> rights \<or> Write \<in> rights) \<and> h \<notin> server_set ao \<longleftrightarrow>
    maps \<and> pd \<noteq> server_C (get_c_obj s m ob)"
  unfolding known(1) server bits_to_rights_rw_iff by blast

lemma mid_start: "mid s" if "\<not> (maps \<and> pd \<noteq> server_C (get_c_obj s m ob))"
proof -
  have "s1 = st" unfolding client_step_def moves if_not_P[OF that] ..
  then have "now = st" using leave_same_caps[of st st] by simp
  then show ?thesis using rel pok by (simp add: mid_def)
qed

lemma change: "change_client' m ob pd \<bullet> s \<lbrace> \<lambda>Res r t. r = 1 \<and> mid t \<rbrace>"
  if go: "maps \<and> pd \<noteq> server_C (get_c_obj s m ob)"
proof -
  have "now = moved x h st" unfolding moved_def client_step_def moves if_P[OF go] ..
  then show ?thesis
    using go by (intro runs_to_weaken[OF change_client'_refines[OF rel pd ob _ _ pok]])
      (auto simp: mid_def split: exception_or_result_splits)
qed

lemma mid_facts:
  assumes t: "mid t"
  shows "state_rel cfg m t now" "plat_ok (phantom_machine_state_'' t)" "pd < pd_cnt t m" "ob < obj_cnt t m"
    "kind_C (get_c_obj t m ob) = kind_C (get_c_obj s m ob)" "slots_C (get_c_pd t m pd) = slots_C (get_c_pd s m pd)"
    "taint_C (get_c_pd t m pd) = taint_C (get_c_pd s m pd)" "IS_VALID(agentic_monitor_C) t m"
    "IS_VALID(agentic_object_C) t (obj_ptr m ob)" "mon_valid t m"
proof -
  have mt: "mon_valid t m"
    using t op_state_relD(1)[OF base_state_rel_op[OF state_rel_base]] unfolding mid_def by blast
  then show "mon_valid t m" "IS_VALID(agentic_monitor_C) t m" "IS_VALID(agentic_object_C) t (obj_ptr m ob)"
    using mon_validD(1,4) b(2) by blast+
qed (use t pd ob in \<open>simp_all add: mid_def same_tables_def\<close>)

lemma u_fields: "m_pds now h = Some p" "m_originals now x = Some orig" "m_next_id now = m_next_id st"
  using p orig client_step_same[OF core ao, of h rights] by (simp_all add: leave_fields)

lemma asked: "admits' (obj_ptr m ob) tw \<bullet> t \<lbrace> \<lambda>Res r t'. t' = t \<and> (r \<noteq> 0 \<longleftrightarrow> admits ao (p_taint p)) \<rbrace>"
  if t: "mid t" and tw: "tw = taint_C (get_c_pd t m pd)" for t tw
proof -
  obtain ob' where "m_objects now x = Some ob'" "admits ob' = admits ao" by (rule client_step_object[OF core ao, of h rights])
  then show ?thesis
    using admits'_spec[OF state_rel_base[OF mid_facts(1)[OF t]] mid_facts(4)[OF t], of ob' "taint_C (get_c_pd t m pd)"]
    unfolding tw mid_facts(7)[OF t] known(3) by simp
qed

lemma gives:
  assumes t: "mid t" and room: "slots_C (get_c_pd s m pd) < 64"
    and adm: "Write \<in> rights \<longrightarrow> admits ao (p_taint p)" and k: "k \<noteq> 0 \<longleftrightarrow> maps"
  shows "cut_inv s2 \<and> inv_flow_admissible s2 \<and>
    (give_memory' m pd ob rs k \<bullet> t \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and>
      unat (value_C r) = Suc (p_slots p) \<and> plat_ok (phantom_machine_state_'' s') \<and>
      state_rel cfg m s' (if Read \<in> rights then tainted h (o_label ao) s2 else s2) \<rbrace>)"
proof -
  note f = mid_facts[OF t]
  obtain ob' where ob': "m_objects now x = Some ob'"
    "o_kind ob' = o_kind ao" "o_label ob' = o_label ao" "admits ob' = admits ao" "server_set ob' = server_set ao"
    "o_kind ao = Buffer \<Longrightarrow> Read \<in> rights \<or> Write \<in> rights \<Longrightarrow> h \<in> server_set ob' \<or> o_mapped ob' - server_set ob' \<subseteq> {h}"
    by (rule client_step_object[OF core ao, of h rights]) blast
  show ?thesis
    using give_memory'_refines[OF f(1-4) _ rs(2,3) _ ob'(1) u_fields(1,2) _ _ _ refl, of k, unfolded ob'(2-4) f(5,6)]
      kind room adm k ob'(6) by blast
qed

lemma executed:
  assumes adm: "Write \<in> rights \<Longrightarrow> admits ao (p_taint p)" and s2: "cut_inv s2" "inv_flow_admissible s2"
  shows "exec_action (OpGrant monitor_pd h x rights) st =
    Some (RetCap (m_next_id st), if Read \<in> rights then tainted h (o_label ao) s2 else s2)"
  by (rule exec_grant[OF core base_state_rel_cut_inv[OF state_rel_base[OF rel]] op_state_relD(4,5)[OF op] ao _ orig p mon
        some rs(3) adm known(2) refl s2]) (use kind known(1) in simp_all)

lemma new_cap:
  assumes s2: "cut_inv s2" "inv_flow_admissible s2"
  shows "\<exists>c. m_caps (if Read \<in> rights then tainted h (o_label ao) s2 else s2) (m_next_id st) = Some c \<and> c_holder c = h \<and>
    c_slot c = Suc (p_slots p) \<and> c_obj c = x \<and> c_badge c = None \<and> c_rights c \<subseteq> rights"
proof -
  obtain ob' where ob': "m_objects now x = Some ob'" by (rule client_step_object[OF core ao, of h rights])
  note f = issue_fields(1,4)[OF ob' u_fields(1), of rights None orig, unfolded u_fields(3)]
  show ?thesis
    using tainted_cap[OF s2 f(2)[THEN fun_cong, of h, simplified] mon f(1)[THEN fun_cong, of "m_next_id st", simplified], of "o_label ao"]
    by (cases "Read \<in> rights") (simp_all add: f)
qed

lemma first_checks: "rs AND SCAST(32 signed \<rightarrow> 32) AGENTIC_RIGHT_CALL = 0"
  using rs(3) outbound_rights(2)[of rs] by blast

lemmas specs = valid_rights'_is is_memory'_spec[OF mv b(2)] change asked reply'_spec

lemma run_granted:
  assumes room: "slots_C (get_c_pd s m pd) < 64" and adm: "Write \<in> rights \<Longrightarrow> admits ao (p_taint p)"
  shows "agentic_grant' m pd ob rs \<bullet> s \<lbrace> \<lambda>Res r s'. cut_inv s2 \<and> inv_flow_admissible s2 \<and>
      status_C r = AGENTIC_OK \<and> unat (value_C r) = Suc (p_slots p) \<and> plat_ok (phantom_machine_state_'' s') \<and>
      state_rel cfg m s' (if Read \<in> rights then tainted h (o_label ao) s2 else s2) \<rbrace>"
proof -
  define gave where "gave r t \<longleftrightarrow> cut_inv s2 \<and> inv_flow_admissible s2 \<and> status_C r = AGENTIC_OK \<and>
      unat (value_C r) = Suc (p_slots p) \<and> plat_ok (phantom_machine_state_'' t) \<and>
      state_rel cfg m t (if Read \<in> rights then tainted h (o_label ao) s2 else s2)" for r t
  have adm': "Write \<in> rights \<longrightarrow> admits ao (p_taint p)" using adm by blast
  have give: "give_memory' m pd ob rs k \<bullet> t \<lbrace> \<lambda>Res r t'. gave r t' \<rbrace>" if "mid t" "k \<noteq> 0 \<longleftrightarrow> maps" for k t
    using gives[OF that(1) room adm' that(2)]
    by (elim conjE) (erule runs_to_weaken, simp add: gave_def split: exception_or_result_splits)
  have "agentic_grant' m pd ob rs \<bullet> s \<lbrace> \<lambda>Res r s'. gave r s' \<rbrace>"
    unfolding agentic_grant'_def rights_bits maps_iff
    supply specs[runs_to_vcg] give[runs_to_vcg]
    apply (runs_to_vcg (nosplit))
    using mon_validD(1)[OF mv] mon_validD(4)[OF mv b(2)] pd ob b kind rs first_checks mid_facts(8) mid_start adm
    by (auto dest: leD)
  then show ?thesis unfolding gave_def .
qed

lemma run_denied:
  assumes out: "Write \<in> rights" and adm: "\<not> admits ao (p_taint p)"
  shows "agentic_grant' m pd ob rs \<bullet> s \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_DENIED \<and> value_C r = 0 \<and>
      plat_ok (phantom_machine_state_'' s') \<and> state_rel cfg m s' now \<rbrace>"
proof -
  have "agentic_grant' m pd ob rs \<bullet> s \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_DENIED \<and> value_C r = 0 \<and> mid s' \<rbrace>"
    unfolding agentic_grant'_def rights_bits maps_iff
    supply specs[runs_to_vcg]
    apply (runs_to_vcg (nosplit))
    using mon_validD(1)[OF mv] mon_validD(4)[OF mv b(2)] pd ob b kind rs first_checks mid_facts(8) mid_start adm out
    by (auto dest: leD)
  then show ?thesis
    by (rule runs_to_weaken) (use mid_facts(1,2) in \<open>auto split: exception_or_result_splits\<close>)
qed

lemma run_full:
  assumes full: "64 \<le> slots_C (get_c_pd s m pd)" and adm: "Write \<in> rights \<Longrightarrow> admits ao (p_taint p)"
  shows "agentic_grant' m pd ob rs \<bullet> s \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_NO_SPACE \<and> value_C r = 0 \<and>
      plat_ok (phantom_machine_state_'' s') \<and> state_rel cfg m s' now \<rbrace>"
proof -
  have give: "give_memory' m pd ob rs k \<bullet> t \<lbrace> \<lambda>Res r t'. status_C r = AGENTIC_NO_SPACE \<and> value_C r = 0 \<and> t' = t \<rbrace>"
    if t: "mid t" for k t
  proof -
    note f = mid_facts[OF t]
    note d = base_state_rel_pdD(2,3)[OF state_rel_base[OF f(1)] f(3)]
    have stop: "end' m pd 0 w \<bullet> t \<lbrace> \<lambda>Res r t'. r = 1 \<and> t' = t \<rbrace>" if "w = 1" for w
      unfolding that by (rule runs_to_weaken[OF end'_ok[OF f(10) b(1) _ d(2) f(2)]])
        (use d(1) in \<open>auto split: exception_or_result_splits\<close>)
    show ?thesis
      unfolding give_memory'_def
      supply issue'_no_space[OF f(10) b(1) full[folded f(6)], runs_to_vcg] stop[runs_to_vcg]
      apply (runs_to_vcg (nosplit))
      by (auto simp: AGENTIC_NO_SPACE_def AGENTIC_OK_def AGENTIC_CLEANUP_FAILED_def)
  qed
  have "agentic_grant' m pd ob rs \<bullet> s \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_NO_SPACE \<and> value_C r = 0 \<and> mid s' \<rbrace>"
    unfolding agentic_grant'_def rights_bits maps_iff
    supply specs[runs_to_vcg] give[runs_to_vcg]
    apply (runs_to_vcg (nosplit))
    using mon_validD(1)[OF mv] mon_validD(4)[OF mv b(2)] pd ob b kind rs first_checks mid_facts(8) mid_start adm
    by (auto dest: leD)
  then show ?thesis
    by (rule runs_to_weaken) (use mid_facts(1,2) in \<open>auto split: exception_or_result_splits\<close>)
qed

end

text \<open>
  A request that passes the checks, for buffers and stores and for every set of rights without
  call. It covers a buffer that changes hands, however many domains lose it. Reading raises the taint
  of the holder, which can cut off other capabilities, so the last part says only that the new
  capability has no more rights than were asked for.
\<close>

theorem agentic_grant'_refines:
  assumes rel: "state_rel cfg m s st" and pok: "plat_ok (phantom_machine_state_'' s)"
    and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and kind: "to_kind (kind_C (get_c_obj s m ob)) \<in> {Buffer, Store}"
    and rs: "rs \<noteq> 0" "valid_rights_word rs" "Call \<notin> bits_to_rights rs"
    and room: "slots_C (get_c_pd s m pd) < 64"
    and ao: "m_objects st (c_obj_name cfg ob) = Some ao" and p: "m_pds st (c_pd_name cfg pd) = Some p"
    and adm: "Write \<in> bits_to_rights rs \<Longrightarrow> admits ao (p_taint p)"
  shows "agentic_grant' m pd ob rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and> plat_ok (phantom_machine_state_'' s') \<and>
        (\<exists>cid st' c. exec_action (OpGrant monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs)) st =
              Some (RetCap cid, st') \<and>
            state_rel cfg m s' st' \<and>
            m_caps st' cid = Some c \<and> c_holder c = c_pd_name cfg pd \<and> c_slot c = unat (value_C r) \<and>
            c_obj c = c_obj_name cfg ob \<and> c_badge c = None \<and> c_rights c \<subseteq> bits_to_rights rs) \<rbrace>"
proof -
  obtain orig where orig: "m_originals st (c_obj_name cfg ob) = Some orig" by (rule object_known[OF rel ob]) blast
  interpret grant_call cfg m s st pd ob rs ao p orig by unfold_locales (fact rel pok pd ob kind rs ao p orig)+
  let ?fin = "if Read \<in> rights then tainted h (o_label ao) s2 else s2"
  have "\<exists>cid st' c. exec_action (OpGrant monitor_pd h x rights) st = Some (RetCap cid, st') \<and> state_rel cfg m t st' \<and>
      m_caps st' cid = Some c \<and> c_holder c = h \<and> c_slot c = k \<and> c_obj c = x \<and> c_badge c = None \<and> c_rights c \<subseteq> rights"
    if "cut_inv s2" "inv_flow_admissible s2" "k = Suc (p_slots p)" "state_rel cfg m t ?fin" for t k
    using executed[OF adm that(1,2)] new_cap[OF that(1,2)] that(3,4) by blast
  note found = this
  define post where "post r t \<longleftrightarrow> status_C r = AGENTIC_OK \<and> plat_ok (phantom_machine_state_'' t) \<and>
      (\<exists>cid st' c. exec_action (OpGrant monitor_pd h x rights) st = Some (RetCap cid, st') \<and> state_rel cfg m t st' \<and>
        m_caps st' cid = Some c \<and> c_holder c = h \<and> c_slot c = unat (value_C r) \<and> c_obj c = x \<and> c_badge c = None \<and>
        c_rights c \<subseteq> rights)" for r t
  have "post r t" if "cut_inv s2 \<and> inv_flow_admissible s2 \<and> status_C r = AGENTIC_OK \<and> unat (value_C r) = Suc (p_slots p) \<and>
      plat_ok (phantom_machine_state_'' t) \<and> state_rel cfg m t ?fin" for r t
    unfolding post_def using that found[of "unat (value_C r)" t] by blast
  then have "agentic_grant' m pd ob rs \<bullet> s \<lbrace> \<lambda>Res r s'. post r s' \<rbrace>"
    by (intro runs_to_weaken[OF run_granted[OF room adm]]) (simp_all split: exception_or_result_splits)
  then show ?thesis unfolding post_def .
qed

section \<open>A holder whose taint the object does not admit\<close>

text \<open>
  Both sides ask about the taint after the buffer has changed hands. So a refused request can still
  take the buffer from the domains that held it, and both sides end in the same state. The new holder
  gets nothing.
\<close>

theorem agentic_grant'_not_admitted:
  assumes rel: "state_rel cfg m s st" and pok: "plat_ok (phantom_machine_state_'' s)"
    and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and kind: "to_kind (kind_C (get_c_obj s m ob)) \<in> {Buffer, Store}"
    and rs: "valid_rights_word rs" "Call \<notin> bits_to_rights rs"
    and ao: "m_objects st (c_obj_name cfg ob) = Some ao" and p: "m_pds st (c_pd_name cfg pd) = Some p"
    and out: "Write \<in> bits_to_rights rs" and adm: "\<not> admits ao (p_taint p)"
  shows "agentic_grant' m pd ob rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_DENIED \<and> value_C r = 0 \<and> plat_ok (phantom_machine_state_'' s') \<and>
        (\<exists>st'. exec_action (OpGrant monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs)) st =
              Some (RetDenied, st') \<and>
            st' = leave_servers st (client_step (c_obj_name cfg ob) (c_pd_name cfg pd) (bits_to_rights rs) ao st) \<and>
            state_rel cfg m s' st') \<rbrace>"
proof -
  have some: "rs \<noteq> 0" using out by auto
  obtain orig where orig: "m_originals st (c_obj_name cfg ob) = Some orig" by (rule object_known[OF rel ob]) blast
  interpret grant_call cfg m s st pd ob rs ao p orig by unfold_locales (fact rel pok pd ob kind some rs ao p orig)+
  have "exec_action (OpGrant monitor_pd h x rights) st = Some (RetDenied, now)"
    by (rule exec_grant_denied[OF core ao _ orig p mon out rs(3) adm]) (use kind known(1) in simp)
  then show ?thesis
    by (intro runs_to_weaken[OF run_denied[OF out adm]]) (simp split: exception_or_result_splits)
qed

section \<open>Requests that are refused\<close>

text \<open>These refusals come before the C code writes anything, in the order of its checks.\<close>

theorem agentic_grant'_refused:
  assumes mv: "mon_valid s m" and cnt: "obj_cnt s m \<le> 32"
    and bad: "\<not> pd < pd_cnt s m \<or> \<not> ob < obj_cnt s m \<or> rs = 0 \<or> \<not> valid_rights_word rs \<or>
      to_kind (kind_C (get_c_obj s m ob)) \<notin> {Buffer, Store} \<or> Call \<in> bits_to_rights rs"
  shows "agentic_grant' m pd ob rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> value_C r = 0 \<and> status_C r =
        (if \<not> pd < pd_cnt s m \<or> \<not> ob < obj_cnt s m then AGENTIC_NO_SUCH_OBJECT
         else if rs = 0 \<or> \<not> valid_rights_word rs then AGENTIC_BAD_RIGHTS
         else AGENTIC_DENIED) \<rbrace>"
proof (cases "pd < pd_cnt s m \<and> ob < obj_cnt s m")
  case True
  then have b: "ob < 32" using less_le_trans[OF _ cnt] by blast
  consider "rs = 0 \<or> \<not> valid_rights_word rs" | "rs \<noteq> 0 \<and> valid_rights_word rs" by blast
  then show ?thesis
  proof cases
    case 1
    then show ?thesis
      unfolding agentic_grant'_def
      supply reply'_spec[runs_to_vcg] valid_rights'_is[runs_to_vcg]
      apply (runs_to_vcg (nosplit))
      using mon_validD(1)[OF mv] True by (auto simp: status_words dest: leD)
  next
    case 2
    let ?memory = "to_kind (kind_C (get_c_obj s m ob)) \<in> {Buffer, Store}"
    have last: "Call \<in> bits_to_rights rs" if ?memory using bad True 2 that by blast
    have ask: "is_memory' (obj_ptr m ob) \<bullet> s \<lbrace> \<lambda>Res r t. t = s \<and> (r = 0 \<or> Call \<in> bits_to_rights rs) \<rbrace>"
      by (rule runs_to_weaken[OF is_memory'_spec[OF mv b]]) (use last in \<open>auto split: exception_or_result_splits if_splits\<close>)
    show ?thesis
      unfolding agentic_grant'_def outbound_rights
      supply reply'_spec[runs_to_vcg] valid_rights'_is[runs_to_vcg] ask[runs_to_vcg]
      apply (runs_to_vcg (nosplit))
      using mon_validD(1)[OF mv] True b 2 by (auto simp: status_words dest: leD)
  qed
next
  case False
  then show ?thesis
    unfolding agentic_grant'_def
    supply reply'_spec[runs_to_vcg]
    apply (runs_to_vcg (nosplit))
    using mon_validD(1)[OF mv] by (auto simp: not_less)
qed

text \<open>
  The model refuses too when the object does not exist or is not memory, when the rights include call,
  and when the request names no rights.
\<close>

theorem grant_refused_by_both:
  assumes rel: "state_rel cfg m s st"
    and bad: "\<not> ob < obj_cnt s m \<and> ob < 32 \<or>
      ob < obj_cnt s m \<and> to_kind (kind_C (get_c_obj s m ob)) \<notin> {Buffer, Store} \<or>
      Call \<in> bits_to_rights rs \<or> bits_to_rights rs = {}"
  shows "agentic_grant' m pd ob rs \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> status_C r \<noteq> AGENTIC_OK \<and> value_C r = 0 \<rbrace>"
    and "exec_action (OpGrant monitor_pd h (c_obj_name cfg ob) (bits_to_rights rs)) st = None"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  have none: "bits_to_rights rs = {} \<Longrightarrow> rs = 0 \<or> \<not> valid_rights_word rs"
    using bits_to_rights_empty_iff[of rs] unfolding valid_rights_word_def by auto
  have bad': "\<not> pd < pd_cnt s m \<or> \<not> ob < obj_cnt s m \<or> rs = 0 \<or> \<not> valid_rights_word rs \<or>
      to_kind (kind_C (get_c_obj s m ob)) \<notin> {Buffer, Store} \<or> Call \<in> bits_to_rights rs"
    using bad none by blast
  show "agentic_grant' m pd ob rs \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> status_C r \<noteq> AGENTIC_OK \<and> value_C r = 0 \<rbrace>"
    by (rule runs_to_weaken[OF agentic_grant'_refused[OF op_state_relD(1,8)[OF op] bad']])
      (auto simp: status_words split: exception_or_result_splits if_splits)
  consider "m_objects st (c_obj_name cfg ob) = None" | "Call \<in> bits_to_rights rs" | "bits_to_rights rs = {}"
    | ao where "m_objects st (c_obj_name cfg ob) = Some ao" "o_kind ao = Tool \<or> o_kind ao = Sanitiser"
  proof (cases "ob < obj_cnt s m")
    case True
    obtain ao where ao: "m_objects st (c_obj_name cfg ob) = Some ao" "o_kind ao = to_kind (kind_C (get_c_obj s m ob))"
      by (rule object_known[OF rel True]) blast
    then have "(o_kind ao = Tool \<or> o_kind ao = Sanitiser) \<or> Call \<in> bits_to_rights rs \<or> bits_to_rights rs = {}"
      using bad True by (cases "o_kind ao") auto
    then show thesis using that(2-4) ao(1) by blast
  next
    case False
    then show thesis using bad that(1)[OF no_object_name[OF rel False]] that(2,3) by blast
  qed
  then show "exec_action (OpGrant monitor_pd h (c_obj_name cfg ob) (bits_to_rights rs)) st = None"
    by cases (auto simp: exec_action_def exec_raw_def split: option.split)
qed

section \<open>Where the C code is stricter than the model\<close>

text \<open>
  The model does not refuse these three requests, and the C code does. In each case the C code gives
  out less than the model allows.

  \<^item> The rights word has a bit that stands for no right, as well as one that does.
  \<^item> The domain does not exist. The model creates it.
  \<^item> The holder has used all its 64 slots. The C code finds this out last, so the buffer has already
    changed hands. The former holders lose it, and the new one gets nothing.
\<close>

lemma model_grants:
  assumes "m_objects st x = Some ob" "o_kind ob \<in> {Buffer, Store}" "m_originals st x = Some orig"
    and "h \<noteq> monitor_pd" "rs \<noteq> {}" "Call \<notin> rs"
  shows "exec_action (OpGrant monitor_pd h x rs) st \<noteq> None"
proof -
  have pds: "m_pds (change_client x h s) = m_pds s" for s by (simp add: change_client_def Let_def split: option.split)
  have "m_pds (ensure_pd h st) h \<noteq> None" by (simp add: ensure_pd_def split: option.split)
  then obtain p where "m_pds (ensure_pd h st) h = Some p" by blast
  then have "exec_raw (OpGrant monitor_pd h x rs) st \<noteq> None"
    using assms by (auto simp: exec_raw_def Let_def split_def pds)
  then show ?thesis by (simp add: exec_action_def)
qed

theorem grant_stray_bit_accepted:
  assumes rel: "state_rel cfg m s st" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and kind: "to_kind (kind_C (get_c_obj s m ob)) \<in> {Buffer, Store}"
  shows "agentic_grant' m pd ob 18 \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> status_C r = AGENTIC_BAD_RIGHTS \<rbrace>"
    and "exec_action (OpGrant monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights 18)) st \<noteq> None"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  show "agentic_grant' m pd ob 18 \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> status_C r = AGENTIC_BAD_RIGHTS \<rbrace>"
    by (rule runs_to_weaken[OF agentic_grant'_refused[OF op_state_relD(1,8)[OF op]]])
      (use pd ob mint_stray_bit(1) in \<open>auto split: exception_or_result_splits\<close>)
  obtain ao orig where a: "m_objects st (c_obj_name cfg ob) = Some ao" "m_originals st (c_obj_name cfg ob) = Some orig"
    "o_kind ao = to_kind (kind_C (get_c_obj s m ob))" by (rule object_known[OF rel ob]) blast
  show "exec_action (OpGrant monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights 18)) st \<noteq> None"
    by (rule model_grants[OF a(1) _ a(2) pd_name_monitor[OF op pd]]) (use a(3) kind mint_stray_bit(2) in simp_all)
qed

theorem grant_missing_domain:
  assumes rel: "state_rel cfg m s st" and pd: "\<not> pd < pd_cnt s m" "pd < 16" and ob: "ob < obj_cnt s m"
    and kind: "to_kind (kind_C (get_c_obj s m ob)) \<in> {Buffer, Store}"
    and rs: "bits_to_rights rs \<noteq> {}" "Call \<notin> bits_to_rights rs"
  shows "agentic_grant' m pd ob rs \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> status_C r = AGENTIC_NO_SUCH_OBJECT \<rbrace>"
    and "m_pds st (c_pd_name cfg pd) = None"
    and "exec_action (OpGrant monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs)) st \<noteq> None"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  show "agentic_grant' m pd ob rs \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> status_C r = AGENTIC_NO_SUCH_OBJECT \<rbrace>"
    by (rule runs_to_weaken[OF agentic_grant'_refused[OF op_state_relD(1,8)[OF op]]])
      (use pd in \<open>auto split: exception_or_result_splits\<close>)
  show "m_pds st (c_pd_name cfg pd) = None" by (rule no_domain_name(1)[OF rel pd])
  obtain ao orig where a: "m_objects st (c_obj_name cfg ob) = Some ao" "m_originals st (c_obj_name cfg ob) = Some orig"
    "o_kind ao = to_kind (kind_C (get_c_obj s m ob))" by (rule object_known[OF rel ob]) blast
  show "exec_action (OpGrant monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs)) st \<noteq> None"
    by (rule model_grants[OF a(1) _ a(2) no_domain_name(2)[OF rel pd] rs]) (use a(3) kind in simp)
qed

theorem agentic_grant'_no_space:
  assumes rel: "state_rel cfg m s st" and pok: "plat_ok (phantom_machine_state_'' s)"
    and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and kind: "to_kind (kind_C (get_c_obj s m ob)) \<in> {Buffer, Store}"
    and rs: "rs \<noteq> 0" "valid_rights_word rs" "Call \<notin> bits_to_rights rs"
    and full: "64 \<le> slots_C (get_c_pd s m pd)"
    and ao: "m_objects st (c_obj_name cfg ob) = Some ao" and p: "m_pds st (c_pd_name cfg pd) = Some p"
    and adm: "Write \<in> bits_to_rights rs \<Longrightarrow> admits ao (p_taint p)"
  shows "agentic_grant' m pd ob rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_NO_SPACE \<and> value_C r = 0 \<and> plat_ok (phantom_machine_state_'' s') \<and>
        state_rel cfg m s'
          (leave_servers st (client_step (c_obj_name cfg ob) (c_pd_name cfg pd) (bits_to_rights rs) ao st)) \<rbrace>"
    and "\<exists>cid st'. exec_action (OpGrant monitor_pd (c_pd_name cfg pd) (c_obj_name cfg ob) (bits_to_rights rs)) st =
      Some (RetCap cid, st')"
proof -
  obtain orig where orig: "m_originals st (c_obj_name cfg ob) = Some orig" by (rule object_known[OF rel ob]) blast
  interpret grant_call cfg m s st pd ob rs ao p orig by unfold_locales (fact rel pok pd ob kind rs ao p orig)+
  show "agentic_grant' m pd ob rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_NO_SPACE \<and> value_C r = 0 \<and> plat_ok (phantom_machine_state_'' s') \<and>
        state_rel cfg m s' now \<rbrace>"
    by (rule run_full[OF full adm])
  show "\<exists>cid st'. exec_action (OpGrant monitor_pd h x rights) st = Some (RetCap cid, st')"
    using raw_grant[OF core ao _ orig p mon some rs(3)] kind known(1) adm by (auto simp: exec_action_def)
qed

section \<open>The theorems apply to a state in which a buffer changes hands\<close>

text \<open>
  An eviction needs three domains: the server, the client and the domain that takes over. We add a
  domain without capabilities to the first witness.
\<close>

lemma add_domain:
  fixes n :: "32 word"
  assumes op: "op_state_rel cfg m {} {} s st" and n: "pd_cnt s m = n" "n < 16"
    and heaps: "phantom_machine_state_'' t = phantom_machine_state_'' s" "heap_agentic_object_C t = heap_agentic_object_C s"
      "heap_agentic_cap_C t = heap_agentic_cap_C s" "mon_valid t m" "pd_cnt t m = n + 1" "obj_cnt t m = obj_cnt s m"
    and old: "\<And>q. q < n \<Longrightarrow> slots_C (get_c_pd t m q) = slots_C (get_c_pd s m q) \<and> taint_C (get_c_pd t m q) = taint_C (get_c_pd s m q) \<and>
      suspensions_C (get_c_pd t m q) = suspensions_C (get_c_pd s m q) \<and> failed_C (get_c_pd t m q) = failed_C (get_c_pd s m q)"
    and new: "slots_C (get_c_pd t m n) = 0" "suspensions_C (get_c_pd t m n) = 0" "failed_C (get_c_pd t m n) = 0"
    and plat: "plat_running (phantom_machine_state_'' s) n" "\<And>x. plat_access (phantom_machine_state_'' s) x n = 0"
    and ap: "p_taint ap = bits_to_label (c_lbl_name cfg) (taint_C (get_c_pd t m n))" "p_slots ap = 0" "p_running ap"
  shows "op_state_rel cfg m {} {} t (st\<lparr>m_pds := (m_pds st)(c_pd_name cfg n \<mapsto> ap)\<rparr>)"
proof -
  let ?st = "st\<lparr>m_pds := (m_pds st)(c_pd_name cfg n \<mapsto> ap)\<rparr>"
  note r = op_state_relD[OF op]
  have less: "q < n + 1 \<longleftrightarrow> q < n \<or> q = n" for q
  proof -
    have "unat (n + 1) = Suc (unat n)" using n(2) by (intro unat_Suc_32) unat_arith
    then show ?thesis by (simp only: word_less_nat_alt less_Suc_eq word_unat_eq_iff)
  qed
  have none: "\<not> (1 \<le> sl \<and> sl \<le> slots_C (get_c_pd t m n))" for sl unfolding new by unat_arith
  have name: "c_pd_name cfg q \<noteq> c_pd_name cfg n" if "q < n" for q
    using r(3) that n(2) unfolding c_cfg_ok_def by (auto dest!: inj_onD[of _ _ q n] intro: less_trans)
  have "c_memory_rights_upto t m q x k = c_memory_rights_upto s m q x k" for q x k
    by (induction k) (simp_all add: heaps Let_def)
  then have mem: "c_memory_rights t m q x = c_memory_rights s m q x" if "q < n" for q x
    using old[OF that] by (simp add: c_memory_rights_def)
  have mem0: "c_memory_rights t m n x = 0" for x unfolding c_memory_rights_def new by simp
  have matches: "cap_matches cfg ?st = cap_matches cfg st" by (intro ext) (simp add: cap_matches_def)
  have kernel: "kernel_rel {} m t"
    unfolding kernel_rel_def Let_def heaps
  proof (intro conjI allI impI, goal_cases)
    case (1 q sl)
    then have q: "q < n" using none[of sl] less by blast
    then have "q < pd_cnt s m" "1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m q)" using 1(2) old n(1) by simp_all
    then show ?case using r(2) unfolding kernel_rel_def Let_def by blast
  next
    case (2 x q)
    show ?case
    proof (cases "q = n")
      case False
      then have "q < pd_cnt s m" using 2(2) less n(1) by blast
      then show ?thesis using r(2) 2 unfolding kernel_rel_def Let_def by blast
    qed (simp add: plat(2))
  next
    case (3 x q)
    show ?case
    proof (cases "q = n")
      case False
      then have q: "q < n" using 3(2) less by blast
      then have "q < pd_cnt s m" using n(1) by simp
      then show ?thesis using r(2) 3 unfolding mem[OF q] kernel_rel_def Let_def by blast
    qed (simp add: plat(2) mem0)
  qed
  have im: "c_pd_name cfg ` {q. q < n + 1} = insert (c_pd_name cfg n) (c_pd_name cfg ` {q. q < n})" unfolding less by auto
  have obj: "obj_rel cfg ps (n + 1) x c a" if "obj_rel cfg ps n x c a" for ps x c a
  proof -
    have o: "o_mapped a \<subseteq> c_pd_name cfg ` {q. q < n}" "\<forall>q. n \<le> q \<and> q < 16 \<longrightarrow> mapped_C c.[unat q] = 0"
      "server_C c = 0xFFFFFFFF \<or> server_C c < n" using that unfolding obj_rel_def by simp_all
    have "c_pd_name cfg n \<notin> o_mapped a" using o(1) name by fastforce
    moreover have "mapped_C c.[unat n] = 0" using o(2) n(2) by simp
    moreover have "n \<le> q" if "n + 1 \<le> q" for q using that less[of q] by (simp add: not_less[symmetric])
    ultimately show ?thesis using that o unfolding obj_rel_def im less by auto
  qed
  have pds: "\<exists>a. m_pds ?st (c_pd_name cfg q) = Some a \<and> pd_rel cfg (phantom_machine_state_'' s) (q \<in> {}) q (get_c_pd t m q) a"
    if "q < n + 1" for q
  proof (cases "q = n")
    case True
    then show ?thesis using new plat(1) ap by (simp add: pd_rel_def)
  next
    case False
    then have q: "q < n" using that less by blast
    obtain a where "m_pds st (c_pd_name cfg q) = Some a"
      "pd_rel cfg (phantom_machine_state_'' s) (q \<in> {}) q (get_c_pd s m q) a" using op_state_rel_pd[OF op] q n(1) by blast
    then show ?thesis using name[OF q] old[OF q] by (simp add: pd_rel_def)
  qed
  show ?thesis
    unfolding op_state_rel_def matches heaps(1-3,5,6)
  proof (intro conjI)
    show "mon_valid t m" "kernel_rel {} m t" "c_cfg_ok cfg" by (fact heaps(4) kernel r(3))+
    show "caps_named ?st" "badge_owner ?st" "slot_order ?st"
      using r(4-6) by (simp_all add: caps_named_def badge_owner_def slot_order_def)
    show "n + 1 \<le> 16" using n(2) less[of 16] by (simp add: not_less[symmetric] less_not_sym less_imp_neq[symmetric])
    show "obj_cnt s m \<le> 32" by (rule r(8))
    show "dom (m_pds ?st) = insert monitor_pd (c_pd_name cfg ` {q. q < n + 1})" unfolding im using r(9) n(1) by auto
    show "dom (m_objects ?st) = c_obj_name cfg ` {x. x < obj_cnt s m}" using r(10) by simp
    show "\<forall>q < n + 1. \<exists>a. m_pds ?st (c_pd_name cfg q) = Some a \<and>
        pd_rel cfg (phantom_machine_state_'' s) (q \<in> {}) q (get_c_pd t m q) a" using pds by blast
    show "\<forall>x < obj_cnt s m. \<exists>ao. m_objects ?st (c_obj_name cfg x) = Some ao \<and>
        obj_rel cfg (phantom_machine_state_'' s) (n + 1) x (get_c_obj s m x) ao"
    proof (intro allI impI)
      fix x assume "x < obj_cnt s m"
      then obtain a where "m_objects st (c_obj_name cfg x) = Some a"
        "obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) x (get_c_obj s m x) a" by (rule op_state_rel_obj[OF op])
      then show "\<exists>ao. m_objects ?st (c_obj_name cfg x) = Some ao \<and>
          obj_rel cfg (phantom_machine_state_'' s) (n + 1) x (get_c_obj s m x) ao" using obj n(1) by simp
    qed
    show "\<forall>q < n + 1. \<forall>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd t m q) \<longrightarrow>
      (let cc = get_c_cap s m q sl in
       object_C cc < obj_cnt s m \<and> valid_rights_word (rights_C cc) \<and> valid_rights_word (issued_C cc) \<and> badge_C cc \<le> 255 \<and>
       (live_C cc \<noteq> 0 \<longrightarrow>
         ((badge_C cc = 0) \<longleftrightarrow> to_kind (kind_C (get_c_obj s m (object_C cc))) \<in> {Buffer, Store}) \<and>
         (\<exists>cid ac. m_caps ?st cid = Some ac \<and> cap_matches cfg st q sl cc ac)))"
    proof (intro allI impI)
      fix q sl assume a: "q < n + 1" "1 \<le> sl \<and> sl \<le> slots_C (get_c_pd t m q)"
      then have q: "q < n" using none[of sl] less by blast
      then have k: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m q)" using a(2) old by simp_all
      show "let cc = get_c_cap s m q sl in
       object_C cc < obj_cnt s m \<and> valid_rights_word (rights_C cc) \<and> valid_rights_word (issued_C cc) \<and> badge_C cc \<le> 255 \<and>
       (live_C cc \<noteq> 0 \<longrightarrow>
         ((badge_C cc = 0) \<longleftrightarrow> to_kind (kind_C (get_c_obj s m (object_C cc))) \<in> {Buffer, Store}) \<and>
         (\<exists>cid ac. m_caps ?st cid = Some ac \<and> cap_matches cfg st q sl cc ac))"
        using op_state_rel_capD[OF op q[folded n(1)] k] unfolding Let_def by simp
    qed
    show "\<forall>cid ac. m_caps ?st cid = Some ac \<and> c_holder ac \<noteq> monitor_pd \<longrightarrow>
      (\<exists>q < n + 1. \<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd t m q) \<and>
        live_C (get_c_cap s m q sl) \<noteq> 0 \<and> cap_matches cfg st q sl (get_c_cap s m q sl) ac)"
    proof (intro allI impI, elim conjE)
      fix cid ac assume "m_caps ?st cid = Some ac" "c_holder ac \<noteq> monitor_pd"
      then obtain q sl where "q < n" "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m q)" "live_C (get_c_cap s m q sl) \<noteq> 0"
        "cap_matches cfg st q sl (get_c_cap s m q sl) ac" using op_state_rel_cap_slot[OF op] n(1) by simp blast
      then show "\<exists>q < n + 1. \<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd t m q) \<and>
          live_C (get_c_cap s m q sl) \<noteq> 0 \<and> cap_matches cfg st q sl (get_c_cap s m q sl) ac"
        using old less by metis
    qed
  qed
qed

text \<open>The new domain is \<open>d11\<close>, and it may already carry a label. A taint creates it in the model.\<close>

definition x_state :: "label \<Rightarrow> monitor_state" where
  "x_state l \<equiv> w_state\<lparr>m_pds := (m_pds w_state)(''d11'' \<mapsto> w_pd ''d11'' l 0)\<rparr>"

definition x_c_state :: "64 word \<Rightarrow> lifted_globals" where
  "x_c_state tw \<equiv> w_c_state\<lparr>
    dedicated_heap_agentic_pd_C := (dedicated_heap_agentic_pd_C w_c_state)
      (pd_ptr w_mon 2 := agentic_pd_C tw 0 0 0 (ARRAY _. undefined)),
    dedicated_heap_agentic_monitor_C := \<lambda>_. agentic_monitor_C 3 3 (ARRAY _. undefined) (ARRAY _. undefined)\<rparr>"

lemma x_reachable: "reachable (x_state l)"
proof -
  have "exec_raw (OpTaint monitor_pd ''d11'' l) w_state = Some (RetLabel l, x_state l)"
    unfolding x_state_def w_state_def by (cases "l = {}") (simp_all add: w_exec w_defs upt_rec fun_eq_iff)
  moreover have "leave_servers w_state (x_state l) = x_state l" by (rule leave_same_caps) (simp_all add: x_state_def)
  ultimately show ?thesis by (rule reachable_exec[OF w_reachable exec_via])
qed

lemma x_pd2: "c_pd_name w_cfg 2 = ''d11''"
proof -
  have two: "unat (2 :: 32 word) = Suc (Suc 0)" by simp
  show ?thesis by (simp add: w_cfg_def two del: unat_numeral)
qed

lemma x_counts: "phantom_machine_state_'' (x_c_state tw) = w_plat" "pd_cnt (x_c_state tw) w_mon = 3" "obj_cnt (x_c_state tw) w_mon = 3"
  "heap_agentic_object_C (x_c_state tw) = heap_agentic_object_C w_c_state"
  "heap_agentic_cap_C (x_c_state tw) = heap_agentic_cap_C w_c_state"
  by (simp_all add: heap_agentic_monitor_C_def x_c_state_def w_plat_in)

lemma x_new: "taint_C (get_c_pd (x_c_state tw) w_mon 2) = tw" "suspensions_C (get_c_pd (x_c_state tw) w_mon 2) = 0"
  "failed_C (get_c_pd (x_c_state tw) w_mon 2) = 0" "slots_C (get_c_pd (x_c_state tw) w_mon 2) = 0"
  by (simp_all add: heap_agentic_pd_C_def x_c_state_def)

lemma x_old:
  assumes "q < 2"
  shows "slots_C (get_c_pd (x_c_state tw) w_mon q) = slots_C (get_c_pd w_c_state w_mon q) \<and>
    taint_C (get_c_pd (x_c_state tw) w_mon q) = taint_C (get_c_pd w_c_state w_mon q) \<and>
    suspensions_C (get_c_pd (x_c_state tw) w_mon q) = suspensions_C (get_c_pd w_c_state w_mon q) \<and>
    failed_C (get_c_pd (x_c_state tw) w_mon q) = failed_C (get_c_pd w_c_state w_mon q)"
proof -
  have "pd_ptr w_mon q \<noteq> pd_ptr w_mon 2" 
  proof -
    have "q < 16" using assms by unat_arith
    then show ?thesis using less_imp_neq[OF assms] pd_ptr_eq_iff[of q 2 w_mon] by simp
  qed
  then show ?thesis by (simp add: heap_agentic_pd_C_def x_c_state_def)
qed

lemma x_state_rel:
  assumes l: "bits_to_label (c_lbl_name w_cfg) tw = l"
  shows "state_rel w_cfg w_mon (x_c_state tw) (x_state l)"
proof -
  have "op_state_rel w_cfg w_mon {} {} (x_c_state tw)
      (w_state\<lparr>m_pds := (m_pds w_state)(c_pd_name w_cfg 2 \<mapsto> w_pd ''d11'' l 0)\<rparr>)"
  proof (rule add_domain[OF base_state_rel_op[OF state_rel_base[OF w_state_rel]] w_counts(1)])
    show "mon_valid (x_c_state tw) w_mon" by (rule w_mon_valid[of _ undefined]) (simp add: x_c_state_def w_c_state_def)
  qed (simp_all only: x_counts x_new w_plat_in w_counts x_old, simp_all add: w_plat_def w_pd_def l)
  then have op: "op_state_rel w_cfg w_mon {} {} (x_c_state tw) (x_state l)" unfolding x_pd2 x_state_def .
  have "bounded w_state" unfolding w_state_def by (rule w_bounded)
  then have "bounded (x_state l)" "has_badge_right (x_state l) = has_badge_right w_state"
    by (auto simp: bounded_def x_state_def has_badge_right_iff fun_eq_iff)
  then have "queue_has_write (x_state l)" using w_queue_has_write unfolding queue_has_write_def by (simp add: x_state_def)
  then show ?thesis
    using op reachable_core[OF x_reachable] unfolding state_rel_def core_inv_def by (blast intro: base_state_relI)
qed

subsection \<open>The new domain takes the buffer from the client\<close>

text \<open>
  \<open>x_end l c ps p n\<close>: the client \<open>d\<close> has lost its rights to the buffer \<open>o\<close>, and \<open>c\<close> is the
  capability that the new domain got, if any.
\<close>

definition x_end :: "label \<Rightarrow> cap option \<Rightarrow> pd_id set \<Rightarrow> pd_state \<Rightarrow> nat \<Rightarrow> monitor_state" where
  "x_end l c ps p n \<equiv> (x_state l)\<lparr>m_caps := (m_caps w_state)(4 \<mapsto> wc1\<lparr>c_rights := {}\<rparr>, 7 := c),
     m_objects := (m_objects w_state)(''o'' \<mapsto> w_buffer ''o'' ps ''''),
     m_pds := (m_pds w_state)(''d11'' \<mapsto> p), m_next_id := n\<rparr>"

abbreviation "xc \<equiv> \<lparr>c_id = 7, c_slot = 1, c_holder = ''d11'', c_obj = ''o'', c_rights = {Read, Write},
  c_issued = {Read, Write}, c_badge = None, c_parent = Some 1\<rparr>"

lemma x_grant: "exec_raw (OpGrant monitor_pd ''d11'' ''o'' {Read, Write}) (x_state {}) =
  Some (RetCap 7, x_end {} (Some xc) {''d11'', ''d1''} (w_pd ''d11'' {''l''} 1) 8)"
  unfolding x_end_def x_state_def w_state_def
  apply (simp add: w_exec w_defs upt_rec)
  apply (auto simp: fun_eq_iff)
  done

lemma x_denied: "exec_raw (OpGrant monitor_pd ''d11'' ''o'' {Write}) (x_state {''l1''}) =
  Some (RetDenied, x_end {''l1''} None {''d1''} (w_pd ''d11'' {''l1''} 0) 7)"
  unfolding x_end_def x_state_def w_state_def
  apply (simp add: w_exec w_defs upt_rec)
  apply (auto simp: fun_eq_iff)
  done

lemma x_rights:
  assumes c: "c = None \<and> n = 7 \<or> c = Some xc \<and> n = 8"
  shows "map (\<lambda>cid. map_option c_rights (m_caps (leave_servers (x_state l) (x_end l c ps p n)) cid)) [4, 5, 6, 7] =
    [Some {}, Some {}, Some {Write}, map_option c_rights c]"
proof -
  let ?s = "x_state l" and ?t = "x_end l c ps p n"
  have caps: "m_caps ?t 4 = Some (wc1\<lparr>c_rights := {}\<rparr>)" "m_caps ?t 5 = Some wc2" "m_caps ?t 6 = Some wc3" "m_caps ?t 7 = c"
    by (simp_all add: x_end_def w_look)
  have s: "m_caps ?s = m_caps w_state" "m_objects ?s = m_objects w_state" by (simp_all add: x_state_def)
  have bs: "bounded ?s" using w_named(1) unfolding bounded_def s by (auto simp: x_state_def w_state_def w_monitor_def)
  have bt: "bounded ?t"
    using w_named(1) c unfolding bounded_def x_end_def by (auto split: if_split_asm intro: less_trans)
  have four: "cid \<noteq> 4 \<or> c_rights d = {}" if "m_caps ?t cid = Some d" for cid d using that by (auto simp: x_end_def)
  have "\<not> has_rw_cap ?t ''d'' ''o''"
  proof
    assume "has_rw_cap ?t ''d'' ''o''"
    then obtain cid d where d: "m_caps ?t cid = Some d" "c_holder d = ''d''" "c_obj d = ''o''" "c_rights d \<noteq> {}"
      unfolding has_rw_cap_iff[OF bt] by blast
    then have "cid \<noteq> 4" using four by blast
    moreover have "cid \<noteq> 7"
    proof
      assume "cid = 7"
      then have "c = Some d" using d(1) caps(4) by simp
      then show False using c d(2) by auto
    qed
    ultimately have "m_caps w_state cid = Some d" using d(1) by (simp add: x_end_def)
    then show False using w_cap_cases[of cid d] d(2,3) \<open>cid \<noteq> 4\<close> by (auto simp: w_cap_def monitor_pd_def)
  qed
  moreover have "wc1 \<in> set (live_caps ?s)" unfolding set_live_caps[OF bs] s using w_look(6) by blast
  ultimately have lost: "lost_buffer ?s ?t ''d'' ''d1''"
    unfolding lost_buffer_def
    by (intro conjI bexI[of _ wc1]) (simp_all add: s w_look monitor_pd_def w_cap_def w_buffer_def w_object_def)
  have objs: "m_objects ?t ''o1'' = Some (w_tool {7} [(7, ''d'', ''q'')] [(7, ''d'', ''c'')])"
    "m_objects ?t ''o11'' = Some (w_buffer ''o11'' {''d'', ''d1''} ''b'')" "m_objects ?t ''o'' = Some (w_buffer ''o'' ps '''')"
    by (simp_all add: x_end_def w_look)
  have "cut_off ?s ?t wc2" using lost unfolding cut_off_def by (simp add: w_cap_def objs w_tool_def w_object_def)
  moreover have "\<not> cut_off ?s ?t wc3" unfolding cut_off_def by (simp add: w_cap_def objs w_buffer_def w_object_def)
  moreover have "\<not> cut_off ?s ?t xc" unfolding cut_off_def by (simp add: objs w_buffer_def w_object_def)
  ultimately show ?thesis
    using c unfolding leave_caps list.map caps by (auto simp: cut_client_def w_cap_def)
qed

text \<open>
  The client \<open>d\<close> may read and write the buffer, may write to a second buffer and may call a tool of
  the same server. Both requests give the first buffer to \<open>d11\<close>. The client loses its rights to
  the buffer, and with it the tool. It keeps the second buffer. The first request then succeeds. In
  the second, \<open>d11\<close> carries a label that the buffer does not admit, so it gets nothing, but the
  client has lost the buffer all the same. The C code and the model agree on both.
\<close>

theorem grant_witness:
  "\<exists>cfg m s st st1. reachable st \<and> state_rel cfg m s st \<and>
    (agentic_grant' m 2 0 3 \<bullet> s \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and> state_rel cfg m s' st1 \<rbrace>) \<and>
    map (\<lambda>cid. map_option c_rights (m_caps st cid)) [4, 5, 6, 7] =
      [Some {Read, Write}, Some {Write, Call}, Some {Write}, None] \<and>
    map (\<lambda>cid. map_option c_rights (m_caps st1 cid)) [4, 5, 6, 7] = [Some {}, Some {}, Some {Write}, Some {Read, Write}]"
  "\<exists>cfg m s st st1. reachable st \<and> state_rel cfg m s st \<and>
    (agentic_grant' m 2 0 2 \<bullet> s \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_DENIED \<and> state_rel cfg m s' st1 \<rbrace>) \<and>
    map (\<lambda>cid. map_option c_rights (m_caps st cid)) [4, 5, 6, 7] =
      [Some {Read, Write}, Some {Write, Call}, Some {Write}, None] \<and>
    map (\<lambda>cid. map_option c_rights (m_caps st1 cid)) [4, 5, 6, 7] = [Some {}, Some {}, Some {Write}, None]"
proof -
  have l0: "bits_to_label (c_lbl_name w_cfg) 0 = {}" by (simp add: bits_to_label_def)
  have before: "map (\<lambda>cid. map_option c_rights (m_caps (x_state l) cid)) [4, 5, 6, 7] =
      [Some {Read, Write}, Some {Write, Call}, Some {Write}, None]" for l
    by (simp add: x_state_def w_look w_cap_def) (simp add: w_state_def w_monitor_def)
  have look: "m_objects (x_state l) (c_obj_name w_cfg 0) = Some (w_buffer ''o'' {''d'', ''d1''} ''a'')"
    "m_pds (x_state l) (c_pd_name w_cfg 2) = Some (w_pd ''d11'' l 0)" for l
    unfolding x_pd2 w_names by (simp_all add: x_state_def w_look)
  have c: "to_kind (kind_C (get_c_obj (x_c_state tw) w_mon 0)) \<in> {Buffer, Store}" "slots_C (get_c_pd (x_c_state tw) w_mon 2) < 64"
    "plat_ok (phantom_machine_state_'' (x_c_state tw))" "(2 :: 32 word) < pd_cnt (x_c_state tw) w_mon"
    "(0 :: 32 word) < obj_cnt (x_c_state tw) w_mon" for tw
    by (simp_all only: x_counts x_new w_objs) (simp_all add: w_c_buffer_def w_plat_def)
  let ?t1 = "leave_servers (x_state {}) (x_end {} (Some xc) {''d11'', ''d1''} (w_pd ''d11'' {''l''} 1) 8)"
  let ?t2 = "leave_servers (x_state {''l1''}) (x_end {''l1''} None {''d1''} (w_pd ''d11'' {''l1''} 0) 7)"
  have e1: "exec_action (OpGrant monitor_pd (c_pd_name w_cfg 2) (c_obj_name w_cfg 0) (bits_to_rights 3)) (x_state {}) = Some (RetCap 7, ?t1)"
    unfolding x_pd2 w_names w_rights by (simp add: exec_action_def x_grant)
  have e2: "exec_action (OpGrant monitor_pd (c_pd_name w_cfg 2) (c_obj_name w_cfg 0) (bits_to_rights 2)) (x_state {''l1''}) =
      Some (RetDenied, ?t2)"
    unfolding x_pd2 w_names w_rights by (simp add: exec_action_def x_denied)
  have g1: "agentic_grant' w_mon 2 0 3 \<bullet> (x_c_state 0) \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and> state_rel w_cfg w_mon s' ?t1 \<rbrace>"
    by (rule runs_to_weaken[OF agentic_grant'_refines[OF x_state_rel[OF l0] c(3-5,1) _ _ _ c(2) look]])
      (use e1 in \<open>auto simp: w_rights w_admits w_pd_def split: exception_or_result_splits\<close>)
  have g2: "agentic_grant' w_mon 2 0 2 \<bullet> (x_c_state 2) \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_DENIED \<and> state_rel w_cfg w_mon s' ?t2 \<rbrace>"
    by (rule runs_to_weaken[OF agentic_grant'_not_admitted[OF x_state_rel[OF w_labels(2)] c(3-5,1) _ _ look]])
      (use e2 in \<open>auto simp: w_rights w_admits w_pd_def split: exception_or_result_splits\<close>)
  show "\<exists>cfg m s st st1. reachable st \<and> state_rel cfg m s st \<and>
    (agentic_grant' m 2 0 3 \<bullet> s \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and> state_rel cfg m s' st1 \<rbrace>) \<and>
    map (\<lambda>cid. map_option c_rights (m_caps st cid)) [4, 5, 6, 7] =
      [Some {Read, Write}, Some {Write, Call}, Some {Write}, None] \<and>
    map (\<lambda>cid. map_option c_rights (m_caps st1 cid)) [4, 5, 6, 7] = [Some {}, Some {}, Some {Write}, Some {Read, Write}]"
    by (intro exI conjI) (rule x_reachable x_state_rel[OF l0] g1 before | use x_rights[of "Some xc" 8] in simp)+
  show "\<exists>cfg m s st st1. reachable st \<and> state_rel cfg m s st \<and>
    (agentic_grant' m 2 0 2 \<bullet> s \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_DENIED \<and> state_rel cfg m s' st1 \<rbrace>) \<and>
    map (\<lambda>cid. map_option c_rights (m_caps st cid)) [4, 5, 6, 7] =
      [Some {Read, Write}, Some {Write, Call}, Some {Write}, None] \<and>
    map (\<lambda>cid. map_option c_rights (m_caps st1 cid)) [4, 5, 6, 7] = [Some {}, Some {}, Some {Write}, None]"
    by (intro exI conjI) (rule x_reachable x_state_rel[OF w_labels(2)] g2 before | use x_rights[of None 7] in simp)+
qed

end
