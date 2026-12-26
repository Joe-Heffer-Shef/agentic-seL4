(*
 * agentic_revoke and agentic_narrow do what the abstract model does when every platform call
 * succeeds, and change nothing when they refuse a request.
 *)

theory Agentic_C_Revoke_Narrow
  imports Agentic_C_Taint Agentic_C_Witness
begin

section \<open>Nothing descends from a client's capability\<close>

lemma filter_caps_id:
  assumes "\<And>i c. caps i = Some c \<Longrightarrow> c_id c = i"
  shows "filter (\<lambda>c. c_id c = k) (List.map_filter caps xs) = List.map_filter caps (filter (\<lambda>i. i = k) xs)"
  using assms by (induction xs) (auto simp: List.map_filter_simps split: option.split)

lemma filter_upt_one: "k < n \<Longrightarrow> filter (\<lambda>i. i = k) [0..<n] = [k]" for k n :: nat
  by (induction n) (auto simp: less_Suc_eq)

lemma live_caps_one:
  assumes wf: "wf_state s" and c: "m_caps s cid = Some c"
  shows "filter (\<lambda>v. c_id v = cid) (live_caps s) = [c]"
proof -
  have "filter (\<lambda>v. c_id v = cid) (live_caps s) = List.map_filter (m_caps s) (filter (\<lambda>i. i = cid) [0..<m_next_id s])"
    unfolding live_caps_def by (rule filter_caps_id) (rule cap_id[OF wf])
  then show ?thesis unfolding filter_upt_one[OF cap_bound[OF wf c]] by (simp add: List.map_filter_simps c)
qed

lemma revoke_tree_leaf:
  assumes s: "cut_inv s" and c: "m_caps s cid = Some c" "c_holder c \<noteq> monitor_pd"
  shows "revoke_tree cid s = cleanup_one c (c_rights c) (s\<lparr>m_caps := (m_caps s)(cid := None)\<rparr>)"
proof -
  note S = cut_invD[OF s]
  have id: "c_id c = cid" by (rule cap_id[OF S(5) c(1)])
  obtain orig where orig: "c_parent c = Some orig" using cap_monitor[OF S(5) c(1)] c(2) by blast
  have d: "descends s i cid \<longleftrightarrow> i = cid" for i
    using no_copies_root[OF S(5,2) _ c(1) orig] descends_refl[of s cid c] c(1) by blast
  have "filter (\<lambda>v. descends_b (m_caps s) (c_id v) cid) (live_caps s) = [c]"
    unfolding descends_b_iff[OF S(5)] d by (rule live_caps_one[OF S(5) c(1)])
  then show ?thesis by (simp add: revoke_tree_def delete_caps_def delete_map_keys_def id)
qed

lemma narrow_cap_leaf:
  assumes s: "cut_inv s" and c: "m_caps s cid = Some c" "c_holder c \<noteq> monitor_pd"
  shows "narrow_cap c rs s = cleanup_one (c\<lparr>c_rights := c_rights c \<inter> rs, c_issued := rs\<rparr>) (c_rights c - rs)
    (s\<lparr>m_caps := (m_caps s)(cid \<mapsto> c\<lparr>c_rights := c_rights c \<inter> rs, c_issued := rs\<rparr>)\<rparr>)"
proof -
  note S = cut_invD[OF s]
  have id: "c_id c = cid" by (rule cap_id[OF S(5) c(1)])
  obtain orig where orig: "c_parent c = Some orig" using cap_monitor[OF S(5) c(1)] c(2) by blast
  have leaf: "filter (\<lambda>v. c_id v \<noteq> cid \<and> descends_b (m_caps s) (c_id v) cid) (live_caps s) = []"
    unfolding filter_empty_conv descends_b_iff[OF S(5)] using no_copies_root[OF S(5,2) _ c(1) orig] by blast
  have none: "(if R = {} then t else cleanup_one v R t) = cleanup_one v R t" for R v t by simp
  show ?thesis
    unfolding narrow_cap_def Let_def id none leaf by (simp add: delete_map_keys_def)
qed

section \<open>Deleting one capability\<close>

lemma op_state_rel_delete:
  fixes sl pd :: "32 word"
  assumes rel: "op_state_rel cfg m D P s st" and pd: "pd < pd_cnt s m"
    and sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)" and live: "live_C (get_c_cap s m pd sl) \<noteq> 0"
    and ac: "m_caps st cid = Some ac" "cap_matches cfg st pd sl (get_c_cap s m pd sl) ac"
    and P': "P' = (if to_kind (kind_C (get_c_obj s m (object_C (get_c_cap s m pd sl)))) = Buffer \<and>
        rights_C (get_c_cap s m pd sl) AND MASK_RW \<noteq> 0
      then insert (pd, object_C (get_c_cap s m pd sl)) P else P)"
  shows "op_state_rel cfg m D P'
    (heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := live_C_update (\<lambda>_. 0) (get_c_cap s m pd sl)))
      (s\<lparr>phantom_machine_state_'' := plat_do_revoke pd sl (phantom_machine_state_'' s)\<rparr>))
    (st\<lparr>m_caps := (m_caps st)(cid := None)\<rparr>)"
    (is "op_state_rel cfg m D P' ?t ?st")
proof -
  let ?cc = "get_c_cap s m pd sl"
  let ?dead = "live_C_update (\<lambda>_. 0) ?cc"
  note r = op_state_relD[OF rel]
  note b = slot_facts[OF rel pd sl(2)]
  have mon: "mon_valid ?t m" "pd_cnt ?t m = pd_cnt s m" "obj_cnt ?t m = obj_cnt s m"
    and heaps: "heap_agentic_object_C ?t = heap_agentic_object_C s"
      "\<And>q. slots_C (get_c_pd ?t m q) = slots_C (get_c_pd s m q)"
      "\<And>q. taint_C (get_c_pd ?t m q) = taint_C (get_c_pd s m q)"
      "\<And>q. suspensions_C (get_c_pd ?t m q) = suspensions_C (get_c_pd s m q)"
      "\<And>q. failed_C (get_c_pd ?t m q) = failed_C (get_c_pd s m q)"
    using r(1) by simp_all
  have plat: "plat_running (phantom_machine_state_'' ?t) = plat_running (phantom_machine_state_'' s)"
    "plat_contents (phantom_machine_state_'' ?t) = plat_contents (phantom_machine_state_'' s)"
    "plat_queue (phantom_machine_state_'' ?t) = plat_queue (phantom_machine_state_'' s)"
    "plat_inflight (phantom_machine_state_'' ?t) = plat_inflight (phantom_machine_state_'' s)"
    "plat_access (phantom_machine_state_'' ?t) = plat_access (phantom_machine_state_'' s)"
    by (simp_all add: plat_do_revoke_def plat_set_cap_def)
  have pcaps: "plat_caps (phantom_machine_state_'' ?t) q k =
      (if q = pd \<and> k = sl then None else plat_caps (phantom_machine_state_'' s) q k)" for q k
    by (simp add: plat_do_revoke_def plat_set_cap_def)
  have slot: "get_c_cap ?t m q k = (if q = pd \<and> k = sl then ?dead else get_c_cap s m q k)"
    if "q < pd_cnt s m" "k \<le> slots_C (get_c_pd s m q)" for q k
    using cap_ptr_eq_iff[OF slot_facts(1)[OF rel that] b(1) slot_facts(2)[OF rel that] b(2), of m] by simp
  have rights: "c_memory_rights ?t m q x = c_memory_rights s m q x"
    if q: "q < pd_cnt s m" and same: "\<not> (q = pd \<and> x = object_C ?cc \<and> rights_C ?cc AND MASK_RW \<noteq> 0)" for q x
  proof -
    have "c_memory_rights_upto ?t m q x n = c_memory_rights_upto s m q x n"
      if "n \<le> unat (slots_C (get_c_pd s m q))" for n
      using that
    proof (induction n)
      case (Suc n)
      then have n: "n < unat (slots_C (get_c_pd s m q))" by simp
      note s1 = slot[OF q index_slot(3)[OF n]]
      have IH: "c_memory_rights_upto ?t m q x n = c_memory_rights_upto s m q x n"
        by (rule Suc.IH) (use n in linarith)
      show ?case unfolding c_memory_rights_upto.simps Let_def IH s1 using same
        by (cases "q = pd \<and> of_nat (Suc n) = sl") (auto simp del: of_nat_Suc)
    qed simp
    then show ?thesis unfolding c_memory_rights_def heaps by simp
  qed
  have kernel: "kernel_rel P' m ?t"
    unfolding kernel_rel_def Let_def mon(2,3) heaps plat
  proof (intro conjI allI impI, goal_cases)
    case (1 q k)
    then have q: "q < pd_cnt s m" "1 \<le> k" "k \<le> slots_C (get_c_pd s m q)" by simp_all
    have old: "plat_caps (phantom_machine_state_'' s) q k = (let cc = get_c_cap s m q k in
        if live_C cc \<noteq> 0 then Some (object_C cc, rights_C cc, badge_C cc) else None)"
      using r(2) q unfolding kernel_rel_def Let_def by blast
    show ?case
    proof (cases "q = pd \<and> k = sl")
      case True
      show ?thesis unfolding slot[OF q(1,3)] pcaps if_P[OF True] by simp
    next
      case False
      show ?thesis unfolding slot[OF q(1,3)] pcaps if_not_P[OF False] using old by (simp add: Let_def)
    qed
  next
    case (2 x q)
    then show ?case using r(2) unfolding kernel_rel_def Let_def by blast
  next
    case (3 x q)
    then have x: "x < obj_cnt s m" "q < pd_cnt s m" "to_kind (kind_C (get_c_obj s m x)) = Buffer"
        "q \<noteq> server_C (get_c_obj s m x)" "(q, x) \<notin> P'" by simp_all
    have "(q, x) \<notin> P" using x(5) P' by (auto split: if_splits)
    then have "plat_access (phantom_machine_state_'' s) x q = c_memory_rights s m q x"
      using r(2) x(1-4) unfolding kernel_rel_def Let_def by blast
    moreover have "\<not> (q = pd \<and> x = object_C ?cc \<and> rights_C ?cc AND MASK_RW \<noteq> 0)"
    proof
      assume a: "q = pd \<and> x = object_C ?cc \<and> rights_C ?cc AND MASK_RW \<noteq> 0"
      then have "P' = insert (q, x) P" unfolding P' using x(3) by simp
      then show False using x(5) by blast
    qed
    ultimately show ?case using rights[OF x(2)] by simp
  qed
  have old: "m_caps st i = Some d \<and> i \<noteq> cid" if "m_caps ?st i = Some d" for i d
    using that by (simp split: if_splits)
  have kept: "\<exists>c. m_caps st i = Some c \<and> names_eq c c'" if "m_caps ?st i = Some c'" for i c'
    using old[OF that] by (auto simp: names_eq_def)
  have names: "caps_named ?st" "badge_owner ?st" "slot_order ?st"
    using names_kept[where st=st and st'="?st", OF kept] r(4-6) by simp_all
  have matches: "cap_matches cfg ?st = cap_matches cfg st" by (intro ext) (simp add: cap_matches_def)
  have only: "i = cid" if "m_caps st i = Some d" "cap_matches cfg st pd sl cd d" for i d cd
  proof (rule slot_order_unique[OF r(6) that(1) ac(1)])
    show "c_holder d = c_holder ac" "c_slot d = c_slot ac" using that(2) ac(2) unfolding cap_matches_def by simp_all
    show "c_holder d \<noteq> monitor_pd" using that(2) pd_name_monitor[OF rel pd] unfolding cap_matches_def by simp
  qed
  show ?thesis
    unfolding op_state_rel_def mon(2,3) heaps matches
  proof (intro conjI)
    show "mon_valid ?t m" "kernel_rel P' m ?t" "c_cfg_ok cfg" by (fact mon(1) kernel r(3))+
    show "caps_named ?st" "badge_owner ?st" "slot_order ?st" by (fact names)+
    show "pd_cnt s m \<le> 16" "obj_cnt s m \<le> 32" by (fact r(7,8))+
    show "dom (m_pds ?st) = insert monitor_pd (c_pd_name cfg ` {pd. pd < pd_cnt s m})" using r(9) by simp
    show "dom (m_objects ?st) = c_obj_name cfg ` {ob. ob < obj_cnt s m}" using r(10) by simp
    show "\<forall>q < pd_cnt s m. \<exists>ap. m_pds ?st (c_pd_name cfg q) = Some ap \<and>
        pd_rel cfg (phantom_machine_state_'' ?t) (q \<in> D) q (get_c_pd ?t m q) ap"
    proof (intro allI impI)
      fix q assume "q < pd_cnt s m"
      then obtain ap where "m_pds st (c_pd_name cfg q) = Some ap"
        "pd_rel cfg (phantom_machine_state_'' s) (q \<in> D) q (get_c_pd s m q) ap" by (rule op_state_rel_pd[OF rel])
      then show "\<exists>ap. m_pds ?st (c_pd_name cfg q) = Some ap \<and>
          pd_rel cfg (phantom_machine_state_'' ?t) (q \<in> D) q (get_c_pd ?t m q) ap"
        unfolding pd_rel_def heaps plat by simp
    qed
    show "\<forall>x < obj_cnt s m. \<exists>ao. m_objects ?st (c_obj_name cfg x) = Some ao \<and>
        obj_rel cfg (phantom_machine_state_'' ?t) (pd_cnt s m) x (get_c_obj s m x) ao"
    proof (intro allI impI)
      fix x assume "x < obj_cnt s m"
      then obtain ax where "m_objects st (c_obj_name cfg x) = Some ax"
        "obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) x (get_c_obj s m x) ax" by (rule op_state_rel_obj[OF rel])
      then show "\<exists>ao. m_objects ?st (c_obj_name cfg x) = Some ao \<and>
          obj_rel cfg (phantom_machine_state_'' ?t) (pd_cnt s m) x (get_c_obj s m x) ao"
        unfolding obj_rel_def plat by simp
    qed
    show "\<forall>q < pd_cnt s m. \<forall>k. 1 \<le> k \<and> k \<le> slots_C (get_c_pd s m q) \<longrightarrow>
      (let cc = get_c_cap ?t m q k in
       object_C cc < obj_cnt s m \<and> valid_rights_word (rights_C cc) \<and> valid_rights_word (issued_C cc) \<and>
       badge_C cc \<le> 255 \<and>
       (live_C cc \<noteq> 0 \<longrightarrow>
         ((badge_C cc = 0) \<longleftrightarrow> to_kind (kind_C (get_c_obj s m (object_C cc))) \<in> {Buffer, Store}) \<and>
         (\<exists>i ac. m_caps ?st i = Some ac \<and> cap_matches cfg st q k cc ac)))"
    proof (intro allI impI, elim conjE)
      fix q k assume a: "q < pd_cnt s m" "1 \<le> k" "k \<le> slots_C (get_c_pd s m q)"
      note c = op_state_rel_capD[OF rel a]
      show "let cc = get_c_cap ?t m q k in
         object_C cc < obj_cnt s m \<and> valid_rights_word (rights_C cc) \<and> valid_rights_word (issued_C cc) \<and>
         badge_C cc \<le> 255 \<and>
         (live_C cc \<noteq> 0 \<longrightarrow>
           ((badge_C cc = 0) \<longleftrightarrow> to_kind (kind_C (get_c_obj s m (object_C cc))) \<in> {Buffer, Store}) \<and>
           (\<exists>i ac. m_caps ?st i = Some ac \<and> cap_matches cfg st q k cc ac))"
      proof (cases "q = pd \<and> k = sl")
        case True
        have s1: "get_c_cap ?t m q k = ?dead" using slot[OF a(1,3)] True by simp
        show ?thesis unfolding s1 Let_def using True c by simp
      next
        case False
        have ex: "\<exists>i ac. m_caps ?st i = Some ac \<and> cap_matches cfg st q k (get_c_cap s m q k) ac"
          if live': "live_C (get_c_cap s m q k) \<noteq> 0"
        proof -
          obtain i d where d: "m_caps st i = Some d" "cap_matches cfg st q k (get_c_cap s m q k) d"
            using c(5) live' by blast
          have "i \<noteq> cid"
          proof
            assume "i = cid"
            then have "d = ac" using d(1) ac(1) by simp
            then have "c_pd_name cfg q = c_pd_name cfg pd" "unat k = unat sl"
              using d(2) ac(2) unfolding cap_matches_def by simp_all
            then have "q = pd" "k = sl" using pd_name_eq[OF rel a(1) pd] unat_inj by blast+
            then show False using False by blast
          qed
          then have "m_caps ?st i = Some d" using d(1) by simp
          then show ?thesis using d(2) by blast
        qed
        have s1: "get_c_cap ?t m q k = get_c_cap s m q k" using slot[OF a(1,3)] False by simp
        show ?thesis unfolding s1 Let_def using c ex by simp
      qed
    qed
    show "\<forall>i d. m_caps ?st i = Some d \<and> c_holder d \<noteq> monitor_pd \<longrightarrow>
      (\<exists>q < pd_cnt s m. \<exists>k. 1 \<le> k \<and> k \<le> slots_C (get_c_pd s m q) \<and>
        live_C (get_c_cap ?t m q k) \<noteq> 0 \<and> cap_matches cfg st q k (get_c_cap ?t m q k) d)"
    proof (intro allI impI, elim conjE)
      fix i d assume d: "m_caps ?st i = Some d" and h: "c_holder d \<noteq> monitor_pd"
      note d0 = old[OF d]
      obtain q k where q: "q < pd_cnt s m" "1 \<le> k" "k \<le> slots_C (get_c_pd s m q)"
        "live_C (get_c_cap s m q k) \<noteq> 0" "cap_matches cfg st q k (get_c_cap s m q k) d"
        using op_state_rel_cap_slot[OF rel conjunct1[OF d0] h] by blast
      have ne: "\<not> (q = pd \<and> k = sl)" using only[OF conjunct1[OF d0]] q(5) d0 by blast
      have "get_c_cap ?t m q k = get_c_cap s m q k" by (rule trans[OF slot[OF q(1,3)] if_not_P[OF ne]])
      then show "\<exists>q < pd_cnt s m. \<exists>k. 1 \<le> k \<and> k \<le> slots_C (get_c_pd s m q) \<and>
          live_C (get_c_cap ?t m q k) \<noteq> 0 \<and> cap_matches cfg st q k (get_c_cap ?t m q k) d"
        using q by (metis (no_types, lifting))
    qed
  qed
qed

section \<open>Clean-up while a domain may be suspended\<close>

text \<open>\<open>same_run\<close> says that a step left suspensions, failures and the platform's health as they were.\<close>

definition same_run :: "agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "same_run m s t \<equiv>
    pd_cnt t m = pd_cnt s m \<and>
    (\<forall>q. suspensions_C (get_c_pd t m q) = suspensions_C (get_c_pd s m q) \<and>
      failed_C (get_c_pd t m q) = failed_C (get_c_pd s m q)) \<and>
    plat_ok (phantom_machine_state_'' t) = plat_ok (phantom_machine_state_'' s)"

lemma lost_clean_up:
  assumes rel: "op_state_rel cfg m D P t st1" and pd: "pd < pd_cnt t m" and ob: "ob < obj_cnt t m"
    and pok: "plat_ok (phantom_machine_state_'' t)"
    and s0: "caps_named s0" "badge_owner s0" "queue_has_write s0" "inv_holder_mapped s0"
    and loss: "one_loss s0 st1 cid c (bits_to_rights removed)"
    and c: "c_obj c = c_obj_name cfg ob" "c_holder c = c_pd_name cfg pd"
      "c_badge c = (if badge = 0 then None else Some (unat badge))"
    and badge: "badge = 0 \<longleftrightarrow> to_kind (kind_C (get_c_obj t m ob)) \<in> {Buffer, Store}"
    and kept: "Write \<in> c_rights c \<Longrightarrow> Write \<notin> bits_to_rights removed \<Longrightarrow>
        Write \<in> bits_to_rights kept"
    and pending: "to_kind (kind_C (get_c_obj t m ob)) = Buffer \<Longrightarrow> removed AND MASK_RW = 0 \<Longrightarrow>
        (pd, ob) \<notin> P"
    and only: "P \<subseteq> {(pd, ob)}" and v: "names_eq c v"
  shows "clean_up' m pd ob badge removed kept \<bullet> t
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> same_run m t s' \<and>
        op_state_rel cfg m D {} s' (leave_servers s0 (cleanup_one v (bits_to_rights removed) st1)) \<and>
        queue_has_write (leave_servers s0 (cleanup_one v (bits_to_rights removed) st1)) \<rbrace>"
proof -
  have P: "P - {(pd, ob)} = {}" using only by blast
  note abs = clean_up'_refines[OF rel pd ob pok s0 loss c badge kept pending v, unfolded P]
  have b: "pd < 16" "ob < 32" "pd_cnt t m \<le> 16" using pd ob op_state_relD(7,8)[OF rel] by simp_all
  have conc: "clean_up' m pd ob badge removed kept \<bullet> t
      \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = c_clean_up m pd ob badge removed kept t \<rbrace>"
    by (rule runs_to_weaken[OF clean_up'_ok[OF op_state_relD(1)[OF rel] b(1,2) caps_in_bounds_rel[OF rel pd] b(3) pok]])
      (auto simp: c_clean_up_def Let_def split: if_splits exception_or_result_splits)
  show ?thesis
    by (rule runs_to_weaken[OF runs_to_conj[THEN iffD2, OF conjI[OF abs conc]]])
      (auto simp: same_run_def split: exception_or_result_splits)
qed

text \<open>The state after \<open>begin\<close>, and the domains that it stopped.\<close>

definition c_begun :: "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 8 word \<Rightarrow> lifted_globals
    \<Rightarrow> lifted_globals" where
  "c_begun m pd wait s = (if wait = 0 then s else c_pause m pd s)"

definition stopped :: "32 word \<Rightarrow> 8 word \<Rightarrow> 32 word set" where
  "stopped pd wait = (if wait = 0 then {} else {pd})"

lemma c_begun_simps [simp]:
  "heap_agentic_cap_C (c_begun m pd wait s) = heap_agentic_cap_C s"
  "heap_agentic_object_C (c_begun m pd wait s) = heap_agentic_object_C s"
  "pd_cnt (c_begun m pd wait s) m = pd_cnt s m"
  "obj_cnt (c_begun m pd wait s) m = obj_cnt s m"
  "slots_C (get_c_pd (c_begun m pd wait s) m q) = slots_C (get_c_pd s m q)"
  "mon_valid (c_begun m pd wait s) m = mon_valid s m"
  "plat_ok (phantom_machine_state_'' (c_begun m pd wait s)) = plat_ok (phantom_machine_state_'' s)"
  by (simp_all add: c_begun_def c_pause_def)

lemma begin'_refines:
  assumes rel: "base_state_rel cfg m s st" and pd: "pd < pd_cnt s m" and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "begin' m pd wait \<bullet> s \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = c_begun m pd wait s \<rbrace>"
    and "op_state_rel cfg m (stopped pd wait) {} (c_begun m pd wait s) st"
    and "suspensions_C (get_c_pd (c_begun m pd wait s) m pd) = (if wait = 0 then 0 else 1)"
    and "failed_C (get_c_pd (c_begun m pd wait s) m pd) = 0"
proof -
  note op = base_state_rel_op[OF rel]
  note dom = base_state_rel_pdD(2,3)[OF rel pd]
  have pd16: "pd < 16" using pd op_state_relD(7)[OF op] by simp
  show "begin' m pd wait \<bullet> s \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = c_begun m pd wait s \<rbrace>"
    by (rule runs_to_weaken[OF begin'_ok[OF op_state_relD(1)[OF op] pd16 dom pok]])
      (auto simp: c_begun_def c_pause_def split: exception_or_result_splits if_splits)
  show "op_state_rel cfg m (stopped pd wait) {} (c_begun m pd wait s) st"
    using op pause_refines[OF op pd] by (simp add: c_begun_def stopped_def)
  show "suspensions_C (get_c_pd (c_begun m pd wait s) m pd) = (if wait = 0 then 0 else 1)"
    "failed_C (get_c_pd (c_begun m pd wait s) m pd) = 0"
    using dom by (simp_all add: c_begun_def c_pause_def)
qed

lemma end'_refines:
  assumes rel: "op_state_rel cfg m (stopped pd wait) {} t fin" and pd: "pd < pd_cnt t m"
    and pok: "plat_ok (phantom_machine_state_'' t)"
    and dom: "suspensions_C (get_c_pd t m pd) = (if wait = 0 then 0 else 1)" "failed_C (get_c_pd t m pd) = 0"
  shows "end' m pd wait 1 \<bullet> t
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> op_state_rel cfg m {} {} s' fin \<and> plat_ok (phantom_machine_state_'' s') \<rbrace>"
proof -
  have pd16: "pd < 16" using pd op_state_relD(7)[OF rel] by simp
  note ok = end'_ok[OF op_state_relD(1)[OF rel] pd16 dom pok]
  show ?thesis
  proof (cases "wait = 0")
    case True
    then show ?thesis using rel pok
      by (intro runs_to_weaken[OF ok]) (auto simp: stopped_def split: exception_or_result_splits)
  next
    case False
    then have "op_state_rel cfg m {} {} (c_unpause m pd t) fin"
      using unpause_refines[OF _ pd] rel by (simp add: stopped_def)
    then show ?thesis using False pok
      by (intro runs_to_weaken[OF ok]) (auto simp: c_unpause_def split: exception_or_result_splits)
  qed
qed

text \<open>\<open>clean_up\<close> and \<open>end\<close> together, from any state that still has the domain stopped.\<close>

lemma end'_after:
  assumes rel: "base_state_rel cfg m s st" and pd: "pd < pd_cnt s m" and pok: "plat_ok (phantom_machine_state_'' s)"
    and run: "same_run m (c_begun m pd wait s) t" "same_run m t t'"
    and fin: "op_state_rel cfg m (stopped pd wait) {} t' fin"
  shows "end' m pd wait 1 \<bullet> t'
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> op_state_rel cfg m {} {} s' fin \<and> plat_ok (phantom_machine_state_'' s') \<rbrace>"
  using begin'_refines(3,4)[OF rel pd pok, of wait] run pd pok
  by (intro end'_refines[OF fin]) (simp_all add: same_run_def)

section \<open>The end of a request\<close>

lemma request_done:
  assumes rel: "state_rel cfg m s st" and exec: "exec_action a st = Some (v, fin)"
    and op: "op_state_rel cfg m {} {} s' fin" and queue: "queue_has_write fin"
  shows "state_rel cfg m s' fin"
proof -
  have "core_inv fin" using step_core[OF state_rel_core_inv[OF rel]] exec unfolding step_def by blast
  then show ?thesis using op queue unfolding state_rel_def core_inv_def by (blast intro: base_state_relI)
qed

lemma exec_revoke:
  assumes s: "cut_inv st" and c: "m_caps st cid = Some c" "c_holder c \<noteq> monitor_pd"
  shows "exec_action (OpRevoke monitor_pd cid) st =
    Some (RetUnit, leave_servers st (cleanup_one c (c_rights c) (st\<lparr>m_caps := (m_caps st)(cid := None)\<rparr>)))"
  using c by (simp add: exec_action_def exec_raw_def revoke_tree_leaf[OF s c])

lemma exec_narrow:
  assumes s: "cut_inv st" and c: "m_caps st cid = Some c" "c_holder c \<noteq> monitor_pd" and rs: "rs \<subseteq> c_issued c"
  shows "exec_action (OpNarrow monitor_pd cid rs) st =
    Some (RetCap cid, leave_servers st (cleanup_one (c\<lparr>c_rights := c_rights c \<inter> rs, c_issued := rs\<rparr>)
        (c_rights c - rs)
      (st\<lparr>m_caps := (m_caps st)(cid \<mapsto> c\<lparr>c_rights := c_rights c \<inter> rs, c_issued := rs\<rparr>)\<rparr>)))"
  using c rs by (simp add: exec_action_def exec_raw_def narrow_cap_leaf[OF s c])

section \<open>Revoking a capability\<close>

definition c_delete :: "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals
    \<Rightarrow> lifted_globals" where
  "c_delete m pd sl s =
    heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := live_C_update (\<lambda>_. 0) (h (cap_ptr m pd sl))))
      (s\<lparr>phantom_machine_state_'' := plat_do_revoke pd sl (phantom_machine_state_'' s)\<rparr>)"

lemma bits_to_rights_none: "bits_to_rights r = {} \<Longrightarrow> r AND MASK_RW = 0"
  using bits_to_rights_rw_iff[of r] by blast

lemma revoke_clean_up:
  fixes cfg m s st pd sl
  defines "slotc \<equiv> get_c_cap s m pd sl"
  assumes rel: "op_state_rel cfg m D {} s st" and pd: "pd < pd_cnt s m"
    and sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)" and live: "live_C slotc \<noteq> 0"
    and ac: "m_caps st cid = Some ac" "cap_matches cfg st pd sl slotc ac"
    and inv: "base_inv st" "queue_has_write st" and pok: "plat_ok (phantom_machine_state_'' s)"
  defines "fin \<equiv> leave_servers st (cleanup_one ac (c_rights ac) (st\<lparr>m_caps := (m_caps st)(cid := None)\<rparr>))"
  shows "same_run m s (c_delete m pd sl s)"
    and "clean_up' m pd (object_C slotc) (badge_C slotc) (rights_C slotc) 0 \<bullet> (c_delete m pd sl s)
      \<lbrace> \<lambda>Res r s'. r = 1 \<and> same_run m (c_delete m pd sl s) s' \<and>
          op_state_rel cfg m D {} s' fin \<and> queue_has_write fin \<rbrace>"
proof -
  let ?ob = "object_C slotc" and ?t = "c_delete m pd sl s"
  define P where "P = (if to_kind (kind_C (get_c_obj s m ?ob)) = Buffer \<and> rights_C slotc AND MASK_RW \<noteq> 0
    then {(pd, ?ob)} else {})"
  note C = op_state_rel_capD[OF rel pd sl, folded slotc_def]
  have am: "c_holder ac = c_pd_name cfg pd" "c_obj ac = c_obj_name cfg ?ob" "c_rights ac = bits_to_rights (rights_C slotc)"
    "c_badge ac = (if badge_C slotc = 0 then None else Some (unat (badge_C slotc)))"
    using ac(2) unfolding cap_matches_def by simp_all
  show run: "same_run m s ?t" by (simp add: same_run_def c_delete_def)
  have t: "?t = heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := live_C_update (\<lambda>_. 0) slotc))
      (s\<lparr>phantom_machine_state_'' := plat_do_revoke pd sl (phantom_machine_state_'' s)\<rparr>)"
    unfolding c_delete_def by (subst cap_heap_upd_const) (simp add: slotc_def)
  have rel1: "op_state_rel cfg m D P ?t (st\<lparr>m_caps := (m_caps st)(cid := None)\<rparr>)"
    unfolding t slotc_def
    by (rule op_state_rel_delete[OF rel pd sl live[unfolded slotc_def] ac(1) ac(2)[unfolded slotc_def]])
      (simp add: P_def slotc_def)
  have loss: "one_loss st (st\<lparr>m_caps := (m_caps st)(cid := None)\<rparr>) cid ac (bits_to_rights (rights_C slotc))"
    unfolding one_loss_def using ac(1) am(1,3) pd_name_monitor[OF rel pd] by (auto intro!: exI[of _ None])
  have obj: "get_c_obj ?t m ?ob = get_c_obj s m ?ob" by (simp add: c_delete_def)
  have b: "pd < pd_cnt ?t m" "?ob < obj_cnt ?t m" "plat_ok (phantom_machine_state_'' ?t)"
    using C(1) pd pok by (simp_all add: c_delete_def)
  have s0: "caps_named st" "badge_owner st" "inv_holder_mapped st"
    using op_state_relD(4,5)[OF rel] inv(1) unfolding base_inv_def by blast+
  have badge: "badge_C slotc = 0 \<longleftrightarrow> to_kind (kind_C (get_c_obj ?t m ?ob)) \<in> {Buffer, Store}"
    unfolding obj using C(5) live by blast
  show "clean_up' m pd ?ob (badge_C slotc) (rights_C slotc) 0 \<bullet> ?t
      \<lbrace> \<lambda>Res r s'. r = 1 \<and> same_run m ?t s' \<and> op_state_rel cfg m D {} s' fin \<and>
          queue_has_write fin \<rbrace>"
    unfolding fin_def am(3)
    by (rule lost_clean_up[OF rel1 b s0(1,2) inv(2) s0(3) loss am(2,1,4) badge])
      (auto simp: P_def am(3) names_eq_def)
qed

theorem agentic_revoke'_refines:
  assumes rel: "state_rel cfg m s st" and pd: "pd < pd_cnt s m"
    and sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)" and live: "live_C (get_c_cap s m pd sl) \<noteq> 0"
    and ac: "m_caps st cid = Some ac" "cap_matches cfg st pd sl (get_c_cap s m pd sl) ac"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_revoke' m pd sl \<bullet> s
    \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and> value_C r = 0 \<and> plat_ok (phantom_machine_state_'' s') \<and>
        (\<exists>st'. exec_action (OpRevoke monitor_pd cid) st = Some (RetUnit, st') \<and> state_rel cfg m s' st') \<rbrace>"
proof -
  note base = state_rel_base[OF rel]
  note op = base_state_rel_op[OF base]
  note mv = op_state_relD(1)[OF op]
  note inv = base_state_rel_parts(3,4)[OF base]
  have b: "pd < 16" "sl < 65" using slot_facts[OF op pd sl(2)] by simp_all
  have slots: "\<forall>q < pd_cnt s m. slots_C (get_c_pd s m q) \<le> 64" using op_state_rel_slots[OF op] by blast
  have ob: "object_C (get_c_cap s m pd sl) < 32"
    using op_state_rel_capD(1)[OF op pd sl] op_state_relD(8)[OF op] by simp
  have h: "c_holder ac \<noteq> monitor_pd" using ac(2) pd_name_monitor[OF op pd] unfolding cap_matches_def by simp
  note exec = exec_revoke[OF base_state_rel_cut_inv[OF base] ac(1) h]
  let ?fin = "leave_servers st (cleanup_one ac (c_rights ac) (st\<lparr>m_caps := (m_caps st)(cid := None)\<rparr>))"
  let ?cc = "get_c_cap s m pd sl"
  have body: "clean_up' m pd (object_C ?cc) (badge_C ?cc) (rights_C ?cc) 0 \<bullet> (c_delete m pd sl (c_begun m pd wait s))
      \<lbrace> \<lambda>Res r t. r = 1 \<and> (end' m pd wait 1 \<bullet> t
        \<lbrace> \<lambda>Res r s'. r = 1 \<and> plat_ok (phantom_machine_state_'' s') \<and>
            state_rel cfg m s' ?fin \<rbrace>) \<rbrace>" for wait
  proof -
    let ?s = "c_begun m pd wait s"
    have p: "get_c_cap ?s m pd sl = ?cc" "pd < pd_cnt ?s m" "sl \<le> slots_C (get_c_pd ?s m pd)"
      "plat_ok (phantom_machine_state_'' ?s)" using pd sl pok by simp_all
    note clean = revoke_clean_up[OF begin'_refines(2)[OF base pd pok] p(2) sl(1) p(3) _ ac(1) _ inv p(4), unfolded p(1), OF live ac(2)]
    have last: "end' m pd wait 1 \<bullet> t
        \<lbrace> \<lambda>Res r s'. r = 1 \<and> plat_ok (phantom_machine_state_'' s') \<and> state_rel cfg m s' ?fin \<rbrace>"
      if t: "same_run m (c_delete m pd sl ?s) t" "op_state_rel cfg m (stopped pd wait) {} t ?fin" "queue_has_write ?fin" for t
      by (rule runs_to_weaken[OF end'_after[OF base pd pok clean(1) t(1,2)]])
        (use request_done[OF rel exec _ t(3)] in \<open>auto split: exception_or_result_splits\<close>)
    show ?thesis by (rule runs_to_weaken[OF clean(2)]) (auto intro: last split: exception_or_result_splits)
  qed
  have valid: "valid_slot' m pd sl \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> r \<noteq> 0 \<rbrace>"
    by (rule runs_to_weaken[OF valid_slot'_spec[OF mv op_state_relD(7)[OF op] slots]])
      (use pd sl live in \<open>auto split: exception_or_result_splits\<close>)
  show ?thesis
    unfolding agentic_revoke'_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF valid])
    apply (clarsimp split: exception_or_result_splits)
    apply runs_to_vcg
    subgoal by (rule b(2))
    subgoal by (rule b(1))
    subgoal by (rule mon_validD(1)[OF mv])
    subgoal by (rule mon_validD(3)[OF mv b])
    subgoal by (rule ob)
    unfolding array_ptr_index_obj_ptr[OF ob]
    apply (rule runs_to_weaken[OF must_wait'_spec[OF mv ob]])
    apply (clarsimp split: exception_or_result_splits)
    subgoal for _ v
      supply begin'_refines(1)[OF base pd pok, runs_to_vcg] agentic_plat_revoke'_ok[runs_to_vcg]
      apply (runs_to_vcg (nosplit))
      subgoal using pok by simp
      apply (rule runs_to_weaken[OF body[of v, unfolded c_delete_def]])
      apply (clarsimp split: exception_or_result_splits)
      apply (runs_to_vcg (nosplit))
      apply (rule runs_to_weaken, assumption)
      apply (clarsimp split: exception_or_result_splits)
      apply (rule runs_to_weaken[OF reply'_spec])
      apply (clarsimp simp: exec split: exception_or_result_splits)
      done
    done
qed

text \<open>A slot that holds nothing cannot be revoked, and the request changes nothing.\<close>

theorem agentic_revoke'_no_such_slot:
  assumes mv: "mon_valid s m" and bounds: "pd_cnt s m \<le> 16" "\<forall>q < pd_cnt s m. slots_C (get_c_pd s m q) \<le> 64"
    and none: "\<not> (pd < pd_cnt s m \<and> 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<and>
        live_C (get_c_cap s m pd sl) \<noteq> 0)"
  shows "agentic_revoke' m pd sl \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> status_C r = AGENTIC_NO_SUCH_SLOT \<and> value_C r = 0 \<rbrace>"
proof -
  have "valid_slot' m pd sl \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> r = 0 \<rbrace>"
    by (rule runs_to_weaken[OF valid_slot'_spec[OF mv bounds]])
      (use none in \<open>auto split: exception_or_result_splits\<close>)
  then show ?thesis
    unfolding agentic_revoke'_def
    supply reply'_spec[runs_to_vcg]
    apply (runs_to_vcg (nosplit))
    apply (rule runs_to_weaken, assumption)
    apply (clarsimp split: exception_or_result_splits)
    apply runs_to_vcg
    done
qed

section \<open>Narrowing a capability\<close>

lemma bits_to_rights_subset: "a AND NOT b = 0 \<Longrightarrow> bits_to_rights a \<subseteq> bits_to_rights b"
  using bits_to_rights_diff[of a b] by simp

lemma narrow_words:
  fixes r rs i x :: "32 word"
  shows "r AND NOT (rs AND r) = 0 \<Longrightarrow> rs AND r = r"
    and "(r AND NOT (rs AND r)) AND x = 0 \<Longrightarrow> (rs AND r) AND x = r AND x"
    and "rs AND NOT i = 0 \<Longrightarrow> i AND NOT x = 0 \<Longrightarrow> rs AND NOT x = 0"
    and "r AND NOT x = 0 \<Longrightarrow> (rs AND r) AND NOT x = 0"
  by (auto simp: bit_eq_iff bit_simps)

definition c_narrow ::
  "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow>
      lifted_globals \<Rightarrow> lifted_globals" where
  "c_narrow m pd sl kept rs s =
    heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl :=
        issued_C_update (\<lambda>_. rs) (rights_C_update (\<lambda>_. kept) (h (cap_ptr m pd sl)))))
      (s\<lparr>phantom_machine_state_'' := plat_do_set_rights pd sl kept (phantom_machine_state_'' s)\<rparr>)"

text \<open>The C code writes the two fields one after the other.\<close>

lemma c_narrow_two:
  "heap_agentic_cap_C_update
      ((\<lambda>h. h(cap_ptr m pd sl := issued_C_update (\<lambda>_. rs) (h (cap_ptr m pd sl)))) \<circ>
       (\<lambda>h. h(cap_ptr m pd sl := rights_C_update (\<lambda>_. kept) (h (cap_ptr m pd sl)))))
      (s\<lparr>phantom_machine_state_'' := plat_do_set_rights pd sl kept (phantom_machine_state_'' s)\<rparr>) =
    c_narrow m pd sl kept rs s"
  unfolding c_narrow_def by (simp add: comp_def)

text \<open>If the capability loses no right, no server is left and no message loses its sender's right.\<close>

lemma no_loss:
  assumes loss: "one_loss s0 st cid c {}" and s0: "caps_named s0" "queue_has_write s0"
    and ob: "m_objects st (c_obj c) = Some ob"
  shows "leave_servers s0 st = st" and "queue_has_write st"
proof -
  show "leave_servers s0 st = st"
    by (rule lost_buffer_none) (simp add: one_loss_lost_buffer[OF loss s0(1) ob])
  have right: "has_badge_right st oid b r" if "has_badge_right s0 oid b r" for oid b r
    using one_loss_right[OF loss s0(1) that] by blast
  then show "queue_has_write st"
    using s0(2) one_lossD(4)[OF loss] unfolding queue_has_write_def by metis
qed

lemma narrow_clean_up:
  fixes cfg m s st pd sl rs
  defines "slotc \<equiv> get_c_cap s m pd sl"
  defines "kept \<equiv> rs AND rights_C slotc"
  defines "removed \<equiv> rights_C slotc AND NOT kept"
  assumes rel: "op_state_rel cfg m D {} s st" and pd: "pd < pd_cnt s m"
    and sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)" and live: "live_C slotc \<noteq> 0"
    and ac: "m_caps st cid = Some ac" "cap_matches cfg st pd sl slotc ac"
    and rs: "rs AND NOT (issued_C slotc) = 0"
    and inv: "base_inv st" "queue_has_write st" and pok: "plat_ok (phantom_machine_state_'' s)"
  defines "ac' \<equiv> ac\<lparr>c_rights := c_rights ac \<inter> bits_to_rights rs, c_issued := bits_to_rights rs\<rparr>"
  defines "fin \<equiv> leave_servers st (cleanup_one ac' (c_rights ac - bits_to_rights rs)
      (st\<lparr>m_caps := (m_caps st)(cid \<mapsto> ac')\<rparr>))"
  shows "same_run m s (c_narrow m pd sl kept rs s)"
    and "removed = 0 \<Longrightarrow> op_state_rel cfg m D {} (c_narrow m pd sl kept rs s) fin \<and> queue_has_write fin"
    and "removed \<noteq> 0 \<Longrightarrow> clean_up' m pd (object_C slotc)
        (badge_C slotc) removed kept \<bullet> (c_narrow m pd sl kept rs s)
      \<lbrace> \<lambda>Res r s'. r = 1 \<and> same_run m (c_narrow m pd sl kept rs s) s' \<and>
          op_state_rel cfg m D {} s' fin \<and> queue_has_write fin \<rbrace>"
proof -
  let ?ob = "object_C slotc" and ?t = "c_narrow m pd sl kept rs s"
  let ?st = "st\<lparr>m_caps := (m_caps st)(cid \<mapsto> ac')\<rparr>"
  let ?new = "issued_C_update (\<lambda>_. rs) (rights_C_update (\<lambda>_. kept) slotc)"
  define P where "P = (if to_kind (kind_C (get_c_obj s m ?ob)) = Buffer \<and> kept AND MASK_RW \<noteq> rights_C slotc AND MASK_RW
    then {(pd, ?ob)} else {})"
  note C = op_state_rel_capD[OF rel pd sl, folded slotc_def]
  have am: "c_holder ac = c_pd_name cfg pd" "c_obj ac = c_obj_name cfg ?ob" "c_rights ac = bits_to_rights (rights_C slotc)"
    "c_badge ac = (if badge_C slotc = 0 then None else Some (unat (badge_C slotc)))"
    using ac(2) unfolding cap_matches_def by simp_all
  have eq: "names_eq ac ac'" by (simp add: names_eq_def ac'_def)
  have words: "bits_to_rights kept = c_rights ac \<inter> bits_to_rights rs"
    "bits_to_rights removed = c_rights ac - bits_to_rights rs"
    unfolding removed_def bits_to_rights_diff unfolding kept_def bits_to_rights_inter am(3) by blast+
  have valid: "valid_rights_word kept" "valid_rights_word rs"
    using C(2,3) narrow_words(3)[OF rs] narrow_words(4) unfolding valid_rights_word_def kept_def by blast+
  show run: "same_run m s ?t" by (simp add: same_run_def c_narrow_def)
  have t: "?t = heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := ?new))
      (s\<lparr>phantom_machine_state_'' := plat_do_set_rights pd sl kept (phantom_machine_state_'' s)\<rparr>)"
    unfolding c_narrow_def by (subst cap_heap_upd_const) (simp add: slotc_def)
  have rel1: "op_state_rel cfg m D P ?t ?st"
  proof -
    have r: "rights_C ?new = kept" "object_C ?new = ?ob" "issued_C ?new = rs" by simp_all
    show ?thesis
      unfolding t
      apply (rule set_rights_refines[OF rel pd sl _ ac(1), of ?new ac' P, unfolded r])
      using live ac(2) valid eq words(1) by (simp_all add: P_def ac'_def flip: slotc_def)
  qed
  have loss: "one_loss st ?st cid ac (bits_to_rights removed)"
    unfolding one_loss_def words(2) using ac(1) eq pd_name_monitor[OF rel pd] am(1)
    by (auto intro!: exI[of _ "Some ac'"] simp: ac'_def)
  have obj: "get_c_obj ?t m ?ob = get_c_obj s m ?ob" by (simp add: c_narrow_def)
  have b: "pd < pd_cnt ?t m" "?ob < obj_cnt ?t m" "plat_ok (phantom_machine_state_'' ?t)"
    using C(1) pd pok by (simp_all add: c_narrow_def)
  have s0: "caps_named st" "badge_owner st" "inv_holder_mapped st"
    using op_state_relD(4,5)[OF rel] inv(1) unfolding base_inv_def by blast+
  have badge: "badge_C slotc = 0 \<longleftrightarrow> to_kind (kind_C (get_c_obj ?t m ?ob)) \<in> {Buffer, Store}"
    unfolding obj using C(5) live by blast
  show "clean_up' m pd ?ob (badge_C slotc) removed kept \<bullet> ?t
      \<lbrace> \<lambda>Res r s'. r = 1 \<and> same_run m ?t s' \<and> op_state_rel cfg m D {} s' fin \<and>
          queue_has_write fin \<rbrace>"
    unfolding fin_def words(2)[symmetric]
  proof (rule lost_clean_up[OF rel1 b s0(1,2) inv(2) s0(3) loss am(2,1,4) badge _ _ _ eq])
    show "Write \<in> bits_to_rights kept" if "Write \<in> c_rights ac" "Write \<notin> bits_to_rights removed"
      using that unfolding words by blast
    show "(pd, ?ob) \<notin> P" if "removed AND MASK_RW = 0"
      using narrow_words(2)[OF that[unfolded removed_def kept_def]] by (simp add: P_def kept_def)
  qed (simp add: P_def)
  show "op_state_rel cfg m D {} ?t fin \<and> queue_has_write fin" if none: "removed = 0"
  proof -
    have "kept = rights_C slotc" using narrow_words(1) none unfolding removed_def kept_def by blast
    then have P: "P = {}" by (simp add: P_def)
    have R: "c_rights ac - bits_to_rights rs = {}" unfolding words(2)[symmetric] none by simp
    obtain ob where ob: "m_objects ?st (c_obj ac) = Some ob"
      using op_state_rel_obj[OF rel C(1)] unfolding am(2) by auto
    note keep = no_loss[OF loss[unfolded none bits_to_rights_0] s0(1) inv(2) ob]
    have "fin = ?st" unfolding fin_def R cleanup_one_empty by (rule keep(1))
    then show ?thesis using rel1 keep(2) unfolding P by simp
  qed
qed

theorem agentic_narrow'_refines:
  assumes rel: "state_rel cfg m s st" and pd: "pd < pd_cnt s m"
    and sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)" and live: "live_C (get_c_cap s m pd sl) \<noteq> 0"
    and ac: "m_caps st cid = Some ac" "cap_matches cfg st pd sl (get_c_cap s m pd sl) ac"
    and rs: "rs AND NOT (issued_C (get_c_cap s m pd sl)) = 0"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "agentic_narrow' m pd sl rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and> value_C r = 0 \<and> plat_ok (phantom_machine_state_'' s') \<and>
        (\<exists>st'. exec_action (OpNarrow monitor_pd cid (bits_to_rights rs)) st = Some (RetCap cid, st') \<and>
          state_rel cfg m s' st') \<rbrace>"
proof -
  note base = state_rel_base[OF rel]
  note op = base_state_rel_op[OF base]
  note mv = op_state_relD(1)[OF op]
  note inv = base_state_rel_parts(3,4)[OF base]
  let ?cc = "get_c_cap s m pd sl"
  let ?kept = "rs AND rights_C ?cc" and ?removed = "rights_C ?cc AND NOT (rs AND rights_C ?cc)"
  let ?ac = "ac\<lparr>c_rights := c_rights ac \<inter> bits_to_rights rs, c_issued := bits_to_rights rs\<rparr>"
  let ?fin = "leave_servers st (cleanup_one ?ac (c_rights ac - bits_to_rights rs)
      (st\<lparr>m_caps := (m_caps st)(cid \<mapsto> ?ac)\<rparr>))"
  have b: "pd < 16" "sl < 65" using slot_facts[OF op pd sl(2)] by simp_all
  have slots: "\<forall>q < pd_cnt s m. slots_C (get_c_pd s m q) \<le> 64" using op_state_rel_slots[OF op] by blast
  have ob: "object_C ?cc < 32"
    using op_state_rel_capD(1)[OF op pd sl] op_state_relD(8)[OF op] by simp
  have h: "c_holder ac \<noteq> monitor_pd" using ac(2) pd_name_monitor[OF op pd] unfolding cap_matches_def by simp
  have issued: "bits_to_rights rs \<subseteq> c_issued ac"
    using bits_to_rights_subset[OF rs] ac(2) unfolding cap_matches_def by simp
  note exec = exec_narrow[OF base_state_rel_cut_inv[OF base] ac(1) h issued]
  have clean: "same_run m (c_begun m pd wait s) (c_narrow m pd sl ?kept rs (c_begun m pd wait s))"
    "?removed = 0 \<Longrightarrow> op_state_rel cfg m (stopped pd wait) {} (c_narrow m pd sl ?kept rs (c_begun m pd wait s))
        ?fin \<and>
      queue_has_write ?fin"
    "?removed \<noteq> 0 \<Longrightarrow> clean_up' m pd (object_C ?cc) (badge_C ?cc) ?removed ?kept \<bullet>
        (c_narrow m pd sl ?kept rs (c_begun m pd wait s))
      \<lbrace> \<lambda>Res r s'. r = 1 \<and> same_run m (c_narrow m pd sl ?kept rs (c_begun m pd wait s)) s' \<and>
          op_state_rel cfg m (stopped pd wait) {} s' ?fin \<and> queue_has_write ?fin \<rbrace>" for wait
    using narrow_clean_up[OF begin'_refines(2)[OF base pd pok, of wait], of pd sl cid ac rs] pd sl live ac rs inv pok
    by simp_all
  have last: "end' m pd wait 1 \<bullet> t
      \<lbrace> \<lambda>Res r s'. r = 1 \<and> plat_ok (phantom_machine_state_'' s') \<and> state_rel cfg m s' ?fin \<rbrace>"
    if t: "same_run m (c_narrow m pd sl ?kept rs (c_begun m pd wait s)) t"
      "op_state_rel cfg m (stopped pd wait) {} t ?fin" "queue_has_write ?fin" for t wait
    by (rule runs_to_weaken[OF end'_after[OF base pd pok clean(1) t(1,2)]])
      (use request_done[OF rel exec _ t(3)] in \<open>auto split: exception_or_result_splits\<close>)
  have plain: "end' m pd wait 1 \<bullet> (c_narrow m pd sl ?kept rs (c_begun m pd wait s))
      \<lbrace> \<lambda>Res r s'. r = 1 \<and> plat_ok (phantom_machine_state_'' s') \<and>
          state_rel cfg m s' ?fin \<rbrace>" if "?removed = 0" for wait
    by (rule last) (use clean(2)[OF that] in \<open>simp_all add: same_run_def\<close>)
  have body: "clean_up' m pd (object_C ?cc) (badge_C ?cc) ?removed ?kept \<bullet> (c_narrow m pd sl ?kept rs (c_begun m pd wait s))
      \<lbrace> \<lambda>Res r t. r = 1 \<and> (end' m pd wait 1 \<bullet> t
        \<lbrace> \<lambda>Res r s'. r = 1 \<and> plat_ok (phantom_machine_state_'' s') \<and>
            state_rel cfg m s' ?fin \<rbrace>) \<rbrace>"
    if "?removed \<noteq> 0" for wait
    by (rule runs_to_weaken[OF clean(3)[OF that]]) (auto intro: last split: exception_or_result_splits)
  have valid: "valid_slot' m pd sl \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> r \<noteq> 0 \<rbrace>"
    by (rule runs_to_weaken[OF valid_slot'_spec[OF mv op_state_relD(7)[OF op] slots]])
      (use pd sl live in \<open>auto split: exception_or_result_splits\<close>)
  have removed: "rights_C ?cc AND (NOT rs OR NOT (rights_C ?cc)) = ?removed" by simp
  show ?thesis
    unfolding agentic_narrow'_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF valid])
    apply (clarsimp split: exception_or_result_splits)
    apply (runs_to_vcg (nosplit))
    subgoal by (rule b(2))
    subgoal by (rule b(1))
    subgoal by (rule mon_validD(1)[OF mv])
    subgoal by (rule mon_validD(3)[OF mv b])
    subgoal using rs by contradiction
    subgoal by (rule ob)
    unfolding array_ptr_index_obj_ptr[OF ob]
    apply (rule runs_to_weaken[OF must_wait'_spec[OF mv ob]])
    apply (clarsimp split: exception_or_result_splits)
    subgoal for _ v
      supply begin'_refines(1)[OF base pd pok, runs_to_vcg] agentic_plat_narrow'_ok[runs_to_vcg]
      apply (runs_to_vcg (nosplit))
      subgoal using pok by simp
      subgoal
        unfolding removed c_narrow_two
        apply (rule runs_to_weaken[OF body[of v]], assumption)
        apply (clarsimp split: exception_or_result_splits)
        apply (runs_to_vcg (nosplit))
        apply (rule runs_to_weaken, assumption)
        apply (clarsimp split: exception_or_result_splits)
        apply (rule runs_to_weaken[OF reply'_spec])
        apply (clarsimp simp: exec split: exception_or_result_splits)
        done
      subgoal
        unfolding removed c_narrow_two
        apply (rule runs_to_weaken[OF plain[of v]])
        subgoal by blast
        apply (clarsimp split: exception_or_result_splits)
        apply (rule runs_to_weaken[OF reply'_spec])
        apply (clarsimp simp: exec split: exception_or_result_splits)
        done
      done
    done
qed

text \<open>A slot that holds nothing cannot be narrowed.\<close>

theorem agentic_narrow'_no_such_slot:
  assumes mv: "mon_valid s m" and bounds: "pd_cnt s m \<le> 16" "\<forall>q < pd_cnt s m. slots_C (get_c_pd s m q) \<le> 64"
    and none: "\<not> (pd < pd_cnt s m \<and> 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<and>
        live_C (get_c_cap s m pd sl) \<noteq> 0)"
  shows "agentic_narrow' m pd sl rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> status_C r = AGENTIC_NO_SUCH_SLOT \<and> value_C r = 0 \<rbrace>"
proof -
  have "valid_slot' m pd sl \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> r = 0 \<rbrace>"
    by (rule runs_to_weaken[OF valid_slot'_spec[OF mv bounds]])
      (use none in \<open>auto split: exception_or_result_splits\<close>)
  then show ?thesis
    unfolding agentic_narrow'_def
    supply reply'_spec[runs_to_vcg]
    apply (runs_to_vcg (nosplit))
    apply (rule runs_to_weaken, assumption)
    apply (clarsimp split: exception_or_result_splits)
    apply runs_to_vcg
    done
qed

text \<open>
  A right that the capability was not issued with is refused. The C code also refuses a word with a
  bit that stands for no right. @{const bits_to_rights} drops such a bit, so the model can accept
  the rights that are left. The second theorem therefore covers only words without such bits.
\<close>

theorem agentic_narrow'_bad_rights:
  assumes mv: "mon_valid s m" and bounds: "pd_cnt s m \<le> 16" "\<forall>q < pd_cnt s m. slots_C (get_c_pd s m q) \<le> 64"
    and slot: "pd < pd_cnt s m" "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)" "live_C (get_c_cap s m pd sl) \<noteq> 0"
    and bad: "rs AND NOT (issued_C (get_c_cap s m pd sl)) \<noteq> 0"
  shows "agentic_narrow' m pd sl rs \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> status_C r = AGENTIC_BAD_RIGHTS \<and> value_C r = 0 \<rbrace>"
proof -
  have "slots_C (get_c_pd s m pd) \<le> 64" using bounds(2) slot(1) by blast
  then have b: "pd < 16" "sl < 65" using bounds(1) slot(1,3) by (simp, unat_arith)
  have valid: "valid_slot' m pd sl \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> r \<noteq> 0 \<rbrace>"
    by (rule runs_to_weaken[OF valid_slot'_spec[OF mv bounds]])
      (use slot in \<open>auto split: exception_or_result_splits\<close>)
  show ?thesis
    unfolding agentic_narrow'_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF valid])
    apply (clarsimp split: exception_or_result_splits)
    supply reply'_spec[runs_to_vcg]
    apply (runs_to_vcg (nosplit))
    using b bad mon_validD(1)[OF mv] mon_validD(3)[OF mv b] by simp_all
qed

theorem narrow_bad_rights_refused:
  assumes ac: "m_caps st cid = Some ac" "cap_matches cfg st pd sl slotc ac"
    and bad: "rs AND NOT (issued_C slotc) \<noteq> 0" and valid: "valid_rights_word rs"
  shows "exec_action (OpNarrow monitor_pd cid (bits_to_rights rs)) st = None"
proof -
  have "\<not> bits_to_rights rs \<subseteq> c_issued ac"
    using bits_to_rights_subset_iff[OF valid] bad ac(2) unfolding cap_matches_def by simp
  then show ?thesis using ac(1) by (simp add: exec_action_def exec_raw_def)
qed

text \<open>The word 16 is an example of the difference. The model takes it as a narrow to no rights.\<close>

lemma narrow_stray_bit:
  assumes "m_caps st cid = Some ac" "c_holder ac \<noteq> monitor_pd"
  shows "\<not> valid_rights_word 16" and "exec_action (OpNarrow monitor_pd cid (bits_to_rights 16)) st \<noteq> None"
proof -
  have "bits_to_rights 16 = {}" by (simp add: bits_to_rights_def)
  then show "exec_action (OpNarrow monitor_pd cid (bits_to_rights 16)) st \<noteq> None"
    using assms by (simp add: exec_action_def exec_raw_def)
qed (simp add: valid_rights_word_def)

section \<open>The theorems apply to the witness\<close>

text \<open>
  The client of @{thm [source] state_rel_witness} loses its second buffer, by a revoke or by a
  narrow to no rights. Either one cuts it off from the tool, which the same server serves.
\<close>

lemma w_lose_out:
  assumes new: "new = None \<or> new = Some (wc3\<lparr>c_rights := {}, c_issued := {}\<rparr>)" and v: "names_eq wc3 v"
  defines "t \<equiv> cleanup_one v {Write} (w_state\<lparr>m_caps := (m_caps w_state)(6 := new)\<rparr>)"
  shows "m_caps (leave_servers w_state t) 4 = Some wc1"
    and "m_caps (leave_servers w_state t) 5 = Some (wc2\<lparr>c_rights := {}\<rparr>)"
    and "map_option c_rights (m_caps (leave_servers w_state t) 6) = map_option c_rights new"
proof -
  let ?st = "w_state\<lparr>m_caps := (m_caps w_state)(6 := new)\<rparr>"
  note op = base_state_rel_op[OF state_rel_base[OF w_state_rel]]
  have loss: "one_loss w_state ?st 6 wc3 {Write}"
    unfolding one_loss_def using new w_look(8) by (auto simp: w_cap_def monitor_pd_def names_eq_def)
  have bounded: "bounded ?st" by (rule caps_namedD(2)[OF one_loss_names(1)[OF loss op_state_relD(4)[OF op]]])
  have rw: "\<not> has_rw_cap ?st ''d'' ''o11''"
    unfolding has_rw_cap_iff[OF bounded] using new
    by (auto simp: w_look w_cap_def monitor_pd_def split: if_split_asm dest!: w_cap_cases)
  have caps: "m_caps t = (m_caps w_state)(6 := new)" by (simp add: t_def)
  have out: "m_objects ?st (c_obj wc3) = Some (w_buffer ''o11'' {''d'', ''d1''} ''b'')"
    using w_look by (simp add: w_cap_def)
  have "lost_buffer w_state ?st ''d'' ''d1''"
    unfolding one_loss_lost_buffer[OF loss op_state_relD(4)[OF op] out] using rw
    by (simp add: w_cap_def w_buffer_def w_object_def)
  moreover have "has_rw_cap t = has_rw_cap ?st" unfolding t_def by (rule has_rw_cong) simp_all
  ultimately have lost: "lost_buffer w_state t ''d'' ''d1''" unfolding lost_buffer_def by simp
  have obj: "m_objects t x = m_objects w_state x" if "x \<noteq> ''o11''" for x
    using that names_eqD[OF v] unfolding t_def cleanup_one_def Let_def by (auto simp: w_cap_def split: option.splits)
  show "m_caps (leave_servers w_state t) 4 = Some wc1"
    "m_caps (leave_servers w_state t) 5 = Some (wc2\<lparr>c_rights := {}\<rparr>)"
    "map_option c_rights (m_caps (leave_servers w_state t) 6) = map_option c_rights new"
    unfolding leave_caps caps using lost new
    by (auto simp: w_look cut_client_def cut_off_def obj w_cap_def w_tool_def w_buffer_def w_object_def split: option.splits)
qed

theorem agentic_revoke'_refines_witness:
  "\<exists>cfg m s st st'. reachable st \<and> state_rel cfg m s st \<and>
    (agentic_revoke' m 0 3 \<bullet> s \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and>
        state_rel cfg m s' st' \<rbrace>) \<and>
    map (\<lambda>cid. map_option c_rights (m_caps st cid)) [4, 5, 6] = [Some {Read, Write}, Some {Write, Call}, Some {Write}] \<and>
    map (\<lambda>cid. map_option c_rights (m_caps st' cid)) [4, 5, 6] = [Some {Read, Write}, Some {}, None]"
proof -
  let ?st' = "leave_servers w_state (cleanup_one wc3 {Write} (w_state\<lparr>m_caps := (m_caps w_state)(6 := None)\<rparr>))"
  have c: "m_caps w_state 6 = Some wc3" "c_holder wc3 \<noteq> monitor_pd" "c_rights wc3 = {Write}"
    using w_look(8) by (simp_all add: w_cap_def monitor_pd_def)
  have "agentic_revoke' w_mon 0 3 \<bullet> w_c_state
      \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and> state_rel w_cfg w_mon s' ?st' \<rbrace>"
  proof (rule runs_to_weaken[OF agentic_revoke'_refines[OF w_state_rel _ _ _ _ c(1)]])
    show "0 < pd_cnt w_c_state w_mon" unfolding w_counts by simp
    show "3 \<le> slots_C (get_c_pd w_c_state w_mon 0)" unfolding w_pd_fields by simp
    show "live_C (get_c_cap w_c_state w_mon 0 3) \<noteq> 0" using w_live by blast
    show "cap_matches w_cfg w_state 0 3 (get_c_cap w_c_state w_mon 0 3) wc3" unfolding w_caps by (rule w_cap_matches)
    show "plat_ok (phantom_machine_state_'' w_c_state)" unfolding w_plat_in by (simp add: w_plat_def)
  qed (auto simp: exec_revoke[OF base_state_rel_cut_inv[OF state_rel_base[OF w_state_rel]] c(1,2)] c(3)
    split: exception_or_result_splits)
  then show ?thesis
    using w_reachable w_state_rel w_look(6-8) w_lose_out[of None wc3]
    by (intro exI[of _ w_cfg] exI[of _ w_mon] exI[of _ w_c_state] exI[of _ w_state] exI[of _ ?st'])
      (simp add: w_cap_def names_eq_def)
qed

theorem agentic_narrow'_refines_witness:
  "\<exists>cfg m s st st'. reachable st \<and> state_rel cfg m s st \<and>
    (agentic_narrow' m 0 3 0 \<bullet> s \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and>
        state_rel cfg m s' st' \<rbrace>) \<and>
    map (\<lambda>cid. map_option c_rights (m_caps st cid)) [4, 5, 6] = [Some {Read, Write}, Some {Write, Call}, Some {Write}] \<and>
    map (\<lambda>cid. map_option c_rights (m_caps st' cid)) [4, 5, 6] = [Some {Read, Write}, Some {}, Some {}]"
proof -
  let ?c = "wc3\<lparr>c_rights := {}, c_issued := {}\<rparr>"
  let ?st' = "leave_servers w_state (cleanup_one ?c {Write} (w_state\<lparr>m_caps := (m_caps w_state)(6 \<mapsto> ?c)\<rparr>))"
  have c: "m_caps w_state 6 = Some wc3" "c_holder wc3 \<noteq> monitor_pd" "c_rights wc3 = {Write}"
    using w_look(8) by (simp_all add: w_cap_def monitor_pd_def)
  have "agentic_narrow' w_mon 0 3 0 \<bullet> w_c_state
      \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and> state_rel w_cfg w_mon s' ?st' \<rbrace>"
  proof (rule runs_to_weaken[OF agentic_narrow'_refines[OF w_state_rel _ _ _ _ c(1)]])
    show "0 < pd_cnt w_c_state w_mon" unfolding w_counts by simp
    show "3 \<le> slots_C (get_c_pd w_c_state w_mon 0)" unfolding w_pd_fields by simp
    show "live_C (get_c_cap w_c_state w_mon 0 3) \<noteq> 0" using w_live by blast
    show "cap_matches w_cfg w_state 0 3 (get_c_cap w_c_state w_mon 0 3) wc3" unfolding w_caps by (rule w_cap_matches)
    show "plat_ok (phantom_machine_state_'' w_c_state)" unfolding w_plat_in by (simp add: w_plat_def)
  qed (auto simp: exec_narrow[OF base_state_rel_cut_inv[OF state_rel_base[OF w_state_rel]] c(1,2), of "{}"] c(3)
    split: exception_or_result_splits)
  then show ?thesis
    using w_reachable w_state_rel w_look(6-8) w_lose_out[of "Some ?c" ?c]
    by (intro exI[of _ w_cfg] exI[of _ w_mon] exI[of _ w_c_state] exI[of _ w_state] exI[of _ ?st'])
      (simp add: w_cap_def names_eq_def)
qed

end
