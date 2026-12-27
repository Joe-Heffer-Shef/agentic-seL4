(*
 * What the monitor guarantees when platform calls fail: no domain that can run holds write or
 * call on an object that its taint rules out. grant, then any sequence of requests from start-up.
 *)

theory Agentic_C_Failure
  imports Agentic_C_Failure_Evict
begin

section \<open>Giving a buffer to another client\<close>

lemma change_client'_safe:
  assumes sf: "safe_inv stp m s" and ob: "ob < obj_cnt s m"
  shows "change_client' m ob holder \<bullet> s \<lbrace> \<lambda>Res r t. safe_inv stp m t \<and> same_setup (view m s) (view m t) \<rbrace>"
proof -
  note md = safe_inv_mid[OF sf]
  note mv = midD(1)[OF md] and o32 = midD(6)[OF md ob] and n16 = midD(3)[OF md]
  define J where "J = (\<lambda>(ok :: 8 word, pd :: 32 word) t. pd \<le> pd_cnt s m \<and> safe_inv stp m t \<and>
    same_setup (view m s) (view m t))"
  have cnt: "pd_cnt t m = pd_cnt s m" "obj_cnt t m = obj_cnt s m" if "same_setup (view m s) (view m t)" for t
    using that unfolding same_setup_def by simp_all
  have step: "do { evicted \<leftarrow> evict' m pd ob; end' m pd 0 evicted } \<bullet> t
      \<lbrace> \<lambda>Res r t'. safe_inv stp m t' \<and> same_setup (view m s) (view m t') \<rbrace>"
    if t: "safe_inv stp m t" "same_setup (view m s) (view m t)" "pd < pd_cnt s m" for pd t
  proof -
    note mt = safe_inv_mid[OF t(1)]
    have c: "pd < pd_cnt t m" "ob < obj_cnt t m" using t(3) ob cnt[OF t(2)] by simp_all
    have e: "end' m pd 0 r \<bullet> t1 \<lbrace> \<lambda>Res r t'. safe_inv stp m t' \<and> same_setup (view m s) (view m t') \<rbrace>"
      if t1: "mid m t1 \<and> loses pd 0 0 (view m t) (view m t1) \<and>
        (r \<noteq> 0 \<longrightarrow> (\<forall>x < obj_cnt t m. map_ok (view m t) pd x \<longrightarrow> map_ok (view m t1) pd x))" for r t1
    proof -
      have l: "loses pd 0 0 (view m t) (view m t1)" and m1: "mid m t1" using t1 by simp_all
      have "slots_ok (view m t1) pd \<and> maps_ok (view m t1) pd" if "r \<noteq> 0" "\<not> v_failed (view m t1) pd"
      proof -
        have "\<not> v_failed (view m t) pd" using that(2) losesD(14)[OF l] by blast
        note g = safe_invD(3,4)[OF t(1) c(1) this]
        show ?thesis using loses_slots_ok[OF l g(1)] g(2) t1 that(1) losesD(2)[OF l] unfolding maps_ok_def by simp
      qed
      from almost_loses[OF almost_start[OF t(1) c(1)] l m1, of "r \<noteq> 0", OF this]
      have al: "almost m pd t (if 0 = (0 :: 8 word) then 0 else 1) (r \<noteq> 0) t1" by simp
      note d = almost_cnt[OF al c(1)]
      have susp: "suspensions_C (get_c_pd t1 m pd) = (if 0 = (0 :: 8 word) then 0 else 1)" by (rule d(4))
      have set: "same_setup (view m s) (view m t1)"
        by (rule same_setup_trans[OF t(2)]) (use l in \<open>simp add: loses_def\<close>)
      have "end' m pd 0 r \<bullet> t1 \<lbrace> \<lambda>Res _ t'. same_setup (view m s) (view m t') \<rbrace>"
        apply (rule runs_to_weaken[OF end'_mid[OF m1 d(1) susp, of r]])
        apply (split exception_or_result_splits)
        apply (intro conjI allI impI)
         apply simp
        subgoal for r'
          by (clarsimp, rule same_setup_trans[OF set], drule only_stops_loses, simp add: loses_def)
        done
      from runs_to_conj[THEN iffD2, OF conjI[OF almost_end[OF t(1) c(1) al] this]] show ?thesis
        by (rule runs_to_weaken) (simp split: exception_or_result_splits)
    qed
    show ?thesis
      supply evict'_mid[OF mt c safe_invD(1)[OF t(1) c(1)], runs_to_vcg] e[runs_to_vcg]
      by runs_to_vcg blast
  qed
  show ?thesis
    unfolding change_client'_def
    apply runs_to_vcg
    subgoal by (rule o32)
    subgoal by (rule mon_validD(1)[OF mv])
    apply (rule runs_to_whileLoop_res[where
        R="measure (\<lambda>((_, pd), _). unat (pd_cnt s m) - unat pd)" and I=J])
    subgoal for a t
      apply (cases a)
      subgoal for ok pd
        apply clarsimp
        subgoal premises p
        proof -
          have J: "J (ok, pd) t" and lt: "pd < pd_cnt t m" using p by simp_all
          have t: "safe_inv stp m t" "same_setup (view m s) (view m t)" using J unfolding J_def by simp_all
          have lt': "pd < pd_cnt s m" using lt cnt(1)[OF t(2)] by simp
          note mt = safe_inv_mid[OF t(1)]
          note p16 = midD(5)[OF mt lt]
          note hh = holder_has'_spec[OF midD(1)[OF mt] p16 mid_slots(1)[OF mt lt]]
          have next_pd: "pd + 1 \<le> pd_cnt s m" "unat (pd_cnt s m) - unat (pd + 1) < unat (pd_cnt s m) - unat pd"
            using lt' by unat_arith+
          have ev: "evict' m pd ob \<bullet> t \<lbrace> \<lambda>Res r t1. end' m pd 0 r \<bullet> t1
              \<lbrace> \<lambda>Res r t'. safe_inv stp m t' \<and> same_setup (view m s) (view m t') \<rbrace> \<rbrace>"
            using step[OF t lt'] by (simp add: runs_to_bind_iff)
          show ?thesis
            supply hh[runs_to_vcg]
            supply ev[runs_to_vcg]
            apply runs_to_vcg
            using mon_validD(1)[OF midD(1)[OF mt]] mon_validD(4)[OF midD(1)[OF mt] o32] p16 next_pd t
            by (auto simp: J_def elim!: runs_to_weaken split: exception_or_result_splits)
        qed
        done
      done
    subgoal for a t
      apply (cases a)
      apply clarsimp
      supply agentic_plat_wipe'_view[where m = m, runs_to_vcg]
      apply runs_to_vcg
      by (auto simp: J_def safe_inv_def)
    subgoal by (rule wf_measure)
    subgoal unfolding J_def using sf by simp
    done
qed

section \<open>Mapping a grant\<close>

text \<open>A new capability, some loss of access, and the capability taken away again.\<close>

lemma undo_issue:
  assumes sf: "safe_inv stp m s" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and room: "v_slots (view m s) pd < 64" and mv: "mon_valid t m"
    and w1: "vstruct w1" "loses pd 0 0 (issued_view pd ob rs b (view m s)) w1"
      "w1 = (issued_view pd ob rs b (view m s))\<lparr>v_access := acc\<rparr>"
    and acc: "\<And>x. within (acc x pd) (v_access (view m s) x pd)"
    and vw: "view m t = w1\<lparr>v_caps := (v_caps w1)(pd := (v_caps w1 pd)(v_slots (view m s) pd + 1 := None)),
      v_live := (v_live w1)(pd := (v_live w1 pd)(v_slots (view m s) pd + 1 := False))\<rparr>"
  shows "almost m pd s 0 True t"
proof -
  let ?v = "view m s" and ?i = "issued_view pd ob rs b (view m s)" and ?sl = "v_slots (view m s) pd + 1"
  note md = safe_inv_mid[OF sf]
  have pd': "pd < v_pds ?v" and ob': "ob < v_obs ?v" using pd ob by simp_all
  note step = issue_step[OF midD(2)[OF md] pd' ob' room refl issued_view_def[of pd ob rs b ?v, unfolded Let_def]]
  have pi: "pd < v_pds ?i" using step(2) pd' unfolding same_setup_def by simp
  have pw: "pd < v_pds w1" using losesD(1)[OF w1(2)] pi by simp
  note drop = drop_slot_step[OF w1(1) pw vw]
  have set: "same_setup ?v (view m t)" unfolding vw w1(3) by (simp add: same_setup_def issued_view_def Let_def)
  have oth: "same_pd q ?v (view m t)" if "q \<noteq> pd" for q
  proof -
    have "same_pd q w1 (view m t)" using that by (simp add: vw same_pd_def)
    then show ?thesis
      using same_pd_trans[OF step(3)[OF that] same_pd_trans[OF loses_other[OF w1(2) that]]] by blast
  qed
  have new: "slot_in (view m t) pd k \<longleftrightarrow> slot_in ?v pd k \<or> k = ?sl" for k
    using step(4)[of k] unfolding vw w1(3) slot_in_def by simp
  have old: "v_live (view m t) pd k = v_live ?v pd k \<and> v_obj (view m t) pd k = v_obj ?v pd k \<and>
      v_rights (view m t) pd k = v_rights ?v pd k" if "slot_in ?v pd k" for k
    using step(5)[OF that] unfolding vw w1(3) by (simp add: issued_view_def Let_def)
  have gone: "\<not> v_live (view m t) pd ?sl" by (simp add: vw)
  have same: "v_taint (view m t) = v_taint ?v" "vadm (view m t) = vadm ?v" "v_failed (view m t) = v_failed ?v"
    "v_susp (view m t) = v_susp ?v" "v_buf (view m t) = v_buf ?v" "v_server (view m t) = v_server ?v"
    "v_obs (view m t) = v_obs ?v" "v_access (view m t) = acc"
    unfolding vw w1(3) by (simp_all add: issued_view_def Let_def vadm_def fun_eq_iff)
  have so: "slots_ok (view m t) pd" if "slots_ok ?v pd"
    using that old gone new unfolding slots_ok_def slot_ok_def same by metis
  have wr: "writes (view m t) pd x" if "writes ?v pd x" for x
    using that old new unfolding writes_def by metis
  have mo: "maps_ok (view m t) pd" if "maps_ok ?v pd"
    using that wr within_meets[OF acc] unfolding maps_ok_def map_ok_def same by blast
  show ?thesis
    using set oth so mo drop(1) mv safe_invD[OF sf pd] same(3,4) unfolding almost_def mid_def by simp
qed

lemma map_grant'_near:
  assumes sf: "safe_inv stp m s" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and room: "v_slots (view m s) pd < 64" and mv: "mon_valid t m"
    and vw: "view m t = issued_view pd ob rs b (view m s)"
    and adm: "rs AND 6 \<noteq> 0 \<longrightarrow> vadm (view m s) ob (v_taint (view m s) pd)"
    and sl: "sl = v_slots (view m s) pd + 1"
  shows "map_grant' m pd ob sl \<bullet> t \<lbrace> \<lambda>Res r t'. near stp m pd True t' \<rbrace>"
proof -
  have al: "almost m pd s 0 True t" by (rule issued_almost[OF sf pd ob room mv vw adm])
  note mt = almost_mid[OF al] and c = almost_cnt[OF al pd]
  note p16 = c(3) and st = midD(2)[OF mt]
  have obt: "ob < obj_cnt t m" using c(2) ob by simp
  note o32 = midD(6)[OF mt obt] and n64 = mid_slots(1)[OF mt c(1)]
  have sl65: "sl < 65" using room unfolding sl by unat_arith
  let ?a = "c_memory_rights t m pd ob"
  have tr_near: "near stp m pd True t'" if tr: "trims m pd t t'" for t'
  proof -
    note l = trims_loses[OF tr]
    have "slots_ok (view m t') pd \<and> maps_ok (view m t') pd" if up: "\<not> v_failed (view m t') pd"
    proof -
      have "\<not> v_failed (view m t) pd" using up losesD(14)[OF l] by blast
      then have g: "slots_ok (view m t) pd" "maps_ok (view m t) pd" using al unfolding almost_def by blast+
      show ?thesis
        using loses_slots_ok[OF l g(1)] keeps_maps_map_ok[OF l trims_keeps[OF tr] st] g(2) losesD(2)[OF l]
        unfolding maps_ok_def by simp
    qed
    from almost_loses[OF al l trims_mid[OF tr], of True, OF this] have "almost m pd s 0 True t'" by simp
    then show ?thesis using sf pd unfolding near_def by blast
  qed
  have done_map: "near stp m pd True (heap_agentic_monitor_C_map m
      (\<lambda>_. objects_C_update (fupdate (unat ob) (mapped_C_update (\<lambda>a. Arrays.update a (unat pd) 1)))
        (heap_agentic_monitor_C t' m)) t')"
    if t': "t' = t\<lparr>phantom_machine_state_'' := plat_do_map pd ob ?a (phantom_machine_state_'' t)\<rparr>" for t'
  proof (rule tr_near)
    let ?u = "heap_agentic_object_C_update (\<lambda>h. h(obj_ptr m ob :=
        mapped_C_update (\<lambda>a. Arrays.update a (unat pd) 1) (h (obj_ptr m ob)))) t'"
    have "view m ?u = (view m t)\<lparr>v_access := (v_access (view m t))(ob := (v_access (view m t) ob)(pd := ?a)),
        v_mapped := (v_mapped (view m t))(ob := (v_mapped (view m t) ob)(pd := True))\<rparr>"
      unfolding view_mapped_upd[OF p16 o32] t' by (simp add: view_phantom plat_do_map_def)
    from access_step[OF st _ _ _ this] have "trims m pd t ?u"
      using c(1) mv mem_rights_writes[OF p16 n64, of ob] unfolding trims_def mid_def by (simp add: t')
    then show "trims m pd t (heap_agentic_monitor_C_map m
        (\<lambda>_. objects_C_update (fupdate (unat ob) (mapped_C_update (\<lambda>a. Arrays.update a (unat pd) 1)))
          (heap_agentic_monitor_C t' m)) t')" by (simp only: monitor_map_one_object[OF o32])
  qed
  have undone: "near stp m pd True (heap_agentic_monitor_C_map m
      (\<lambda>_. pds_C_update (fupdate (unat pd) (caps_C_update (fupdate (unat sl) (live_C_update (\<lambda>a. 0)))))
        (heap_agentic_monitor_C t2 m)) t2)"
    if ps: "ps' \<in> plat_less_access pd ob (phantom_machine_state_'' t)"
      and t2: "t2 = t\<lparr>phantom_machine_state_'' := plat_do_revoke pd sl ps'\<rparr>" for ps' t2
  proof -
    let ?t1 = "t\<lparr>phantom_machine_state_'' := ps'\<rparr>"
    let ?u = "heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := live_C_update (\<lambda>_. 0) (h (cap_ptr m pd sl)))) t2"
    obtain a where a: "within a (plat_access (phantom_machine_state_'' t) ob pd)"
      "ps' = (phantom_machine_state_'' t)\<lparr>plat_access := (plat_access (phantom_machine_state_'' t))
        (ob := (plat_access (phantom_machine_state_'' t) ob)(pd := a))\<rparr>"
      by (rule plat_less_access_view[OF ps])
    let ?acc = "(v_access (view m t))(ob := (v_access (view m t) ob)(pd := a))"
    note tr = less_access_trims[OF mt c(1) o32 ps]
    have w1: "view m ?t1 = (issued_view pd ob rs b (view m s))\<lparr>v_access := ?acc\<rparr>"
      unfolding vw[symmetric] by (simp add: view_phantom a(2))
    have acc: "within (?acc x pd) (v_access (view m s) x pd)" for x
    proof -
      have "within a (v_access (view m t) ob pd)" using a(1) by (simp add: view_def Let_def)
      then show ?thesis by (simp add: vw issued_view_def Let_def)
    qed
    have v2: "view m ?u = (view m ?t1)\<lparr>v_caps := (v_caps (view m ?t1))(pd := (v_caps (view m ?t1) pd)(sl := None)),
        v_live := (v_live (view m ?t1))(pd := (v_live (view m ?t1) pd)(sl := False))\<rparr>"
      unfolding view_cap_upd[OF p16 sl65, where g = "live_C_update (\<lambda>_. 0)"] t2
      by (simp add: Let_def view_phantom plat_do_revoke_def plat_set_cap_def fun_upd_idem flip: view_cap[OF p16 sl65])
    have "mon_valid ?u m" using mv by (simp add: t2)
    from undo_issue[OF sf pd ob room this[unfolded sl] midD(2)[OF trims_mid[OF tr]] trims_loses[OF tr, unfolded vw] w1 acc v2[unfolded sl]]
    have "almost m pd s 0 True ?u" unfolding sl .
    then have "near stp m pd True ?u" using sf pd unfolding near_def by blast
    then show ?thesis by (simp only: monitor_map_one_cap[OF p16 sl65])
  qed
  have kept: "near stp m pd True (t\<lparr>phantom_machine_state_'' := ps2\<rparr>)"
    if ps: "ps' \<in> plat_less_access pd ob (phantom_machine_state_'' t)" and ps2: "ps2 \<in> plat_less_cap pd sl ps'" for ps' ps2
  proof (rule tr_near)
    note tr = less_access_trims[OF mt c(1) o32 ps]
    have "pd < pd_cnt (t\<lparr>phantom_machine_state_'' := ps'\<rparr>) m" using c(1) by simp
    from less_cap_trims[OF trims_mid[OF tr] this, of ps2 sl] ps2
    have "trims m pd (t\<lparr>phantom_machine_state_'' := ps'\<rparr>) (t\<lparr>phantom_machine_state_'' := ps2\<rparr>)" by simp
    then show "trims m pd t (t\<lparr>phantom_machine_state_'' := ps2\<rparr>)" by (rule trims_trans[OF mt tr])
  qed
  define cut where "cut = (\<lambda>t'. \<exists>ps' \<in> plat_less_access pd ob (phantom_machine_state_'' t). t' = t\<lparr>phantom_machine_state_'' := ps'\<rparr>)"
  have cut: "mon_valid t' m" if "cut t'" for t' using that mv unfolding cut_def by auto
  define mapped where "mapped = (\<lambda>t'. mon_valid t' m \<and> near stp m pd True (heap_agentic_monitor_C_map m
        (\<lambda>_. objects_C_update (fupdate (unat ob) (mapped_C_update (\<lambda>a. Arrays.update a (unat pd) 1)))
          (heap_agentic_monitor_C t' m)) t'))"
  define taken where "taken = (\<lambda>t'. mon_valid t' m \<and> near stp m pd True (heap_agentic_monitor_C_map m
        (\<lambda>_. pds_C_update (fupdate (unat pd) (caps_C_update (fupdate (unat sl) (live_C_update (\<lambda>a. 0)))))
          (heap_agentic_monitor_C t' m)) t'))"
  have map: "agentic_plat_map' pd ob ?a \<bullet> t \<lbrace> \<lambda>Res r t'. (r = 1 \<and> mapped t') \<or> (r = 0 \<and> cut t') \<rbrace>"
  proof -
    have 1: "mapped (t\<lparr>phantom_machine_state_'' := plat_do_map pd ob ?a (phantom_machine_state_'' t)\<rparr>)"
      unfolding mapped_def using done_map[OF refl] mv by (intro conjI) (simp, assumption)
    have 2: "cut (t\<lparr>phantom_machine_state_'' := ps'\<rparr>)"
      if "ps' \<in> plat_less_access pd ob (phantom_machine_state_'' t)" for ps'
      unfolding cut_def using that by auto
    show ?thesis
      by (rule runs_to_weaken[OF agentic_plat_map'_gen]) (use 1 2 in \<open>auto split: exception_or_result_splits\<close>)
  qed
  have revoke: "agentic_plat_revoke' pd sl \<bullet> t' \<lbrace> \<lambda>Res r t2. (r = 1 \<and> taken t2) \<or> (r = 0 \<and> near stp m pd True t2) \<rbrace>"
    if t': "cut t'" for t'
  proof -
    obtain ps' where ps: "ps' \<in> plat_less_access pd ob (phantom_machine_state_'' t)" "t' = t\<lparr>phantom_machine_state_'' := ps'\<rparr>"
      using t' unfolding cut_def by blast
    have 1: "taken (t\<lparr>phantom_machine_state_'' := plat_do_revoke pd sl ps'\<rparr>)"
      unfolding taken_def using undone[OF ps(1) refl] mv by (intro conjI) (simp, assumption)
    have 2: "near stp m pd True (t\<lparr>phantom_machine_state_'' := ps2\<rparr>)" if "ps2 \<in> plat_less_cap pd sl ps'" for ps2
      by (rule kept[OF ps(1) that])
    show ?thesis
      by (rule runs_to_weaken[OF agentic_plat_revoke'_gen]) (use 1 2 in \<open>auto simp: ps(2) split: exception_or_result_splits\<close>)
  qed
  have m1: "IS_VALID(agentic_monitor_C) t' m \<and> near stp m pd True (heap_agentic_monitor_C_map m
        (\<lambda>_. objects_C_update (fupdate (unat ob) (mapped_C_update (\<lambda>a. Arrays.update a (unat pd) 1)))
          (heap_agentic_monitor_C t' m)) t')" if "mapped t'" for t'
    using that mon_validD(1) unfolding mapped_def by blast
  have k1: "IS_VALID(agentic_monitor_C) t' m \<and> near stp m pd True (heap_agentic_monitor_C_map m
        (\<lambda>_. pds_C_update (fupdate (unat pd) (caps_C_update (fupdate (unat sl) (live_C_update (\<lambda>a. 0)))))
          (heap_agentic_monitor_C t' m)) t')" if "taken t'" for t'
    using that mon_validD(1) unfolding taken_def by blast
  show ?thesis
    unfolding map_grant'_def
    supply memory_rights'_spec[OF mv p16 n64, runs_to_vcg] map[runs_to_vcg] revoke[runs_to_vcg]
    apply runs_to_vcg
    using p16 o32 sl65 m1 k1 by blast+
qed

lemma near_end:
  assumes "near stp m pd True t"
  shows "end' m pd 0 ok \<bullet> t \<lbrace> \<lambda>Res r t'. safe_inv stp m t' \<rbrace>"
proof -
  obtain s where s: "safe_inv stp m s" "pd < pd_cnt s m" "almost m pd s 0 True t" using assms unfolding near_def by blast
  show ?thesis by (rule almost_end[OF s(1,2)]) (use almost_less[OF s(3)] in simp)
qed

lemma give_memory'_safe:
  assumes sf: "safe_inv stp m s" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and adm: "rs AND 6 \<noteq> 0 \<longrightarrow> vadm (view m s) ob (v_taint (view m s) pd)"
  shows "give_memory' m pd ob rs maps \<bullet> s \<lbrace> \<lambda>Res r t. safe_inv stp m t \<rbrace>"
proof -
  note md = safe_inv_mid[OF sf]
  note o32 = midD(6)[OF md ob]
  have n0: "near stp m pd True s" using almost_start[OF sf pd] sf pd unfolding near_def by blast
  have issued: "near stp m pd True t"
    if "v_slots (view m s) pd < 64" "mon_valid t m" "view m t = issued_view pd ob rs 0 (view m s)" for t
    using issued_almost[OF sf pd ob that adm] sf pd unfolding near_def by blast
  have map: "map_grant' m pd ob (UCAST(64 \<rightarrow> 32) val) \<bullet> t \<lbrace> \<lambda>Res r t'. near stp m pd True t' \<rbrace>"
    if "v_slots (view m s) pd < 64 \<and> mon_valid t m \<and> view m t = issued_view pd ob rs 0 (view m s) \<and>
      val = UCAST(32 \<rightarrow> 64) (v_slots (view m s) pd + 1)" for t val
    using that by (intro map_grant'_near[OF sf pd ob _ _ _ adm]) (auto simp: ucast_ucast_id)
  have valid: "IS_VALID(agentic_monitor_C) t m" if "near stp m pd True t" for t
    using mon_validD(1)[OF midD(1)[OF near_mid[OF that]]] .
  have issue: "issue' m pd ob rs 0 \<bullet> s \<lbrace> \<lambda>Res r t. near stp m pd True t \<and> (status_C r = AGENTIC_OK \<longrightarrow>
      v_slots (view m s) pd < 64 \<and> mon_valid t m \<and> view m t = issued_view pd ob rs 0 (view m s) \<and>
      value_C r = UCAST(32 \<rightarrow> 64) (v_slots (view m s) pd + 1)) \<rbrace>"
    apply (rule runs_to_weaken[OF issue'_view[OF md pd]])
    using n0 issued
    by (auto simp: AGENTIC_OK_def AGENTIC_NO_SPACE_def AGENTIC_KERNEL_ERROR_def split: exception_or_result_splits)
  show ?thesis
    unfolding give_memory'_def
    supply issue[runs_to_vcg] map[runs_to_vcg] reply'_spec[runs_to_vcg] raise_taint'_near[runs_to_vcg] near_end[runs_to_vcg]
    apply runs_to_vcg
    using o32 valid by auto
qed

section \<open>Grant\<close>

theorem agentic_grant'_safe:
  assumes sf: "safe_inv stp m s"
  shows "agentic_grant' m holder ob rs \<bullet> s \<lbrace> \<lambda>Res r t. safe_inv stp m t \<rbrace>"
proof (cases "holder < pd_cnt s m \<and> ob < obj_cnt s m")
  case False
  then show ?thesis
    unfolding agentic_grant'_def
    supply reply'_spec[runs_to_vcg]
    apply runs_to_vcg
    using sf mon_validD(1)[OF midD(1)[OF safe_inv_mid[OF sf]]] by auto
next
  case True
  note md = safe_inv_mid[OF sf]
  have pd: "holder < pd_cnt s m" and ob: "ob < obj_cnt s m" using True by simp_all
  note p16 = midD(5)[OF md pd] and o32 = midD(6)[OF md ob] and mv = midD(1)[OF md]
  have valid: "IS_VALID(agentic_monitor_C) t m" "IS_VALID(agentic_object_C) t (obj_ptr m ob)" if "safe_inv stp m t" for t
    using mon_validD(1)[OF midD(1)[OF safe_inv_mid[OF that]]] mon_validD(4)[OF midD(1)[OF safe_inv_mid[OF that]] o32] by simp_all
  have six: "rs AND 2 \<noteq> 0" if "rs AND 6 \<noteq> 0" "rs AND 4 = 0"
  proof -
    have "rs AND 6 = (rs AND 2) OR (rs AND 4)" using bit.conj_disj_distrib[of rs 2 4] by simp
    then show ?thesis using that by auto
  qed
  have give: "give_memory' m holder ob rs maps \<bullet> t \<lbrace> \<lambda>Res r t'. safe_inv stp m t' \<rbrace>"
    if "safe_inv stp m t" "same_setup (view m s) (view m t)" "rs AND 4 = 0"
      "rs AND 2 \<noteq> 0 \<longrightarrow> vadm (view m t) ob (taint_C (get_c_pd t m holder))" for t maps
    by (rule give_memory'_safe)
      (use that six pd ob in \<open>auto simp: same_setup_def view_pd[OF p16]\<close>)
  have adm: "admits' (obj_ptr m ob) l \<bullet> t \<lbrace> \<lambda>Res r t'. t' = t \<and> (r \<noteq> 0 \<longleftrightarrow> vadm (view m t) ob l) \<rbrace>"
    if "safe_inv stp m t" for t l
    using admits'_view[OF midD(1)[OF safe_inv_mid[OF that]] o32, of l] .
  show ?thesis
    unfolding agentic_grant'_def
    supply reply'_spec[runs_to_vcg] valid_rights'_spec[runs_to_vcg] is_memory'_spec[OF mv o32, runs_to_vcg]
    supply adm[runs_to_vcg] give[runs_to_vcg] change_client'_safe[OF sf ob, runs_to_vcg]
    apply runs_to_vcg
    using sf valid[OF sf] o32 p16 True valid by (auto simp: mask_consts_eq split: if_splits)
qed

section \<open>From start-up on\<close>

text \<open>Every state that matches the model satisfies the invariant.\<close>

lemma state_rel_safe_inv:
  assumes rel: "state_rel cfg m s st"
  shows "safe_inv (plat_can_stop (phantom_machine_state_'' s)) m s"
proof -
  note b = state_rel_base[OF rel]
  note o = base_state_rel_op[OF b]
  note mv = op_state_relD(1)[OF o] and k = op_state_relD(2)[OF o] and n = op_state_relD(7,8)[OF o]
  have p16: "pd < 16" if "pd < pd_cnt s m" for pd using that n(1) by (rule order.strict_trans2)
  have o32: "ob < 32" if "ob < obj_cnt s m" for ob using that n(2) by (rule order.strict_trans2)
  have inj: "inj_on (c_lbl_name cfg) {..<64}" using op_state_relD(3)[OF o] unfolding c_cfg_ok_def by simp
  have sl65: "sl < 65" if "pd < pd_cnt s m" "sl \<le> slots_C (get_c_pd s m pd)" for pd sl
    using loop_step(1)[OF that(2) base_state_rel_pdD(1)[OF b that(1)]] by simp
  have sanitiser: "clearance_C (get_c_obj s m ob) = - 1"
    if "ob < obj_cnt s m" "to_kind (kind_C (get_c_obj s m ob)) = Sanitiser" for ob
    using op_state_rel_obj[OF o that(1)] that(2) unfolding obj_rel_def by metis
  have cap: "plat_caps (phantom_machine_state_'' s) pd sl = (if live_C (get_c_cap s m pd sl) \<noteq> 0
      then Some (object_C (get_c_cap s m pd sl), rights_C (get_c_cap s m pd sl), badge_C (get_c_cap s m pd sl)) else None)"
    if "pd < pd_cnt s m" "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)" for pd sl
    using k that unfolding kernel_rel_def Let_def by blast
  have acc: "(mapped_C (get_c_obj s m ob).[unat pd] = 0 \<longrightarrow> plat_access (phantom_machine_state_'' s) ob pd = 0) \<and>
      plat_access (phantom_machine_state_'' s) ob pd = c_memory_rights s m pd ob"
    if "pd < pd_cnt s m" "ob < obj_cnt s m" "to_kind (kind_C (get_c_obj s m ob)) = Buffer"
      "pd \<noteq> server_C (get_c_obj s m ob)" for pd ob
    using k that unfolding kernel_rel_def Let_def by blast
  have struct: "v_slots (view m s) q \<le> 64 \<and> \<not> v_failed (view m s) q \<and> v_susp (view m s) q = 0 \<and>
      (\<forall>sl. slot_in (view m s) q sl \<longrightarrow> v_obj (view m s) q sl < obj_cnt s m \<and>
        (\<forall>ob r b. v_caps (view m s) q sl = Some (ob, r, b) \<longrightarrow>
          v_live (view m s) q sl \<and> ob = v_obj (view m s) q sl \<and> within r (v_rights (view m s) q sl))) \<and>
      (\<forall>ob < obj_cnt s m. v_buf (view m s) ob \<and> q \<noteq> v_server (view m s) ob \<and> \<not> v_mapped (view m s) ob q \<longrightarrow>
        v_access (view m s) ob q = 0)" if q: "q < pd_cnt s m" for q
  proof (intro conjI allI impI)
    note p = p16[OF q] and d = base_state_rel_pdD[OF b q]
    show "v_slots (view m s) q \<le> 64" "\<not> v_failed (view m s) q" "v_susp (view m s) q = 0"
      using d(1-3) by (simp_all add: view_pd[OF p])
    fix sl assume "slot_in (view m s) q sl"
    then have sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m q)" unfolding slot_in_def view_pd[OF p] by simp_all
    note c = view_cap[OF p sl65[OF q sl(2)]]
    show "v_obj (view m s) q sl < obj_cnt s m" unfolding c by (rule base_state_rel_capD(1)[OF b q sl])
    fix ob r ba assume "v_caps (view m s) q sl = Some (ob, r, ba)"
    then have "plat_caps (phantom_machine_state_'' s) q sl = Some (ob, r, ba)" by (simp add: view_def Let_def)
    then show "v_live (view m s) q sl" "ob = v_obj (view m s) q sl" "within r (v_rights (view m s) q sl)"
      unfolding cap[OF q sl] c by (simp_all split: if_splits)
  next
    fix ob assume ob: "ob < obj_cnt s m"
      and h: "v_buf (view m s) ob \<and> q \<noteq> v_server (view m s) ob \<and> \<not> v_mapped (view m s) ob q"
    have "plat_access (phantom_machine_state_'' s) ob q = 0"
      using acc[OF q ob] h unfolding view_obj[OF o32[OF ob]] view_obj(7)[OF o32[OF ob] p16[OF q]] by blast
    then show "v_access (view m s) ob q = 0" by (simp add: view_def Let_def)
  qed
  have sanit: "\<not> v_mem (view m s) ob \<and> v_clear (view m s) ob = - 1" if "ob < obj_cnt s m" "v_open (view m s) ob" for ob
    using sanitiser[OF that(1)] that(2) unfolding view_obj[OF o32[OF that(1)]] by simp
  have buf: "v_mem (view m s) ob" if "v_buf (view m s) ob" for ob using that by (simp add: view_def Let_def)
  have st: "vstruct (view m s)"
    unfolding vstruct_def using n struct sanit buf by simp
  have "vgood (view m s) q" if q: "q < pd_cnt s m" for q
  proof -
    note p = p16[OF q]
    obtain ap where ap: "m_pds st (c_pd_name cfg q) = Some ap"
      "p_taint ap = bits_to_label (c_lbl_name cfg) (taint_C (get_c_pd s m q))" using base_state_rel_pdD(5)[OF b q] by blast
    have "slot_ok (view m s) q sl" if "slot_in (view m s) q sl" for sl
      unfolding slot_ok_def
    proof (intro impI, elim conjE)
      have sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m q)" using that unfolding slot_in_def view_pd[OF p] by simp_all
      note c = view_cap[OF p sl65[OF q sl(2)]]
      let ?cc = "get_c_cap s m q sl"
      assume "v_live (view m s) q sl" "v_rights (view m s) q sl AND 6 \<noteq> 0"
      then have lv: "live_C ?cc \<noteq> 0" and r: "rights_C ?cc AND 6 \<noteq> 0" unfolding c by simp_all
      note ob = base_state_rel_capD(1)[OF b q sl]
      note o32' = o32[OF ob]
      obtain cid ac where ac: "m_caps st cid = Some ac" "cap_matches cfg st q sl ?cc ac"
        using base_state_rel_capD(5)[OF b q sl] lv by blast
      obtain ao where ao: "m_objects st (c_obj_name cfg (object_C ?cc)) = Some ao"
        "obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) (object_C ?cc) (get_c_obj s m (object_C ?cc)) ao"
        using op_state_rel_obj[OF o ob] .
      have "rights_C ?cc AND 6 = (rights_C ?cc AND 2) OR (rights_C ?cc AND 4)"
        using bit.conj_disj_distrib[of "rights_C ?cc" 2 4] by simp
      then have wc: "Write \<in> c_rights ac \<or> Call \<in> c_rights ac" using r ac(2) unfolding cap_matches_def by auto
      have "c_pd_name cfg q \<noteq> monitor_pd" using op_state_relD(3)[OF o] p unfolding c_cfg_ok_def by blast
      then have "admits ao (p_taint ap)"
        using state_rel_flow[OF rel] ac ao(1) ap(1) wc unfolding inv_flow_admissible_def cap_matches_def by metis
      then show "vadm (view m s) (v_obj (view m s) q sl) (v_taint (view m s) q)"
        using ao(2) unfolding c view_pd[OF p] vadm_def view_obj[OF o32'] obj_rel_def ap(2)
        by (auto simp: admits_def eff_clearance_def to_clearance_def bits_to_label_subset_iff[OF inj] split: if_splits)
    qed
    moreover have "map_ok (view m s) q ob" if ob: "ob < obj_cnt s m" for ob
      unfolding map_ok_def
    proof (intro impI, elim conjE)
      assume h: "v_buf (view m s) ob" "q \<noteq> v_server (view m s) ob" "v_access (view m s) ob q AND 2 \<noteq> 0"
      have "plat_access (phantom_machine_state_'' s) ob q AND 2 \<noteq> 0" using h(3) by (simp add: view_def Let_def)
      then have "c_memory_rights s m q ob AND 2 \<noteq> 0"
        using acc[OF q ob] h(1,2) unfolding view_obj[OF o32[OF ob]] by simp
      then show "writes (view m s) q ob" by (rule mem_rights_writes[OF p base_state_rel_pdD(1)[OF b q]])
    qed
    ultimately show ?thesis
      using struct[OF q] unfolding vgood_def slots_ok_def maps_ok_def by simp
  qed
  then show ?thesis unfolding safe_inv_def vinv_def using mv st by (simp add: view_def Let_def)
qed

text \<open>The six requests of \<open>core.c\<close>, with any arguments.\<close>

datatype (plugins only: code) request =
    Grant_Req "32 word" "32 word" "32 word"
  | Mint_Req "32 word" "32 word" "32 word" "64 word"
  | Narrow_Req "32 word" "32 word" "32 word"
  | Revoke_Req "32 word" "32 word"
  | Taint_Req "32 word" "64 word"
  | Declassify_Req "32 word" "32 word" "64 word"

primrec request_call :: "agentic_monitor_C ptr \<Rightarrow> request \<Rightarrow> (unit, agentic_reply_C, lifted_globals) spec_monad" where
  "request_call m (Grant_Req pd ob rs) = agentic_grant' m pd ob rs"
| "request_call m (Mint_Req pd ob rs b) = agentic_mint' m pd ob rs b"
| "request_call m (Narrow_Req pd sl rs) = agentic_narrow' m pd sl rs"
| "request_call m (Revoke_Req pd sl) = agentic_revoke' m pd sl"
| "request_call m (Taint_Req pd l) = agentic_taint' m pd l"
| "request_call m (Declassify_Req pd ob b) = agentic_declassify' m pd ob b"

lemma request_safe: "safe_inv stp m s \<Longrightarrow> request_call m r \<bullet> s \<lbrace> \<lambda>Res _ t. safe_inv stp m t \<rbrace>"
  by (cases r) (simp_all add: agentic_grant'_safe agentic_mint'_safe agentic_narrow'_safe agentic_revoke'_safe
      agentic_taint'_safe agentic_declassify'_safe)

primrec request_calls :: "agentic_monitor_C ptr \<Rightarrow> request list \<Rightarrow> (unit, unit, lifted_globals) spec_monad" where
  "request_calls m [] = return ()"
| "request_calls m (r # rs) = do { _ \<leftarrow> request_call m r; request_calls m rs }"

lemma requests_safe: "safe_inv stp m s \<Longrightarrow> request_calls m rs \<bullet> s \<lbrace> \<lambda>Res _ t. safe_inv stp m t \<rbrace>"
proof (induction rs arbitrary: s)
  case Nil
  then show ?case unfolding request_calls.simps by runs_to_vcg
next
  case (Cons r rs)
  show ?case
    unfolding request_calls.simps
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF request_safe[OF Cons.prems]])
    apply (auto split: exception_or_result_splits intro!: runs_to_weaken[OF Cons.IH])
    done
qed

section \<open>What this means for the kernel and the page tables\<close>

text \<open>May a domain with the taint \<open>l\<close> hold \<open>write\<close> or \<open>call\<close> on the object?\<close>

definition c_admits :: "agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> 32 word \<Rightarrow> 64 word \<Rightarrow> bool" where
  "c_admits m s ob l \<longleftrightarrow>
    (to_kind (kind_C (get_c_obj s m ob)) \<in> {Buffer, Store} \<longrightarrow> l AND NOT (label_C (get_c_obj s m ob)) = 0) \<and>
    l AND NOT (clearance_C (get_c_obj s m ob)) = 0"

text \<open>
  Neither a capability in one of the domain's slots nor a buffer mapped for it gives it \<open>write\<close> or
  \<open>call\<close> on an object that its taint rules out. This is about what the platform has really given,
  and not about what the monitor has recorded. A buffer's own server is left out, because its access
  is set up at boot.
\<close>

definition within_taint :: "agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> 32 word \<Rightarrow> bool" where
  "within_taint m s pd \<longleftrightarrow> (let ps = phantom_machine_state_'' s; l = taint_C (get_c_pd s m pd) in
    (\<forall>sl ob r b. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<and> plat_caps ps pd sl = Some (ob, r, b) \<and>
      r AND SCAST(32 signed \<rightarrow> 32) (AGENTIC_RIGHT_WRITE OR AGENTIC_RIGHT_CALL) \<noteq> 0 \<longrightarrow> ob < obj_cnt s m \<and> c_admits m s ob l) \<and>
    (\<forall>ob < obj_cnt s m. to_kind (kind_C (get_c_obj s m ob)) = Buffer \<and> pd \<noteq> server_C (get_c_obj s m ob) \<and>
      plat_access ps ob pd AND SCAST(32 signed \<rightarrow> 32) AGENTIC_RIGHT_WRITE \<noteq> 0 \<longrightarrow> c_admits m s ob l))"

lemma kernel_safe_within_taint:
  assumes md: "mid m s" and pd: "pd < pd_cnt s m" and safe: "kernel_safe (view m s) pd"
  shows "within_taint m s pd"
proof -
  note p16 = midD(5)[OF md pd] and st = midD(2)[OF md]
  have raw: "v_caps (view m s) = plat_caps (phantom_machine_state_'' s)" "v_access (view m s) = plat_access (phantom_machine_state_'' s)"
    by (simp_all add: view_def Let_def)
  have adm: "c_admits m s ob l" if "vadm (view m s) ob l" "ob < obj_cnt s m" for ob l
    using that(1) unfolding vadm_def c_admits_def view_obj[OF midD(6)[OF md that(2)]] by simp
  have caps: "ob < obj_cnt s m \<and> c_admits m s ob (taint_C (get_c_pd s m pd))"
    if sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)" and c: "plat_caps (phantom_machine_state_'' s) pd sl = Some (ob, r, b)"
      and r: "r AND 6 \<noteq> 0" for sl ob r b
  proof -
    have i: "slot_in (view m s) pd sl" using sl unfolding slot_in_def view_pd[OF p16] by simp
    have "ob < obj_cnt s m" using vstruct_slot[OF st _ i] c pd unfolding raw by simp
    moreover have "vadm (view m s) ob (v_taint (view m s) pd)"
      using safe i c r unfolding kernel_safe_def raw by blast
    ultimately show ?thesis using adm unfolding view_pd[OF p16] by blast
  qed
  have maps: "c_admits m s ob (taint_C (get_c_pd s m pd))"
    if ob: "ob < obj_cnt s m" and b: "to_kind (kind_C (get_c_obj s m ob)) = Buffer" "pd \<noteq> server_C (get_c_obj s m ob)"
      and a: "plat_access (phantom_machine_state_'' s) ob pd AND 2 \<noteq> 0" for ob
  proof -
    have "vadm (view m s) ob (v_taint (view m s) pd)"
      using safe ob a b unfolding kernel_safe_def raw view_obj[OF midD(6)[OF md ob], symmetric] by simp
    then show ?thesis using adm[OF _ ob] unfolding view_pd[OF p16] by blast
  qed
  show ?thesis unfolding within_taint_def Let_def mask_consts_eq using caps maps by blast
qed

lemma safe_inv_within_taint:
  assumes sf: "safe_inv stp m s" and pd: "pd < pd_cnt s m"
    and up: "failed_C (get_c_pd s m pd) = 0 \<or> stp \<and> plat_running (phantom_machine_state_'' s) pd"
  shows "within_taint m s pd"
proof -
  note md = safe_inv_mid[OF sf]
  have v: "vinv (view m s)" "v_stop (view m s) = stp" "pd < v_pds (view m s)" using sf pd unfolding safe_inv_def by simp_all
  have "v_run (view m s) pd = plat_running (phantom_machine_state_'' s) pd" by (simp add: view_def Let_def)
  then have "kernel_safe (view m s) pd"
    using up vinv_unfailed_safe[OF v(1,3)] vinv_running_safe[OF v(1,3)] v(2) unfolding view_pd[OF midD(5)[OF md pd]] by blast
  then show ?thesis by (rule kernel_safe_within_taint[OF md pd])
qed

text \<open>
  The main result. It starts from any state that matches the model and allows any requests with any
  arguments. Any platform call may fail, at any time.

  A domain that the monitor has not given up on is within its taint, whatever happens. If suspending
  a domain always works, then so is every domain that can run.
\<close>

theorem requests_within_taint:
  assumes rel: "state_rel cfg m s st"
  shows "request_calls m rs \<bullet> s \<lbrace> \<lambda>Res _ t. \<forall>pd < pd_cnt t m.
    (failed_C (get_c_pd t m pd) = 0 \<longrightarrow> within_taint m t pd) \<and>
    (plat_can_stop (phantom_machine_state_'' s) \<and> plat_running (phantom_machine_state_'' t) pd \<longrightarrow> within_taint m t pd) \<rbrace>"
  by (rule runs_to_weaken[OF requests_safe[OF state_rel_safe_inv[OF rel]]])
    (auto intro: safe_inv_within_taint split: exception_or_result_splits)

text \<open>The same from the moment the monitor starts, for any domains and objects that the caller adds.\<close>

theorem start_within_taint:
  assumes start: "before_setup cfg m s" and kinds: "\<forall>r \<in> set cs. kind_ok r"
  shows "(do { _ \<leftarrow> agentic_init' m; _ \<leftarrow> setup_calls m cs; request_calls m rs }) \<bullet> s \<lbrace> \<lambda>Res _ t. \<forall>pd < pd_cnt t m.
    (failed_C (get_c_pd t m pd) = 0 \<longrightarrow> within_taint m t pd) \<and>
    (plat_can_stop (phantom_machine_state_'' s) \<and> plat_running (phantom_machine_state_'' t) pd \<longrightarrow> within_taint m t pd) \<rbrace>"
proof -
  have "(do { _ \<leftarrow> (do { _ \<leftarrow> agentic_init' m; setup_calls m cs }); request_calls m rs }) \<bullet> s \<lbrace> \<lambda>Res _ t. \<forall>pd < pd_cnt t m.
    (failed_C (get_c_pd t m pd) = 0 \<longrightarrow> within_taint m t pd) \<and>
    (plat_can_stop (phantom_machine_state_'' s) \<and> plat_running (phantom_machine_state_'' t) pd \<longrightarrow> within_taint m t pd) \<rbrace>"
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF setup_establishes_state_rel[OF start kinds]])
    subgoal for r t
      apply (cases r rule: exception_or_result_cases; clarsimp)
      apply (drule requests_within_taint[where rs = rs])
      apply (erule runs_to_weaken)
      apply (auto split: exception_or_result_splits)
      done
    done
  then show ?thesis by (simp add: bind_assoc)
qed

section \<open>What the assumptions rule out\<close>

text \<open>
  The assumptions can be met when platform calls fail and only suspending always works. Two domains
  and two objects are then added.
\<close>

definition f_c_state :: lifted_globals where
  "f_c_state \<equiv> z_c_state\<lparr>phantom_machine_state_'' := z_plat\<lparr>plat_ok := False\<rparr>\<rparr>"

theorem start_within_taint_witness:
  "before_setup w_cfg w_mon f_c_state \<and> (\<forall>r \<in> set z_calls. kind_ok r) \<and>
    \<not> plat_ok (phantom_machine_state_'' f_c_state) \<and> plat_can_stop (phantom_machine_state_'' f_c_state) \<and>
    ((do { _ \<leftarrow> agentic_init' w_mon; setup_calls w_mon z_calls }) \<bullet> f_c_state
      \<lbrace> \<lambda>Res _ t. pd_cnt t w_mon = 2 \<and> obj_cnt t w_mon = 2 \<rbrace>)"
proof -
  have b: "before_setup w_cfg w_mon f_c_state"
  proof -
    have "mon_valid f_c_state w_mon" by (rule w_mon_valid[of _ undefined]) (simp add: f_c_state_def z_c_state_def)
    then show ?thesis
      unfolding before_setup_def using w_cfg_ok
      by (simp add: f_c_state_def z_c_state_def z_plat_def idle_plat_def unused_pd_def unused_obj_def heap_agentic_pd_C_def)
  qed
  have "pd_cnt (fold (c_setup_call w_mon) z_calls (c_init w_mon f_c_state)) w_mon = 2 \<and>
      obj_cnt (fold (c_setup_call w_mon) z_calls (c_init w_mon f_c_state)) w_mon = 2"
    by (simp add: z_calls_def known_server_def)
  then have "(do { _ \<leftarrow> agentic_init' w_mon; setup_calls w_mon z_calls }) \<bullet> f_c_state
      \<lbrace> \<lambda>Res _ t. pd_cnt t w_mon = 2 \<and> obj_cnt t w_mon = 2 \<rbrace>"
    by (intro runs_to_weaken[OF setup_establishes_state_rel[OF b z_kinds]]) (auto split: exception_or_result_splits)
  then show ?thesis using b z_kinds by (simp add: f_c_state_def z_plat_def)
qed

text \<open>
  The invariant allows a failed domain to keep a right that its taint rules out, as long as it is
  stopped. If suspending can fail too, such a domain may still run, so the assumption that it always
  works is needed.
\<close>

definition f_view :: "bool \<Rightarrow> view" where
  "f_view stp = \<lparr>v_pds = 1, v_obs = 1, v_stop = stp, v_taint = \<lambda>_. 1, v_slots = \<lambda>_. 1, v_failed = \<lambda>_. True,
    v_susp = \<lambda>_. 0, v_live = \<lambda>_ _. True, v_obj = \<lambda>_ _. 0, v_rights = \<lambda>_ _. 2, v_buf = \<lambda>_. False,
    v_mem = \<lambda>_. True, v_open = \<lambda>_. False, v_label = \<lambda>_. 0, v_clear = \<lambda>_. - 1, v_server = \<lambda>_. 0,
    v_mapped = \<lambda>_ _. False, v_run = \<lambda>_. \<not> stp, v_caps = \<lambda>_ _. Some (0, 2, 0), v_access = \<lambda>_ _. 0\<rparr>"

lemma failed_domain_must_stop:
  "vinv (f_view True)" "\<not> v_run (f_view True) 0" "\<not> kernel_safe (f_view True) 0"
  "vinv (f_view False)" "v_run (f_view False) 0" "\<not> kernel_safe (f_view False) 0"
proof -
  have "slot_in (f_view b) 0 1" for b by (simp add: f_view_def slot_in_def)
  moreover have "\<not> vadm (f_view b) 0 (v_taint (f_view b) 0)" for b by (simp add: f_view_def vadm_def)
  moreover have "v_caps (f_view b) 0 1 = Some (0, 2, 0)" for b by (simp add: f_view_def)
  moreover have "(2 :: 32 word) AND 6 \<noteq> 0" by simp
  ultimately show "\<not> kernel_safe (f_view True) 0" "\<not> kernel_safe (f_view False) 0" unfolding kernel_safe_def by blast+
  show "\<not> v_run (f_view True) 0" "v_run (f_view False) 0" by (simp_all add: f_view_def)
  show "vinv (f_view True)" "vinv (f_view False)" by (simp_all add: vinv_def vstruct_def vgood_def f_view_def)
qed

end
