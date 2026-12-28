(*
 * taint, narrow, revoke, mint and declassify keep every domain within its taint, whatever the
 * platform calls return.
 *)

theory Agentic_C_Failure_Issue
  imports Agentic_C_Failure_Taint
begin

section \<open>Finishing a request\<close>

text \<open>
  Only the domain \<open>pd\<close> has changed since \<open>s\<close>. It has been stopped \<open>d\<close> times, and with \<open>ok\<close> it is in
  order unless it has failed.
\<close>

definition almost :: "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> 32 word \<Rightarrow> bool \<Rightarrow>
    lifted_globals \<Rightarrow> bool" where
  "almost m pd s d ok t \<longleftrightarrow> mid m t \<and> same_setup (view m s) (view m t) \<and>
    (\<forall>q. q \<noteq> pd \<longrightarrow> same_pd q (view m s) (view m t)) \<and> v_susp (view m t) pd = d \<and>
    (ok \<longrightarrow> \<not> v_failed (view m t) pd \<longrightarrow> slots_ok (view m t) pd \<and> maps_ok (view m t) pd)"

lemma almost_mid: "almost m pd s d ok t \<Longrightarrow> mid m t"
  and almost_less: "almost m pd s d ok t \<Longrightarrow> ok' \<longrightarrow> ok \<Longrightarrow> almost m pd s d ok' t"
  unfolding almost_def by blast+

lemma almost_loses:
  assumes a: "almost m pd s d ok t" and l: "loses pd d' l (view m t) (view m t')" and md: "mid m t'"
    and ok: "ok' \<Longrightarrow> \<not> v_failed (view m t') pd \<Longrightarrow> slots_ok (view m t') pd \<and> maps_ok (view m t') pd"
  shows "almost m pd s (d + d') ok' t'"
  using a l md ok losesD(12)[OF l] unfolding almost_def loses_def
  by (blast intro: same_setup_trans same_pd_trans)

lemma safe_inv_mid: "safe_inv stp m s \<Longrightarrow> mid m s"
  unfolding safe_inv_def vinv_def mid_def by simp

lemma safe_invD:
  assumes "safe_inv stp m s" "q < pd_cnt s m"
  shows "suspensions_C (get_c_pd s m q) = 0" "v_susp (view m s) q = 0"
    "\<not> v_failed (view m s) q \<Longrightarrow> slots_ok (view m s) q" "\<not> v_failed (view m s) q \<Longrightarrow> maps_ok (view m s) q"
proof -
  have g: "vgood (view m s) q" using assms unfolding safe_inv_def vinv_def by simp
  then show "v_susp (view m s) q = 0" "\<not> v_failed (view m s) q \<Longrightarrow> slots_ok (view m s) q"
    "\<not> v_failed (view m s) q \<Longrightarrow> maps_ok (view m s) q" unfolding vgood_def by simp_all
  then show "suspensions_C (get_c_pd s m q) = 0"
    unfolding view_pd(4)[OF midD(5)[OF safe_inv_mid[OF assms(1)] assms(2)]] by simp
qed

lemma almost_start: "safe_inv stp m s \<Longrightarrow> pd < pd_cnt s m \<Longrightarrow> almost m pd s 0 True s"
  unfolding almost_def using safe_invD safe_inv_mid by simp

lemma almost_safe:
  assumes "safe_inv stp m s" and a: "almost m pd s 0 True t"
  shows "safe_inv stp m t"
proof -
  have "vgood (view m t) q" if q: "q < pd_cnt t m" for q
  proof (cases "q = pd")
    case True
    then show ?thesis using a unfolding almost_def vgood_def by simp
  next
    case False
    have "vgood (view m t) q = vgood (view m s) q"
      using a False unfolding almost_def by (intro same_pd_good) blast+
    moreover have "q < pd_cnt s m" using q a unfolding almost_def same_setup_def by simp
    ultimately show ?thesis using assms(1) unfolding safe_inv_def vinv_def by simp
  qed
  moreover have "v_stop (view m t) = v_stop (view m s)" using a unfolding almost_def same_setup_def by blast
  then have "v_stop (view m t) = stp" using assms(1) unfolding safe_inv_def by simp
  ultimately show ?thesis using almost_mid[OF a] unfolding safe_inv_def vinv_def mid_def by simp
qed

lemma almost_cnt:
  assumes "almost m pd s d ok t" "pd < pd_cnt s m"
  shows "pd < pd_cnt t m" "obj_cnt t m = obj_cnt s m" "pd < 16" "suspensions_C (get_c_pd t m pd) = d"
proof -
  show a: "pd < pd_cnt t m" "obj_cnt t m = obj_cnt s m" using assms unfolding almost_def same_setup_def by simp_all
  show p: "pd < 16" by (rule midD(5)[OF almost_mid[OF assms(1)] a(1)])
  show "suspensions_C (get_c_pd t m pd) = d" using assms(1) unfolding almost_def view_pd[OF p] by simp
qed

lemma almost_end:
  assumes sf: "safe_inv stp m s" and pd: "pd < pd_cnt s m"
    and a: "almost m pd s (if w = 0 then 0 else 1) (ok \<noteq> 0) t"
  shows "end' m pd w ok \<bullet> t \<lbrace> \<lambda>Res r t'. safe_inv stp m t' \<rbrace>"
proof -
  note c = almost_cnt[OF a pd]
  have fin: "safe_inv stp m t'"
    if e: "mid m t'" "only_stops pd (if w = 0 then 0 else - 1) (view m t) (view m t')"
      "ok = 0 \<longrightarrow> v_failed (view m t') pd" for t'
  proof -
    note d = only_stopsD[OF e(2)]
    have "slots_ok (view m t') pd \<and> maps_ok (view m t') pd" if up: "\<not> v_failed (view m t') pd"
    proof -
      have "ok \<noteq> 0" "\<not> v_failed (view m t) pd"
        using e(3) up losesD(14)[OF stops_loses[OF e(2)]] by blast+
      then show ?thesis using a unfolding almost_def d(10,11) by blast
    qed
    from almost_loses[OF a stops_loses[OF e(2)] e(1), of True, OF this]
    have "almost m pd s 0 True t'" by (simp split: if_splits)
    then show ?thesis by (rule almost_safe[OF sf])
  qed
  show ?thesis
    apply (rule runs_to_weaken[OF end'_mid[OF almost_mid[OF a] c(1,4), of ok]])
    apply (split exception_or_result_splits)
    apply (intro conjI allI impI)
     apply simp
    apply (rule fin; simp)
    done
qed

lemma almost_end_reply:
  assumes sf: "safe_inv stp m s" and pd: "pd < pd_cnt s m"
    and a: "almost m pd s (if w = 0 then 0 else 1) (ok \<noteq> 0) t"
  shows "do { r \<leftarrow> end' m pd w ok; reply' (st r) val } \<bullet> t \<lbrace> \<lambda>Res r t'. safe_inv stp m t' \<rbrace>"
  supply almost_end[OF sf pd a, runs_to_vcg] reply'_spec[runs_to_vcg]
  by runs_to_vcg

lemma almost_end_then_reply:
  assumes sf: "safe_inv stp m s" and pd: "pd < pd_cnt s m"
    and a: "almost m pd s (if w = 0 then 0 else 1) (ok \<noteq> 0) t"
  shows "end' m pd w ok \<bullet> t \<lbrace> \<lambda>Res r t'. reply' (st r) val \<bullet> t' \<lbrace> \<lambda>Res r t'. safe_inv stp m t' \<rbrace> \<rbrace>"
  by (rule runs_to_weaken[OF almost_end[OF sf pd a]])
    (auto split: exception_or_result_splits intro: runs_to_weaken[OF reply'_spec])

section \<open>Taint, narrow and revoke\<close>

lemma raise_taint'_almost:
  assumes a: "almost m pd s 0 True t" and pd: "pd < pd_cnt s m"
  shows "raise_taint' m pd l \<bullet> t \<lbrace> \<lambda>Res r t'. almost m pd s 0 True t' \<rbrace>"
proof -
  note c = almost_cnt[OF a pd]
  have fin: "almost m pd s 0 True t'"
    if "mid m t' \<and> loses pd 0 l (view m t) (view m t') \<and> keeps_all m pd t t' \<and>
      (\<not> v_failed (view m t') pd \<longrightarrow> slots_ok (view m t') pd)" for t'
  proof -
    have l: "loses pd 0 l (view m t) (view m t')" and k: "keeps_all m pd t t'" and mt: "mid m t'"
      and sl: "\<not> v_failed (view m t') pd \<longrightarrow> slots_ok (view m t') pd" using that by blast+
    have "maps_ok (view m t') pd" if up: "\<not> v_failed (view m t') pd"
    proof -
      have "maps_ok (view m t) pd" using a up losesD(14)[OF l] unfolding almost_def by blast
      then show ?thesis using k up losesD(2)[OF l] unfolding keeps_all_def maps_ok_def by simp
    qed
    from almost_loses[OF a l mt, of True] this sl show ?thesis by simp
  qed
  show ?thesis
    by (rule runs_to_weaken[OF raise_taint'_mid[OF almost_mid[OF a] c(1,4)]])
      (use fin in \<open>auto split: exception_or_result_splits\<close>)
qed

lemma pd_cnt_16: "mid m s \<Longrightarrow> \<not> pd_cnt s m \<le> pd \<Longrightarrow> pd < pd_cnt s m \<and> pd < 16"
  using midD(5) by (metis not_le)

theorem agentic_taint'_safe:
  assumes sf: "safe_inv stp m s"
  shows "agentic_taint' m holder labels \<bullet> s \<lbrace> \<lambda>Res r t. safe_inv stp m t \<rbrace>"
proof -
  note md = safe_inv_mid[OF sf]
  have raise: "raise_taint' m holder labels \<bullet> s \<lbrace> \<lambda>Res r t. safe_inv stp m t \<and> mon_valid t m \<and> IS_VALID(agentic_monitor_C) t m \<rbrace>"
    if "\<not> pd_cnt s m \<le> holder"
    by (rule runs_to_weaken[OF raise_taint'_almost[OF almost_start[OF sf]]])
      (use pd_cnt_16[OF md that] almost_safe[OF sf] midD(1)[OF safe_inv_mid[where stp = stp]] mon_validD(1) in
        \<open>auto split: exception_or_result_splits\<close>)
  show ?thesis
    unfolding agentic_taint'_def
    supply reply'_spec[runs_to_vcg] raise[runs_to_vcg]
    apply runs_to_vcg
    using sf mon_validD(1)[OF midD(1)[OF md]] pd_cnt_16[OF md] by auto
qed

lemma valid_slot'_mid:
  assumes md: "mid m s"
  shows "valid_slot' m pd sl \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> (r \<noteq> 0 \<longleftrightarrow> pd < pd_cnt s m \<and> 1 \<le> sl \<and>
    sl \<le> slots_C (get_c_pd s m pd) \<and> live_C (get_c_cap s m pd sl) \<noteq> 0) \<rbrace>"
  by (rule valid_slot'_spec[OF midD(1,3)[OF md]]) (use mid_slots(1)[OF md] in blast)

context one_slot
begin

lemmas must_wait_idx = must_wait[folded array_ptr_index_obj_ptr[OF slot(2), of m]]

lemma paused_almost:
  assumes "safe_inv stp m s" "paused w t"
  shows "almost m pd s (if w = 0 then 0 else 1) True t"
proof -
  have o: "only_stops pd (if w = 0 then 0 else 1) (view m s) (view m t)" and t: "mid m t"
    using assms(2) unfolding paused_def by simp_all
  note d = only_stopsD[OF o]
  have "slots_ok (view m t) pd \<and> maps_ok (view m t) pd" if "\<not> v_failed (view m t) pd"
    using that safe_invD(3,4)[OF assms(1) pd] losesD(14)[OF stops_loses[OF o]] unfolding d(10,11) by blast
  from almost_loses[OF almost_start[OF assms(1) pd] stops_loses[OF o] t, of True, OF this]
  show ?thesis by simp
qed

lemma pending_almost:
  assumes sf: "safe_inv stp m s" and pn: "pending m pd sl rs s w t ok"
  shows "almost m pd s (if w = 0 then 0 else 1) (ok \<noteq> 0) t"
proof -
  have l: "loses pd (if w = 0 then 0 else 1) 0 (view m s) (view m t)" and t: "mid m t"
    and k: "ok \<noteq> 0 \<longrightarrow> (\<forall>ob < obj_cnt s m. map_ok (view m s) pd ob \<longrightarrow> map_ok (view m t) pd ob)"
    using pn unfolding pending_def by simp_all
  have "slots_ok (view m t) pd \<and> maps_ok (view m t) pd" if "ok \<noteq> 0" "\<not> v_failed (view m t) pd"
  proof -
    have "\<not> v_failed (view m s) pd" using that(2) losesD(14)[OF l] by blast
    note g = safe_invD(3,4)[OF sf pd this]
    show ?thesis using loses_slots_ok[OF l g(1)] g(2) k that(1) losesD(2)[OF l] unfolding maps_ok_def by simp
  qed
  from almost_loses[OF almost_start[OF sf pd] l t, of "ok \<noteq> 0", OF this] show ?thesis by simp
qed

lemma failed_almost:
  assumes sf: "safe_inv stp m s" and "paused w t" "ps' \<in> plat_less_cap pd sl (phantom_machine_state_'' t)"
  shows "almost m pd s (if w = 0 then 0 else 1) False (t\<lparr>phantom_machine_state_'' := ps'\<rparr>)"
  using pending_almost[OF sf failed_pending[OF assms(2,3)]] by simp

end

lemma valid_slot_cases:
  assumes md: "mid m s" and body: "pd < pd_cnt s m \<Longrightarrow> 1 \<le> sl \<Longrightarrow> sl \<le> slots_C (get_c_pd s m pd) \<Longrightarrow> P"
    and none: "valid_slot' m pd sl \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> r = 0 \<rbrace> \<Longrightarrow> P"
  shows P
proof (cases "pd < pd_cnt s m \<and> 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd)")
  case True
  then show ?thesis using body by blast
next
  case False
  show ?thesis
    by (rule none, rule runs_to_weaken[OF valid_slot'_mid[OF md]])
      (use False in \<open>auto split: exception_or_result_splits\<close>)
qed

theorem agentic_narrow'_safe:
  assumes sf: "safe_inv stp m s"
  shows "agentic_narrow' m holder sl rs \<bullet> s \<lbrace> \<lambda>Res r t. safe_inv stp m t \<rbrace>"
proof (rule valid_slot_cases[OF safe_inv_mid[OF sf], of holder sl])
  assume none: "valid_slot' m holder sl \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> r = 0 \<rbrace>"
  show ?thesis
    unfolding agentic_narrow'_def
    supply none[runs_to_vcg] reply'_spec[runs_to_vcg]
    by runs_to_vcg (use sf in simp_all)
next
  assume pd: "holder < pd_cnt s m" and sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m holder)"
  note md = safe_inv_mid[OF sf]
  interpret one_slot m s holder sl by unfold_locales (rule md pd sl safe_invD(1)[OF sf pd])+
  let ?kept = "rs AND the_rights"
  let ?set = "\<lambda>t. heap_agentic_cap_C_update ((\<lambda>h. h(cap_ptr m holder sl := issued_C_update (\<lambda>_. rs) (h (cap_ptr m holder sl)))) \<circ>
      (\<lambda>h. h(cap_ptr m holder sl := rights_C_update (\<lambda>_. ?kept) (h (cap_ptr m holder sl)))))
    (t\<lparr>phantom_machine_state_'' := plat_do_set_rights holder sl ?kept (phantom_machine_state_'' t)\<rparr>)"
  have k: "within ?kept the_rights" by simp
  have set: "done_set ?kept t (?set t)" if "paused w t" for w t
  proof -
    have fg: "((\<lambda>h. h(cap_ptr m holder sl := issued_C_update (\<lambda>_. rs) (h (cap_ptr m holder sl)))) \<circ>
        (\<lambda>h. h(cap_ptr m holder sl := rights_C_update (\<lambda>_. ?kept) (h (cap_ptr m holder sl))))) =
        (\<lambda>h. h(cap_ptr m holder sl := issued_C_update (\<lambda>_. rs) (rights_C_update (\<lambda>_. ?kept) (h (cap_ptr m holder sl)))))"
      by (rule ext) simp
    show ?thesis
      unfolding done_set_def fg
        view_cap_upd[OF p16 slot(3), where g = "\<lambda>c. issued_C_update (\<lambda>_. rs) (rights_C_update (\<lambda>_. ?kept) c)"]
        view_cap_upd[OF p16 slot(3), where g = "rights_C_update (\<lambda>_. ?kept)"]
      using pausedD(2)[OF that] by (simp add: Let_def)
  qed
  have rem: "the_rights AND NOT ?kept = the_rights AND (NOT rs OR NOT the_rights)" by simp
  note clean = clean_up_pending[OF _ set k, unfolded rem]
  have same: "almost m holder s (if w = 0 then 0 else 1) (ok \<noteq> 0) (?set t)"
    if "paused w t" "the_rights AND (NOT rs OR NOT the_rights) = 0" for w t and ok :: "8 word"
  proof -
    have "the_rights AND NOT ?kept = 0" unfolding rem by (rule that(2))
    note pn = done_set_pending(5)[OF that(1) set[OF that(1)] k this, of ok]
    show ?thesis using pending_almost[OF sf pn] .
  qed
  show ?thesis
    unfolding agentic_narrow'_def
    supply valid_slot'_mid[OF md, runs_to_vcg] reply'_spec[runs_to_vcg]
    supply must_wait_idx[runs_to_vcg] begin_paused[runs_to_vcg] agentic_plat_narrow'_gen[runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule sf)
    subgoal by (rule slot(3))
    subgoal by (rule p16)
    subgoal by (rule mon_validD(1)[OF mv])
    subgoal by (rule mon_validD(3)[OF mv p16 slot(3)])
    subgoal by (rule sf)
    subgoal by (rule slot(2))
    subgoal for v w ok t
      apply (rule runs_to_weaken[OF clean], assumption, assumption, assumption, rule pausedD(5), assumption)
      apply (clarsimp split: exception_or_result_splits)
      apply (drule pending_almost[OF sf])
      apply runs_to_vcg
      apply (intro conjI impI)
      by (rule almost_end_reply[OF sf pd]; erule almost_less; simp)+
    subgoal by (rule almost_end_then_reply[OF sf pd same])
    subgoal
      by (rule almost_end_then_reply[OF sf pd]) (use failed_almost[OF sf] in simp)
    done
qed

context one_slot
begin

lemma drop_clean:
  assumes sf: "safe_inv stp m s" and ps: "paused w t" and wt: "waits the_rights w" and mv2: "mon_valid t2 m"
    and vw: "view m t2 = view m (heap_agentic_cap_C_update
      (\<lambda>h. h(cap_ptr m pd sl := live_C_update (\<lambda>_. 0) (h (cap_ptr m pd sl))))
      (t\<lparr>phantom_machine_state_'' := plat_do_revoke pd sl (phantom_machine_state_'' t)\<rparr>))"
    and ob: "ob = the_ob" and rr: "rr = the_rights"
  shows "clean_up' m pd ob badge rr 0 \<bullet> t2
    \<lbrace> \<lambda>Res r t3. almost m pd s (if w = 0 then 0 else 1) (r \<noteq> 0) t3 \<rbrace>"
proof -
  note p = pausedD[OF ps] and al = paused_almost[OF sf ps]
  have v: "view m t2 = (view m t)\<lparr>v_caps := (v_caps (view m t))(pd := (v_caps (view m t) pd)(sl := None)),
      v_live := (v_live (view m t))(pd := (v_live (view m t) pd)(sl := False))\<rparr>"
    unfolding vw view_cap_upd[OF p16 slot(3), where g = "live_C_update (\<lambda>_. 0)"]
    by (simp add: Let_def view_phantom plat_do_revoke_def plat_set_cap_def fun_upd_idem flip: view_cap[OF p16 slot(3)])
  have pt: "pd < v_pds (view m t)" using p(3) by simp
  note step = drop_slot_step[OF midD(2)[OF p(1)] pt v]
  have t2: "mid m t2" using step(1) mv2 unfolding mid_def by simp
  have s2: "same_setup (view m t) (view m t2)" "\<And>q. q \<noteq> pd \<Longrightarrow> same_pd q (view m t) (view m t2)"
    by (simp_all add: v same_setup_def same_pd_def)
  have f2: "v_failed (view m t2) pd = v_failed (view m t) pd" and b2: "v_buf (view m t2) = v_buf (view m t)"
    and sp: "v_susp (view m t2) pd = v_susp (view m t) pd" and m2: "v_mem (view m t2) = v_mem (view m t)"
    by (simp_all add: v)
  have pre: "pd < pd_cnt t2 m" "ob < obj_cnt t2 m" "v_mem (view m t2) ob \<Longrightarrow> suspensions_C (get_c_pd t2 m pd) = 0"
  proof -
    show c: "pd < pd_cnt t2 m" "ob < obj_cnt t2 m" using s2(1) p(3,7) slot(1) unfolding same_setup_def ob by simp_all
    show "suspensions_C (get_c_pd t2 m pd) = 0" if "v_mem (view m t2) ob"
    proof -
      have "v_mem (view m s) the_ob" using that losesD(5)[OF p(9)] unfolding m2 ob by simp
      then have "w = 0" using wt unfolding waits_def by blast
      then show ?thesis using sp p(8) unfolding view_pd[OF p16] by simp
    qed
  qed
  have a2: "almost m pd s (if w = 0 then 0 else 1) False t2"
  proof -
    have "same_setup (view m s) (view m t)" "\<And>q. q \<noteq> pd \<Longrightarrow> same_pd q (view m s) (view m t)"
      "v_susp (view m t) pd = (if w = 0 then 0 else 1)" using al unfolding almost_def by blast+
    then show ?thesis
      using same_setup_trans[OF _ s2(1)] same_pd_trans[OF _ s2(2)] sp t2 unfolding almost_def by simp
  qed
  have fin: "almost m pd s (if w = 0 then 0 else 1) (r \<noteq> 0) t3"
    if tr: "trims m pd t2 t3"
      and mp: "r \<noteq> 0 \<and> v_buf (view m t2) ob \<and> the_rights AND MASK_RW \<noteq> 0 \<longrightarrow> map_ok (view m t3) pd ob"
    for r :: "8 word" and t3
  proof -
    note l = trims_loses[OF tr]
    have "slots_ok (view m t3) pd \<and> maps_ok (view m t3) pd" if r: "r \<noteq> 0" and up: "\<not> v_failed (view m t3) pd"
    proof -
      have "\<not> v_failed (view m t) pd" using up losesD(14)[OF l] f2 by blast
      then have g: "slots_ok (view m t) pd" "maps_ok (view m t) pd" using al unfolding almost_def by blast+
      have "map_ok (view m t3) pd x" if x: "x < obj_cnt t2 m" for x
      proof (cases "x = ob \<and> (v_buf (view m t2) ob \<longrightarrow> the_rights AND MASK_RW \<noteq> 0)")
        case True
        then show ?thesis using mp r losesD(4)[OF l] unfolding map_ok_def by auto
      next
        case False
        have "v_rights (view m t) pd sl AND 2 = 0" if "the_rights AND MASK_RW = 0"
          using rights_split[of the_rights 0] that p(6) unfolding view_cap[OF p16 slot(3)] by auto
        moreover have "v_obj (view m t) pd sl = ob" using p(5) unfolding view_cap[OF p16 slot(3)] ob .
        moreover have "map_ok (view m t) pd x"
          using g(2) x s2(1) unfolding maps_ok_def same_setup_def by simp
        ultimately have "map_ok (view m t2) pd x" using step(3)[of x] False by blast
        then show ?thesis using keeps_maps_map_ok[OF l trims_keeps[OF tr] midD(2)[OF t2]] x by simp
      qed
      then show ?thesis using loses_slots_ok[OF l step(2)[OF g(1)]] losesD(2)[OF l] unfolding maps_ok_def by simp
    qed
    from almost_loses[OF a2 l trims_mid[OF tr], of "r \<noteq> 0", OF this] show ?thesis by simp
  qed
  show ?thesis
    unfolding rr
    apply (rule runs_to_weaken[OF clean_up'_mid[OF t2 pre(1,2)]])
     apply (rule pre(3), assumption)
    apply (split exception_or_result_splits)
    apply (intro conjI allI impI)
     apply simp
    apply (rule fin; simp)
    done
qed

end

theorem agentic_revoke'_safe:
  assumes sf: "safe_inv stp m s"
  shows "agentic_revoke' m holder sl \<bullet> s \<lbrace> \<lambda>Res r t. safe_inv stp m t \<rbrace>"
proof (rule valid_slot_cases[OF safe_inv_mid[OF sf], of holder sl])
  assume none: "valid_slot' m holder sl \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> r = 0 \<rbrace>"
  show ?thesis
    unfolding agentic_revoke'_def
    supply none[runs_to_vcg] reply'_spec[runs_to_vcg]
    by runs_to_vcg (use sf in simp_all)
next
  assume pd: "holder < pd_cnt s m" and sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m holder)"
  note md = safe_inv_mid[OF sf]
  interpret one_slot m s holder sl by unfold_locales (rule md pd sl safe_invD(1)[OF sf pd])+
  show ?thesis
    unfolding agentic_revoke'_def
    supply valid_slot'_mid[OF md, runs_to_vcg] reply'_spec[runs_to_vcg]
    supply must_wait_idx[runs_to_vcg] begin_paused[runs_to_vcg] agentic_plat_revoke'_gen[runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule sf)
    subgoal by (rule slot(3))
    subgoal by (rule p16)
    subgoal by (rule mon_validD(1)[OF mv])
    subgoal by (rule mon_validD(3)[OF mv p16 slot(3)])
    subgoal by (rule slot(2))
    subgoal for v w ok t
      apply (rule runs_to_weaken[OF drop_clean[OF sf _ _ _ refl]], assumption, assumption)
         apply (simp add: pausedD(2))
        apply (simp add: pausedD(5))
       apply (simp add: pausedD(6))
      apply (clarsimp split: exception_or_result_splits)
      apply runs_to_vcg
      apply (intro conjI impI)
      by (rule almost_end_reply[OF sf pd]; erule almost_less; simp)+
    subgoal
      by (rule almost_end_then_reply[OF sf pd]) (use failed_almost[OF sf] in simp)
    done
qed

section \<open>Issuing a capability: mint and declassify\<close>

text \<open>As @{const almost}, for a request that began in some safe state.\<close>

definition near :: "bool \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> bool \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "near stp m pd ok t \<longleftrightarrow> (\<exists>s. safe_inv stp m s \<and> pd < pd_cnt s m \<and> almost m pd s 0 ok t)"

lemma near_safe: "near stp m pd True t \<Longrightarrow> safe_inv stp m t"
  unfolding near_def using almost_safe by blast

lemma near_less: "near stp m pd ok t \<Longrightarrow> ok' \<longrightarrow> ok \<Longrightarrow> near stp m pd ok' t"
  unfolding near_def using almost_less by blast

lemma near_mid: "near stp m pd ok t \<Longrightarrow> mid m t"
  unfolding near_def using almost_mid by blast

lemma raise_taint'_near:
  assumes "near stp m pd True t"
  shows "raise_taint' m pd l \<bullet> t \<lbrace> \<lambda>Res r t'. near stp m pd True t' \<rbrace>"
proof -
  obtain s where s: "safe_inv stp m s" "pd < pd_cnt s m" "almost m pd s 0 True t" using assms unfolding near_def by blast
  show ?thesis
    by (rule runs_to_weaken[OF raise_taint'_almost[OF s(3,2)]])
      (use s in \<open>auto simp: near_def split: exception_or_result_splits\<close>)
qed

lemma use_badge'_safe:
  assumes sf: "safe_inv stp m s" and o32: "ob < 32"
  shows "use_badge' (obj_ptr m ob) badge \<bullet> s \<lbrace> \<lambda>Res r t. safe_inv stp m t \<and> view m t = view m s \<and> mon_valid t m \<rbrace>"
proof -
  have mv: "mon_valid s m" using sf unfolding safe_inv_def by simp
  let ?t = "heap_agentic_object_C_update (\<lambda>h. h(obj_ptr m ob := badge_used_C_update
      (\<lambda>a. Arrays.update a (unat badge) 1) (h (obj_ptr m ob)))) s"
  have v: "view m ?t = view m s" by (rule view_badge_upd[OF o32])
  then have "safe_inv stp m ?t \<and> view m ?t = view m s \<and> mon_valid ?t m" using sf mv unfolding safe_inv_def by simp
  then show ?thesis
    using sf mv by (intro runs_to_weaken[OF use_badge'_spec[OF mv o32]])
      (auto split: exception_or_result_splits if_splits)
qed

text \<open>The state after a capability is issued, as a summary.\<close>

definition issued_view :: "32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> view \<Rightarrow> view" where
  "issued_view pd ob rs b vw = (let sl = v_slots vw pd + 1 in
    vw\<lparr>v_slots := (v_slots vw)(pd := sl), v_live := (v_live vw)(pd := (v_live vw pd)(sl := True)),
      v_obj := (v_obj vw)(pd := (v_obj vw pd)(sl := ob)),
      v_rights := (v_rights vw)(pd := (v_rights vw pd)(sl := rs)),
      v_caps := (v_caps vw)(pd := (v_caps vw pd)(sl := Some (ob, rs, b)))\<rparr>)"

lemma issue'_view:
  assumes md: "mid m s" and pd: "pd < pd_cnt s m"
  shows "issue' m pd ob rs b \<bullet> s \<lbrace> \<lambda>Res r t.
    (status_C r \<in> {AGENTIC_NO_SPACE, AGENTIC_KERNEL_ERROR} \<and> t = s) \<or>
    (status_C r = AGENTIC_OK \<and> v_slots (view m s) pd < 64 \<and> value_C r = UCAST(32 \<rightarrow> 64) (v_slots (view m s) pd + 1) \<and>
      mon_valid t m \<and> view m t = issued_view pd ob rs b (view m s)) \<rbrace>"
proof -
  note mv = midD(1)[OF md] and p16 = midD(5)[OF md pd]
  let ?n = "slots_C (get_c_pd s m pd)"
  show ?thesis
  proof (cases "?n < 64")
    case False
    then show ?thesis
      by (intro runs_to_weaken[OF issue'_no_space[OF mv p16]]) (auto split: exception_or_result_splits)
  next
    case True
    let ?sl = "?n + 1"
    let ?cc = "live_C_update (\<lambda>_. 1) (object_C_update (\<lambda>_. ob) (rights_C_update (\<lambda>_. rs)
        (issued_C_update (\<lambda>_. rs) (badge_C_update (\<lambda>_. b) (get_c_cap s m pd ?sl)))))"
    have sl65: "?sl < 65" using True by unat_arith
    let ?t = "heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd ?sl := ?cc))
        (dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (slots_C_update (\<lambda>_. ?sl)))
          (s\<lparr>phantom_machine_state_'' := plat_do_install pd ?sl ob rs b (phantom_machine_state_'' s)\<rparr>))"
    have "view m ?t = issued_view pd ob rs b (view m s)"
      unfolding view_cap_upd[OF p16 sl65, where g = "\<lambda>_. ?cc"] view_pd_upd(4)[OF p16]
      by (simp add: Let_def issued_view_def view_phantom plat_do_install_def plat_set_cap_def view_pd[OF p16])
    moreover have "mon_valid ?t m" using mv by simp
    ultimately show ?thesis
      using True by (intro runs_to_weaken[OF issue'_fail_closed[OF mv p16 True]])
        (auto simp: Let_def view_pd[OF p16] split: exception_or_result_splits)
  qed
qed

lemma issued_almost:
  assumes sf: "safe_inv stp m s" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and room: "v_slots (view m s) pd < 64" and mv: "mon_valid t m"
    and vw: "view m t = issued_view pd ob rs b (view m s)"
    and adm: "rs AND 6 \<noteq> 0 \<longrightarrow> vadm (view m s) ob (v_taint (view m s) pd)"
  shows "almost m pd s 0 True t"
proof -
  note md = safe_inv_mid[OF sf]
  have pd': "pd < v_pds (view m s)" and ob': "ob < v_obs (view m s)" using pd ob by simp_all
  note step = issue_step[OF midD(2)[OF md] pd' ob' room refl vw[unfolded issued_view_def Let_def]]
  have "v_failed (view m t) = v_failed (view m s)" "v_susp (view m t) = v_susp (view m s)" "v_obs (view m t) = v_obs (view m s)"
    unfolding vw by (simp_all add: issued_view_def Let_def)
  then show ?thesis
    using step(1-3) step(6)[OF _ adm] step(8) mv safe_invD[OF sf pd]
    unfolding almost_def mid_def maps_ok_def by simp
qed

lemma issue'_near:
  assumes sf: "safe_inv stp m s" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and adm: "rs AND 6 \<noteq> 0 \<longrightarrow> vadm (view m s) ob (v_taint (view m s) pd)"
  shows "issue' m pd ob rs b \<bullet> s \<lbrace> \<lambda>Res r t. near stp m pd True t \<and> mon_valid t m \<rbrace>"
  using almost_start[OF sf pd] issued_almost[OF sf pd ob _ _ _ adm] sf pd midD(1)[OF safe_inv_mid[OF sf]]
  by (intro runs_to_weaken[OF issue'_view[OF safe_inv_mid[OF sf] pd]])
    (auto simp: near_def split: exception_or_result_splits)

text \<open>Looking for the buffers that a badge selects changes nothing.\<close>

lemma has_buffer'_same:
  assumes "safe_inv stp m t" "pd < 16"
  shows "has_buffer' m pd srv b \<bullet> t \<lbrace> \<lambda>Res r t'. t' = t \<rbrace>"
proof -
  note md = safe_inv_mid[OF assms(1)]
  show ?thesis
    by (rule runs_to_weaken[OF has_buffer'_spec[OF midD(1)[OF md] assms(2) midD(4)[OF md]]])
      (simp split: exception_or_result_splits)
qed

theorem agentic_declassify'_safe:
  assumes sf: "safe_inv stp m s"
  shows "agentic_declassify' m holder ob badge \<bullet> s \<lbrace> \<lambda>Res r t. safe_inv stp m t \<rbrace>"
proof (cases "holder < pd_cnt s m \<and> ob < obj_cnt s m")
  case False
  then show ?thesis
    unfolding agentic_declassify'_def
    supply reply'_spec[runs_to_vcg]
    apply runs_to_vcg
    using sf mon_validD(1)[OF midD(1)[OF safe_inv_mid[OF sf]]] by auto
next
  case True
  note md = safe_inv_mid[OF sf]
  have pd: "holder < pd_cnt s m" and ob: "ob < obj_cnt s m" using True by simp_all
  note p16 = midD(5)[OF md pd] and o32 = midD(6)[OF md ob] and mv = midD(1)[OF md]
  have issue: "issue' m holder ob rs b \<bullet> t \<lbrace> \<lambda>Res r t'. safe_inv stp m t' \<rbrace>"
    if "safe_inv stp m t \<and> view m t = view m s \<and> mon_valid t m" "kind_C (get_c_obj s m ob) = AGENTIC_KIND_SANITISER"
    for t rs b
  proof -
    have vt: "view m t = view m s" and st: "safe_inv stp m t" using that by simp_all
    have c: "holder < pd_cnt t m" "ob < obj_cnt t m" using arg_cong[OF vt, of v_pds] arg_cong[OF vt, of v_obs] pd ob by simp_all
    have "v_open (view m t) ob"
      unfolding vt view_obj[OF o32] that(2) by (simp add: to_kind_def AGENTIC_KIND_BUFFER_def
          AGENTIC_KIND_STORE_def AGENTIC_KIND_TOOL_def AGENTIC_KIND_SANITISER_def)
    then have "vadm (view m t) ob l" for l
      using vstruct_open[OF midD(2)[OF safe_inv_mid[OF st]]] c(2) by simp
    then show ?thesis
      by (intro runs_to_weaken[OF issue'_near[OF st c]]) (auto intro: near_safe split: exception_or_result_splits)
  qed
  show ?thesis
    unfolding agentic_declassify'_def
    supply reply'_spec[runs_to_vcg] use_badge'_safe[OF sf o32, runs_to_vcg] issue[runs_to_vcg]
      has_buffer'_same[OF _ p16, runs_to_vcg]
    apply runs_to_vcg
    using sf mon_validD(1)[OF mv] mon_validD(4)[OF mv o32] o32 True by auto
qed

theorem agentic_mint'_safe:
  assumes sf: "safe_inv stp m s"
  shows "agentic_mint' m holder ob rs badge \<bullet> s \<lbrace> \<lambda>Res r t. safe_inv stp m t \<rbrace>"
proof (cases "holder < pd_cnt s m \<and> ob < obj_cnt s m")
  case False
  then show ?thesis
    unfolding agentic_mint'_def
    supply reply'_spec[runs_to_vcg]
    apply runs_to_vcg
    using sf mon_validD(1)[OF midD(1)[OF safe_inv_mid[OF sf]]] by auto
next
  case True
  note md = safe_inv_mid[OF sf]
  have pd: "holder < pd_cnt s m" and ob: "ob < obj_cnt s m" using True by simp_all
  note p16 = midD(5)[OF md pd] and o32 = midD(6)[OF md ob] and mv = midD(1)[OF md]
  have valid: "IS_VALID(agentic_monitor_C) t m" "IS_VALID(agentic_object_C) t (obj_ptr m ob)" if "mon_valid t m" for t
    using mon_validD(1)[OF that] mon_validD(4)[OF that o32] by simp_all
  have issue: "issue' m holder ob rs b \<bullet> t \<lbrace> \<lambda>Res r t'. near stp m holder True t' \<and> mon_valid t' m \<rbrace>"
    if "safe_inv stp m t \<and> view m t = view m s \<and> mon_valid t m"
      "rs AND 6 \<noteq> 0 \<longrightarrow> vadm (view m s) ob (taint_C (get_c_pd t m holder))" for t b
  proof (rule issue'_near)
    show "safe_inv stp m t" using that by simp
    have vt: "view m t = view m s" using that by simp
    show "holder < pd_cnt t m" "ob < obj_cnt t m" using arg_cong[OF vt, of v_pds] arg_cong[OF vt, of v_obs] pd ob by simp_all
    show "rs AND 6 \<noteq> 0 \<longrightarrow> vadm (view m t) ob (v_taint (view m t) holder)"
      using that unfolding view_pd(1)[OF p16] by simp
  qed
  have adm: "admits' (obj_ptr m ob) l \<bullet> t \<lbrace> \<lambda>Res r t'. t' = t \<and> (r \<noteq> 0 \<longleftrightarrow> vadm (view m s) ob l) \<rbrace>"
    if "view m t = view m s" "mon_valid t m" for t l
    using admits'_view[OF that(2) o32, of l] unfolding that(1) .
  show ?thesis
    unfolding agentic_mint'_def
    supply reply'_spec[runs_to_vcg] valid_rights'_spec[runs_to_vcg] use_badge'_safe[OF sf o32, runs_to_vcg]
    supply adm[runs_to_vcg] issue[runs_to_vcg] raise_taint'_near[runs_to_vcg] has_buffer'_same[OF _ p16, runs_to_vcg]
    apply runs_to_vcg
    using sf valid[OF mv] o32 p16 True valid near_safe by (auto simp: mask_consts_eq split: if_splits)
qed

end
