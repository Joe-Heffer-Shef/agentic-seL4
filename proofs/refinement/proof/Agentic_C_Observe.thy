(*
 * What a domain holds, its taint and whether it runs, read from the C state. A matching state shows
 * what the model says, and a state after a failure is still safe (the other assumptions about
 * core.c in Agentic_Refinement.thy).
 *)

theory Agentic_C_Observe
  imports Agentic_C_Step
begin

setup \<open>Cached_Theory_Simproc.init_thy\<close>

section \<open>What can be read from the C state\<close>

text \<open>The number of a domain, given its name.\<close>

definition c_pd :: "c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> c_state \<Rightarrow> pd_id \<Rightarrow> 32 word option" where
  "c_pd cf m c p = (if \<exists>pd < pd_cnt (c_mem c) m. c_pd_name cf pd = p
    then Some (THE pd. pd < pd_cnt (c_mem c) m \<and> c_pd_name cf pd = p) else None)"

definition c_taint :: "c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> c_state \<Rightarrow> pd_id \<Rightarrow> label" where
  "c_taint cf m c p = (case c_pd cf m c p of None \<Rightarrow> {}
    | Some pd \<Rightarrow> bits_to_label (c_lbl_name cf) (taint_C (get_c_pd (c_mem c) m pd)))"

text \<open>
  What the kernel lets a domain use through the slots that the monitor has filled. This reads the
  platform's state, and not the monitor's own record of it.
\<close>

definition c_held :: "c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> c_state \<Rightarrow> pd_id \<Rightarrow> nat \<Rightarrow> (obj_id \<times> right set) option" where
  "c_held cf m c p k = (case c_pd cf m c p of None \<Rightarrow> None
    | Some pd \<Rightarrow> if 1 \<le> k \<and> k \<le> unat (slots_C (get_c_pd (c_mem c) m pd))
        then map_option (\<lambda>(ob, r, _). (c_obj_name cf ob, bits_to_rights r)) (plat_caps (c_plat c) pd (of_nat k))
        else None)"

definition c_runs :: "c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> c_state \<Rightarrow> pd_id \<Rightarrow> bool" where
  "c_runs cf m c p = (case c_pd cf m c p of None \<Rightarrow> False | Some pd \<Rightarrow> plat_running (c_plat c) pd)"

text \<open>The labels that an object admits, as the model has them.\<close>

definition c_clear :: "c_cfg \<Rightarrow> agentic_object_C \<Rightarrow> clearance" where
  "c_clear cf oc = (let k = to_kind (kind_C oc); l = bits_to_label (c_lbl_name cf) (label_C oc);
      c = to_clearance (c_lbl_name cf) k (clearance_C oc)
    in if k = Buffer \<or> k = Store then Some (case c of None \<Rightarrow> l | Some c' \<Rightarrow> c' \<inter> l) else c)"

text \<open>What holds even after a platform call has failed.\<close>

definition c_safe :: "Agentic_Flow_System.config \<Rightarrow> c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> c_state \<Rightarrow> bool" where
  "c_safe g cf m c \<longleftrightarrow> safe_inv True m (c_mem c) \<and> c_cfg_ok cf \<and>
    (\<forall>ob < obj_cnt (c_mem c) m. g_clear g (c_obj_name cf ob) = c_clear cf (get_c_obj (c_mem c) m ob))"

lemma c_pd_name:
  assumes "c_cfg_ok cf" "pd_cnt (c_mem c) m \<le> 16" "pd < pd_cnt (c_mem c) m"
  shows "c_pd cf m c (c_pd_name cf pd) = Some pd"
proof -
  have "(THE x. x < pd_cnt (c_mem c) m \<and> c_pd_name cf x = c_pd_name cf pd) = pd"
    by (rule the_equality) (use assms pd_name_eq[OF assms(1)] in \<open>auto dest: order.strict_trans2\<close>)
  then show ?thesis unfolding c_pd_def using assms(3) by auto
qed

lemma c_pd_cases:
  assumes "c_cfg_ok cf" "pd_cnt (c_mem c) m \<le> 16"
  obtains "c_pd cf m c p = None" "\<forall>pd < pd_cnt (c_mem c) m. c_pd_name cf pd \<noteq> p"
  | pd where "pd < pd_cnt (c_mem c) m" "p = c_pd_name cf pd" "c_pd cf m c p = Some pd"
proof (cases "\<exists>pd < pd_cnt (c_mem c) m. c_pd_name cf pd = p")
  case True
  then obtain pd where "pd < pd_cnt (c_mem c) m" "p = c_pd_name cf pd" by blast
  then show ?thesis using c_pd_name[OF assms] that(2) by blast
next
  case False
  then show ?thesis using that(1) by (simp add: c_pd_def)
qed

section \<open>The invariant after a failure\<close>

lemma outbound_bits: "outbound (bits_to_rights r) \<Longrightarrow> r AND 6 \<noteq> 0"
  unfolding outbound_def Write_in_bits_to_rights Call_in_bits_to_rights
  using within_meets[of 2 6 r] within_meets[of 4 6 r] by (auto simp: within_def and.commute)

lemma admits_clears:
  assumes "c_cfg_ok cf" "c_admits m s ob l"
  shows "clears (c_clear cf (get_c_obj s m ob)) (bits_to_label (c_lbl_name cf) l)"
proof -
  have "inj_on (c_lbl_name cf) {..<64}" using assms(1) unfolding c_cfg_ok_def by blast
  note sub = bits_to_label_subset_iff[OF this]
  show ?thesis using assms(2) unfolding c_admits_def
    by (auto simp: c_clear_def clears_def Let_def to_clearance_def sub[symmetric] split: option.splits)
qed

theorem c_safe_held:
  assumes safe: "c_safe g cf m c" and runs: "c_runs cf m c p" and held: "c_held cf m c p k = Some (x, R)" and out: "outbound R"
  shows "clears (g_clear g x) (c_taint cf m c p)"
proof -
  have sf: "safe_inv True m (c_mem c)" and cok: "c_cfg_ok cf" using safe unfolding c_safe_def by simp_all
  note cnt = midD(3)[OF safe_inv_mid[OF sf]]
  show ?thesis
  proof (cases rule: c_pd_cases[OF cok cnt, of p])
    case 1
    then show ?thesis using runs by (simp add: c_runs_def)
  next
    case (2 pd)
    have run: "plat_running (c_plat c) pd" using runs 2(3) by (simp add: c_runs_def)
    obtain ob r b where k: "1 \<le> k" "k \<le> unat (slots_C (get_c_pd (c_mem c) m pd))"
      and cap: "plat_caps (c_plat c) pd (of_nat k) = Some (ob, r, b)" "x = c_obj_name cf ob" "R = bits_to_rights r"
      using held 2(3) by (auto simp: c_held_def split: if_splits)
    have sl: "1 \<le> (of_nat k :: 32 word)" "of_nat k \<le> slots_C (get_c_pd (c_mem c) m pd)"
      using k unat_lt2p[of "slots_C (get_c_pd (c_mem c) m pd)"] by (simp_all add: word_le_nat_alt unat_of_nat)
    have "ob < obj_cnt (c_mem c) m \<and> c_admits m (c_mem c) ob (taint_C (get_c_pd (c_mem c) m pd))"
      using safe_inv_within_taint[OF sf 2(1)] run sl cap(1) outbound_bits[of r] out unfolding cap(3) within_taint_def Let_def mask_consts_eq
      by simp blast
    then show ?thesis using admits_clears[OF cok] safe unfolding c_safe_def c_taint_def 2(3) cap(2) by simp
  qed
qed

theorem c_monitor_safe:
  assumes safe: "c_safe g cf m c" and step: "c_step cf m e c c'"
  shows "c_safe g cf m c'"
proof -
  consider "c' = c" | r rep t where "can_end (request_call m r) (c_mem c) rep t" "c' = c\<lparr>c_mem := t\<rparr>"
    using step unfolding c_step_def by (auto split: if_splits)
  then show ?thesis
  proof cases
    case 1
    then show ?thesis using safe by simp
  next
    case 2
    have "fixed m (c_mem c) t" by (rule can_end_fixed[OF 2(1)])
    moreover have "safe_inv True m t" by (rule can_stop_kept[OF _ 2(1)]) (use safe in \<open>simp add: c_safe_def\<close>)
    ultimately show ?thesis using safe unfolding c_safe_def 2(2) fixed_def by (simp add: c_clear_def)
  qed
qed

theorem c_monitor_some:
  assumes safe: "c_safe g cf m c" and e: "by_monitor e"
  shows "\<exists>c'. c_step cf m e c c'"
proof -
  obtain q where q: "e = Ask q" using e by (cases e) (simp_all add: by_monitor_def)
  show ?thesis
  proof (cases "\<exists>r. asks cf r q")
    case True
    then obtain r where r: "asks cf r q" by blast
    have "safe_inv True m (c_mem c)" using safe unfolding c_safe_def by blast
    then obtain rep t where "can_end (request_call m r) (c_mem c) rep t"
      using can_end_some[OF request_safe request_progress] by blast
    then show ?thesis unfolding c_step_def q using r by auto
  qed (auto simp: c_step_def q)
qed

section \<open>What a matching state shows\<close>

lemma c_relD:
  assumes "c_rel g cf m np no c x"
  obtains st where "state_rel cf m (c_mem c) st" "linked st (c_seen c)" "cfg st = g" "see st (c_seen c) = see_run x"
    "op_state_rel cf m {} {} (c_mem c) st" "c_cfg_ok cf" "pd_cnt (c_mem c) m \<le> 16" "wf_state st"
proof -
  obtain st where st: "state_rel cf m (c_mem c) st" "linked st (c_seen c)" "cfg st = g" "see st (c_seen c) = see_run x"
    using assms unfolding c_rel_def by blast
  note op = base_state_rel_op[OF state_rel_base[OF st(1)]]
  show ?thesis by (rule that[OF st op op_state_relD(3,7)[OF op] linkedD(5)[OF st(2)]])
qed

theorem c_rel_is_safe: "c_rel g cf m np no c x \<Longrightarrow> c_safe g cf m c"
proof -
  assume rel: "c_rel g cf m np no c x"
  obtain st where st: "cfg st = g" "op_state_rel cf m {} {} (c_mem c) st" "c_cfg_ok cf" by (rule c_relD[OF rel])
  have "g_clear g (c_obj_name cf ob) = c_clear cf (get_c_obj (c_mem c) m ob)" if ob: "ob < obj_cnt (c_mem c) m" for ob
  proof -
    let ?oc = "get_c_obj (c_mem c) m ob"
    obtain ao where ao: "m_objects st (c_obj_name cf ob) = Some ao" "obj_rel cf (c_plat c) (pd_cnt (c_mem c) m) ob ?oc ao"
      by (rule op_state_rel_obj[OF st(2) ob])
    have f: "o_kind ao = to_kind (kind_C ?oc)" "o_label ao = bits_to_label (c_lbl_name cf) (label_C ?oc)"
      "o_clearance ao = to_clearance (c_lbl_name cf) (to_kind (kind_C ?oc)) (clearance_C ?oc)"
      using ao(2) unfolding obj_rel_def by blast+
    have "g_clear g (c_obj_name cf ob) = eff_clearance ao" unfolding st(1)[symmetric] using ao(1) by (simp add: cfg_def obj_field_def)
    also have "\<dots> = c_clear cf ?oc" unfolding eff_clearance_def c_clear_def Let_def f by (rule refl)
    finally show ?thesis .
  qed
  then show ?thesis unfolding c_safe_def using c_rel_safe[OF rel] st(3) by blast
qed

theorem c_rel_taint:
  assumes rel: "c_rel g cf m np no c x"
  shows "c_taint cf m c p = y_taint (see_run x) p"
proof -
  obtain st where st: "see st (c_seen c) = see_run x" "op_state_rel cf m {} {} (c_mem c) st" "c_cfg_ok cf" "pd_cnt (c_mem c) m \<le> 16"
    by (rule c_relD[OF rel])
  have y: "y_taint (see_run x) q = taint_of st q" for q unfolding st(1)[symmetric] by (simp add: see_def)
  show ?thesis
  proof (cases rule: c_pd_cases[OF st(3,4), of p])
    case 1
    have "taint_of st p = {}"
    proof (cases "p = monitor_pd")
      case True
      then show ?thesis using rel y unfolding c_rel_def by simp
    next
      case False
      then have "p \<notin> dom (m_pds st)" using 1(2) unfolding op_state_relD(9)[OF st(2)] by blast
      then show ?thesis by (simp add: taint_of_def domIff)
    qed
    then show ?thesis unfolding y c_taint_def 1(1) by simp
  next
    case (2 pd)
    obtain ap where "m_pds st (c_pd_name cf pd) = Some ap" "pd_rel cf (c_plat c) (pd \<in> {}) pd (get_c_pd (c_mem c) m pd) ap"
      by (rule op_state_rel_pd[OF st(2) 2(1)])
    then show ?thesis unfolding y c_taint_def 2(3) unfolding 2(2) by (simp add: taint_of_def pd_rel_def)
  qed
qed

theorem c_rel_held:
  assumes rel: "c_rel g cf m np no c x"
  shows "c_held cf m c p k = map_option (\<lambda>a. (k_obj a, k_rights a)) (y_caps (see_run x) p k)"
proof -
  obtain st where st: "state_rel cf m (c_mem c) st" "see st (c_seen c) = see_run x" "op_state_rel cf m {} {} (c_mem c) st"
    "c_cfg_ok cf" "pd_cnt (c_mem c) m \<le> 16" "wf_state st"
    by (rule c_relD[OF rel])
  have y: "y_caps (see_run x) = see_caps (m_caps st)" unfolding st(2)[symmetric] by (simp add: see_def)
  show ?thesis
  proof (cases rule: c_pd_cases[OF st(4,5), of p])
    case 1
    have "see_caps (m_caps st) p k = None"
    proof (rule ccontr)
      assume "see_caps (m_caps st) p k \<noteq> None"
      then obtain cid ac where ac: "m_caps st cid = Some ac" "slot_of ac = (p, k)" "p \<noteq> monitor_pd"
        unfolding not_None_eq see_caps_iff[OF st(6)] by blast
      then have h: "c_holder ac = p" by (simp add: slot_of_def)
      obtain q j where "q < pd_cnt (c_mem c) m" "cap_matches cf st q j (get_c_cap (c_mem c) m q j) ac"
        by (rule op_state_rel_cap_slot[OF st(3) ac(1)]) (use h ac(3) in auto)
      then show False using 1(2) h unfolding cap_matches_def by metis
    qed
    then show ?thesis unfolding y c_held_def 1(1) by simp
  next
    case (2 pd)
    let ?n = "slots_C (get_c_pd (c_mem c) m pd)" and ?s = "c_mem c"
    have p16: "pd < 16" using 2(1) st(5) by simp
    have ac: "see_caps (m_caps st) p k = (case cap_at (m_caps st) (p, k) of None \<Rightarrow> None | Some cid \<Rightarrow> Some (kcap_of (m_caps st) cid (the (m_caps st cid))))"
      by (simp add: see_caps_def split: option.splits)
    show ?thesis
    proof (cases "1 \<le> k \<and> k \<le> unat ?n")
      case False
      have "see_caps (m_caps st) p k = None"
      proof (rule ccontr)
        assume "see_caps (m_caps st) p k \<noteq> None"
        then obtain cid a where a: "m_caps st cid = Some a" "slot_of a = (p, k)" "p \<noteq> monitor_pd"
          unfolding not_None_eq see_caps_iff[OF st(6)] by blast
        obtain q j where q: "q < pd_cnt ?s m" "1 \<le> j" "j \<le> slots_C (get_c_pd ?s m q)" "cap_matches cf st q j (get_c_cap ?s m q j) a"
          by (rule op_state_rel_cap_slot[OF st(3) a(1)]) (use a(2,3) in \<open>auto simp: slot_of_def\<close>)
        have "q < 16" using q(1) st(5) by simp
        then have "q = pd" using q(4) a(2) pd_name_eq[OF st(4) _ p16] 2(2) unfolding cap_matches_def slot_of_def by (metis fst_conv)
        moreover have "k = unat j" using q(4) a(2) by (simp add: cap_matches_def slot_of_def)
        ultimately show False using False q(2,3) by (simp add: word_le_nat_alt)
      qed
      then show ?thesis unfolding y c_held_def 2(3) using False by auto
    next
      case True
      let ?k = "of_nat k :: 32 word"
      have uk: "unat ?k = k" and k: "1 \<le> ?k" "?k \<le> ?n"
        using True unat_lt2p[of ?n] by (simp_all add: word_le_nat_alt unat_of_nat)
      let ?cc = "get_c_cap ?s m pd ?k"
      have plat: "plat_caps (c_plat c) pd ?k = (if live_C ?cc \<noteq> 0 then Some (object_C ?cc, rights_C ?cc, badge_C ?cc) else None)"
        using op_state_relD(2)[OF st(3)] 2(1) k unfolding kernel_rel_def Let_def by blast
      note at = cap_in_at[OF st(1,6) p16, where sl = ?k, unfolded uk 2(2)[symmetric]]
      show ?thesis
      proof (cases "live_C ?cc = 0")
        case True
        then have "cap_at (m_caps st) (p, k) = None" using at unfolding cap_in_def by (metis option.exhaust)
        then show ?thesis unfolding y c_held_def 2(3) ac using plat True by simp
      next
        case False
        obtain cid a where a: "m_caps st cid = Some a" "cap_matches cf st pd ?k ?cc a"
          using st(3) 2(1) k False unfolding op_state_rel_def Let_def by blast
        then have "cap_at (m_caps st) (p, k) = Some cid" using at 2(1) k False unfolding cap_in_def by blast
        then show ?thesis unfolding y c_held_def 2(3) ac using plat False a \<open>1 \<le> k \<and> k \<le> unat ?n\<close>
          by (simp add: kcap_of_def cap_matches_def)
      qed
    qed
  qed
qed

lemma c_rel_seen: "c_rel g cf m np no c x \<Longrightarrow> c_seen c p = y_seen (see_run x) p"
proof (erule c_relD)
  fix st assume "see st (c_seen c) = see_run x"
  then have "y_seen (see_run x) = y_seen (see st (c_seen c))" by simp
  then show ?thesis by (simp add: see_def)
qed

lemma c_rel_received: "c_rel g cf m np no c x \<Longrightarrow> c_recv c y = y_recv (see_run x) y"
  unfolding c_rel_def by simp

end
