(*
 * The clean-up code of core.c does what cleanup_one and leave_servers do to the abstract state.
 *)

theory Agentic_C_Cleanup_Refines
  imports Agentic_C_Cleanup
begin

section \<open>Names of domains, objects and servers\<close>

lemma pd_name_eq:
  assumes "op_state_rel cfg m D P s st" "pd < pd_cnt s m" "q < pd_cnt s m"
  shows "c_pd_name cfg pd = c_pd_name cfg q \<longleftrightarrow> pd = q"
proof -
  have "inj_on (c_pd_name cfg) {pd. pd < 16}" using op_state_relD(3)[OF assms(1)] unfolding c_cfg_ok_def by simp
  moreover have "pd < 16" "q < 16" using assms(2,3) op_state_relD(7)[OF assms(1)] by simp_all
  ultimately show ?thesis by (auto dest: inj_onD)
qed

lemma pd_name_monitor:
  assumes "op_state_rel cfg m D P s st" "pd < pd_cnt s m"
  shows "c_pd_name cfg pd \<noteq> monitor_pd"
proof -
  have "pd < 16" using assms(2) op_state_relD(7)[OF assms(1)] by simp
  then show ?thesis using op_state_relD(3)[OF assms(1)] unfolding c_cfg_ok_def by blast
qed

lemma obj_name_eq:
  assumes "op_state_rel cfg m D P s st" "x < obj_cnt s m" "y < obj_cnt s m"
  shows "c_obj_name cfg x = c_obj_name cfg y \<longleftrightarrow> x = y"
proof -
  have "inj_on (c_obj_name cfg) {ob. ob < 32}" using op_state_relD(3)[OF assms(1)] unfolding c_cfg_ok_def by simp
  moreover have "x < 32" "y < 32" using assms(2,3) op_state_relD(8)[OF assms(1)] by simp_all
  ultimately show ?thesis by (auto dest: inj_onD)
qed

lemma server_name_eq:
  assumes rel: "op_state_rel cfg m D P s st" and srv: "srv < pd_cnt s m"
    and w: "w = 0xFFFFFFFF \<or> w < pd_cnt s m"
  shows "to_server (c_pd_name cfg) w = Some (c_pd_name cfg srv) \<longleftrightarrow> w = srv"
proof -
  have "srv < 16" using srv op_state_relD(7)[OF rel] by simp
  then have "srv \<noteq> 0xFFFFFFFF" by auto
  then show ?thesis using w pd_name_eq[OF rel _ srv, of w] unfolding to_server_def by auto
qed

lemma slot_facts:
  assumes "op_state_rel cfg m D P s st" "pd < pd_cnt s m" "sl \<le> slots_C (get_c_pd s m pd)"
  shows "pd < 16" "sl < 65"
proof -
  show "pd < 16" using assms(2) op_state_relD(7)[OF assms(1)] by simp
  have "sl \<le> 64" using assms(3) op_state_rel_slots[OF assms(1,2)] by (rule order_trans)
  then show "sl < 65" by (simp add: word_nat)
qed

lemma unat_inj: "unat a = unat b \<Longrightarrow> a = b" for a b :: "32 word"
  by (rule word_unat_eq_iff[THEN iffD2])

lemma cap_at_slot:
  assumes rel: "op_state_rel cfg m D P s st" and pd: "pd < pd_cnt s m"
    and c: "m_caps st cid = Some c" "c_holder c = c_pd_name cfg pd" and sl: "c_slot c = unat sl"
  shows "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)" "live_C (get_c_cap s m pd sl) \<noteq> 0"
    "cap_matches cfg st pd sl (get_c_cap s m pd sl) c"
proof -
  have "c_holder c \<noteq> monitor_pd" using pd_name_monitor[OF rel pd] c(2) by simp
  then obtain q k where q: "q < pd_cnt s m" "1 \<le> k" "k \<le> slots_C (get_c_pd s m q)"
    "live_C (get_c_cap s m q k) \<noteq> 0" "cap_matches cfg st q k (get_c_cap s m q k) c"
    using op_state_rel_cap_slot[OF rel c(1)] by blast
  have "q = pd" using q(5) c(2) pd_name_eq[OF rel q(1) pd] unfolding cap_matches_def by simp
  moreover have "k = sl" by (rule unat_inj) (use q(5) sl in \<open>simp add: cap_matches_def\<close>)
  ultimately show "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)" "live_C (get_c_cap s m pd sl) \<noteq> 0"
    "cap_matches cfg st pd sl (get_c_cap s m pd sl) c" using q by simp_all
qed

section \<open>The rights that a domain's grants give it together\<close>

lemma c_memory_rights_upto_zero:
  "c_memory_rights_upto s m pd ob n = 0 \<longleftrightarrow>
    (\<forall>k < n. live_C (get_c_cap s m pd (of_nat (Suc k))) \<noteq> 0 \<and>
      object_C (get_c_cap s m pd (of_nat (Suc k))) = ob \<longrightarrow>
      rights_C (get_c_cap s m pd (of_nat (Suc k))) AND MASK_RW = 0)"
proof (induction n)
  case (Suc n)
  have orz: "a OR b = 0 \<longleftrightarrow> a = 0 \<and> b = 0" for a b :: "32 word" by (rule word_or_zero)
  show ?case unfolding c_memory_rights_upto.simps Let_def less_Suc_eq
    using Suc.IH by (auto simp only: orz split: if_split_asm if_split)
qed simp

lemma slot_index:
  fixes sl :: "32 word"
  assumes "1 \<le> sl"
  shows "of_nat (Suc (unat sl - 1)) = sl" "unat sl - 1 < unat n \<longleftrightarrow> sl \<le> n"
proof -
  have "1 \<le> unat sl" using assms by (simp add: word_le_nat_alt)
  then have "Suc (unat sl - 1) = unat sl" by simp
  then show "of_nat (Suc (unat sl - 1)) = sl" by (simp only: word_unat.Rep_inverse)
  show "unat sl - 1 < unat n \<longleftrightarrow> sl \<le> n" using \<open>1 \<le> unat sl\<close> by (auto simp add: word_le_nat_alt)
qed

lemma index_slot:
  fixes n :: "32 word"
  assumes "k < unat n"
  shows "unat (of_nat (Suc k) :: 32 word) = Suc k" "1 \<le> (of_nat (Suc k) :: 32 word)"
    "(of_nat (Suc k) :: 32 word) \<le> n"
proof -
  have "Suc k < 2 ^ LENGTH(32)" using assms unat_lt2p[of n] by simp
  then show u: "unat (of_nat (Suc k) :: 32 word) = Suc k" by (rule unat_of_nat_len)
  show "1 \<le> (of_nat (Suc k) :: 32 word)" "(of_nat (Suc k) :: 32 word) \<le> n"
    unfolding word_le_nat_alt u using assms by simp_all
qed

lemma memory_rights_has_rw:
  assumes rel: "op_state_rel cfg m D P s st" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
  shows "c_memory_rights s m pd ob \<noteq> 0 \<longleftrightarrow> has_rw_cap st (c_pd_name cfg pd) (c_obj_name cfg ob)"
proof
  let ?n = "slots_C (get_c_pd s m pd)"
  note rw = has_rw_cap_iff[OF caps_namedD(2)[OF op_state_relD(4)[OF rel]]]
  assume "c_memory_rights s m pd ob \<noteq> 0"
  then obtain k where k: "k < unat ?n" "live_C (get_c_cap s m pd (of_nat (Suc k))) \<noteq> 0"
      "object_C (get_c_cap s m pd (of_nat (Suc k))) = ob"
      "rights_C (get_c_cap s m pd (of_nat (Suc k))) AND MASK_RW \<noteq> 0"
    unfolding c_memory_rights_def c_memory_rights_upto_zero by blast
  obtain cid ac where "m_caps st cid = Some ac"
      "cap_matches cfg st pd (of_nat (Suc k)) (get_c_cap s m pd (of_nat (Suc k))) ac"
    using op_state_rel_capD(5)[OF rel pd index_slot(2,3)[OF k(1)]] k(2) by blast
  then show "has_rw_cap st (c_pd_name cfg pd) (c_obj_name cfg ob)"
    unfolding rw using k(3,4) bits_to_rights_rw_iff unfolding cap_matches_def by metis
next
  let ?n = "slots_C (get_c_pd s m pd)"
  note rw = has_rw_cap_iff[OF caps_namedD(2)[OF op_state_relD(4)[OF rel]]]
  assume "has_rw_cap st (c_pd_name cfg pd) (c_obj_name cfg ob)"
  then obtain cid c where c: "m_caps st cid = Some c" "c_holder c = c_pd_name cfg pd"
      "c_obj c = c_obj_name cfg ob" "Read \<in> c_rights c \<or> Write \<in> c_rights c" unfolding rw by blast
  have "c_holder c \<noteq> monitor_pd" using pd_name_monitor[OF rel pd] c(2) by simp
  then obtain q sl where q: "q < pd_cnt s m" "cap_matches cfg st q sl (get_c_cap s m q sl) c"
    using op_state_rel_cap_slot[OF rel c(1)] by blast
  have "c_slot c = unat sl" using q(2) unfolding cap_matches_def by simp
  note at = cap_at_slot[OF rel pd c(1,2) this]
  let ?cc = "get_c_cap s m pd sl"
  have o: "object_C ?cc < obj_cnt s m" using op_state_rel_capD(1)[OF rel pd at(1,2)] .
  have "c_obj_name cfg ob = c_obj_name cfg (object_C ?cc)" using at(4) c(3) unfolding cap_matches_def by simp
  then have x: "object_C ?cc = ob" by (rule obj_name_eq[OF rel o ob, THEN iffD1, OF sym])
  have "rights_C ?cc AND MASK_RW \<noteq> 0"
    unfolding bits_to_rights_rw_iff using at(4) c(4) unfolding cap_matches_def by simp
  moreover have "unat sl - 1 < unat ?n" using slot_index(2)[OF at(1)] at(2) by blast
  ultimately show "c_memory_rights s m pd ob \<noteq> 0"
    unfolding c_memory_rights_def c_memory_rights_upto_zero
    using at(3) x slot_index(1)[OF at(1)] by metis
qed

lemma c_memory_rights_upto_cong:
  assumes "\<And>k. k < n \<Longrightarrow>
      (let ct = get_c_cap t m pd (of_nat (Suc k)); cs = get_c_cap s m pd (of_nat (Suc k)) in
       (live_C ct \<noteq> 0 \<and> object_C ct = ob \<longleftrightarrow> live_C cs \<noteq> 0 \<and> object_C cs = ob) \<and>
       (live_C cs \<noteq> 0 \<and> object_C cs = ob \<longrightarrow> rights_C ct AND MASK_RW = rights_C cs AND MASK_RW))"
  shows "c_memory_rights_upto t m pd ob n = c_memory_rights_upto s m pd ob n"
  using assms
proof (induction n)
  case (Suc n)
  have "c_memory_rights_upto t m pd ob n = c_memory_rights_upto s m pd ob n"
    by (rule Suc.IH) (use Suc.prems in simp)
  then show ?case using Suc.prems[of n] unfolding c_memory_rights_upto.simps Let_def
    by (simp del: of_nat_Suc)
qed simp

lemma c_memory_rights_cong:
  assumes "heap_agentic_cap_C t = heap_agentic_cap_C s"
    and "slots_C (get_c_pd t m pd) = slots_C (get_c_pd s m pd)"
  shows "c_memory_rights t m pd ob = c_memory_rights s m pd ob"
  unfolding c_memory_rights_def assms(2)
  by (rule c_memory_rights_upto_cong) (simp only: assms(1) Let_def simp_thms)

section \<open>Changing one object\<close>

text \<open>The relation still holds after a change to one object and to what the kernel maps.\<close>

lemma op_state_rel_object:
  assumes rel: "op_state_rel cfg m D P s st" and ob: "ob < obj_cnt s m"
    and mon: "mon_valid t m" "pd_cnt t m = pd_cnt s m" "obj_cnt t m = obj_cnt s m"
    and pds: "\<And>pd. slots_C (get_c_pd t m pd) = slots_C (get_c_pd s m pd)"
      "\<And>pd. taint_C (get_c_pd t m pd) = taint_C (get_c_pd s m pd)"
      "\<And>pd. suspensions_C (get_c_pd t m pd) = suspensions_C (get_c_pd s m pd)"
      "\<And>pd. failed_C (get_c_pd t m pd) = failed_C (get_c_pd s m pd)"
    and caps: "heap_agentic_cap_C t = heap_agentic_cap_C s"
    and others: "\<And>x. x < 32 \<Longrightarrow> x \<noteq> ob \<Longrightarrow> get_c_obj t m x = get_c_obj s m x"
    and kind: "kind_C (get_c_obj t m ob) = kind_C (get_c_obj s m ob)"
    and running: "plat_running (phantom_machine_state_'' t) = plat_running (phantom_machine_state_'' s)"
    and plat: "\<And>x. x \<noteq> ob \<Longrightarrow> plat_contents (phantom_machine_state_'' t) x = plat_contents (phantom_machine_state_'' s) x"
      "\<And>x. x \<noteq> ob \<Longrightarrow> plat_queue (phantom_machine_state_'' t) x = plat_queue (phantom_machine_state_'' s) x"
      "\<And>x. x \<noteq> ob \<Longrightarrow> plat_inflight (phantom_machine_state_'' t) x = plat_inflight (phantom_machine_state_'' s) x"
    and kernel: "kernel_rel P' m t"
    and obj: "obj_rel cfg (phantom_machine_state_'' t) (pd_cnt s m) ob (get_c_obj t m ob) ao"
  shows "op_state_rel cfg m D P' t (st\<lparr>m_objects := (m_objects st)(c_obj_name cfg ob \<mapsto> ao)\<rparr>)"
proof -
  let ?st = "st\<lparr>m_objects := (m_objects st)(c_obj_name cfg ob \<mapsto> ao)\<rparr>"
  note r = op_state_relD[OF rel]
  have names: "caps_named ?st" "badge_owner ?st" "slot_order ?st"
    using r(4-6) names_cong[where t="?st" and s=st] by simp_all
  have kinds: "kind_C (get_c_obj t m x) = kind_C (get_c_obj s m x)" if "x < obj_cnt s m" for x
    using others[of x] kind that r(8) by (cases "x = ob") auto
  have matches: "cap_matches cfg ?st = cap_matches cfg st"
    by (intro ext) (simp add: cap_matches_def)
  show ?thesis
    unfolding op_state_rel_def mon(2,3) pds caps matches
  proof (intro conjI)
    show "mon_valid t m" "kernel_rel P' m t" "c_cfg_ok cfg" by (fact mon(1) kernel r(3))+
    show "caps_named ?st" "badge_owner ?st" "slot_order ?st" by (fact names)+
    show "pd_cnt s m \<le> 16" "obj_cnt s m \<le> 32" by (fact r(7,8))+
    show "dom (m_pds ?st) = insert monitor_pd (c_pd_name cfg ` {pd. pd < pd_cnt s m})" using r(9) by simp
    show "dom (m_objects ?st) = c_obj_name cfg ` {ob. ob < obj_cnt s m}" using r(10) ob by auto
    show "\<forall>pd < pd_cnt s m. \<exists>ap. m_pds ?st (c_pd_name cfg pd) = Some ap \<and>
        pd_rel cfg (phantom_machine_state_'' t) (pd \<in> D) pd (get_c_pd t m pd) ap"
    proof (intro allI impI)
      fix pd assume "pd < pd_cnt s m"
      then obtain ap where "m_pds st (c_pd_name cfg pd) = Some ap"
        "pd_rel cfg (phantom_machine_state_'' s) (pd \<in> D) pd (get_c_pd s m pd) ap" by (rule op_state_rel_pd[OF rel])
      then show "\<exists>ap. m_pds ?st (c_pd_name cfg pd) = Some ap \<and>
          pd_rel cfg (phantom_machine_state_'' t) (pd \<in> D) pd (get_c_pd t m pd) ap"
        by (intro exI[of _ ap]) (simp add: pd_rel_def pds running)
    qed
    show "\<forall>x < obj_cnt s m. \<exists>ao. m_objects ?st (c_obj_name cfg x) = Some ao \<and>
        obj_rel cfg (phantom_machine_state_'' t) (pd_cnt s m) x (get_c_obj t m x) ao"
    proof (intro allI impI)
      fix x assume x: "x < obj_cnt s m"
      show "\<exists>ao. m_objects ?st (c_obj_name cfg x) = Some ao \<and>
          obj_rel cfg (phantom_machine_state_'' t) (pd_cnt s m) x (get_c_obj t m x) ao"
      proof (cases "x = ob")
        case True
        then show ?thesis using obj by simp
      next
        case False
        obtain ax where ax: "m_objects st (c_obj_name cfg x) = Some ax"
          "obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) x (get_c_obj s m x) ax"
          by (rule op_state_rel_obj[OF rel x])
        have x32: "x < 32" using x r(8) by simp
        have "obj_rel cfg (phantom_machine_state_'' t) (pd_cnt s m) x (get_c_obj t m x) ax"
          using ax(2) unfolding obj_rel_def others[OF x32 False] plat[OF False] .
        then show ?thesis using ax(1) obj_name_eq[OF rel x ob] False by simp
      qed
    qed
    show "\<forall>pd < pd_cnt s m. \<forall>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<longrightarrow>
      (let cc = get_c_cap s m pd sl in
       object_C cc < obj_cnt s m \<and> valid_rights_word (rights_C cc) \<and> valid_rights_word (issued_C cc) \<and>
       badge_C cc \<le> 255 \<and>
       (live_C cc \<noteq> 0 \<longrightarrow>
         ((badge_C cc = 0) \<longleftrightarrow> to_kind (kind_C (get_c_obj t m (object_C cc))) \<in> {Buffer, Store}) \<and>
         (\<exists>cid ac. m_caps ?st cid = Some ac \<and> cap_matches cfg st pd sl cc ac)))"
    proof (intro allI impI, elim conjE)
      fix pd sl assume a: "pd < pd_cnt s m" "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)"
      note c = op_state_rel_capD[OF rel a]
      show "let cc = get_c_cap s m pd sl in
         object_C cc < obj_cnt s m \<and> valid_rights_word (rights_C cc) \<and> valid_rights_word (issued_C cc) \<and>
         badge_C cc \<le> 255 \<and>
         (live_C cc \<noteq> 0 \<longrightarrow>
           ((badge_C cc = 0) \<longleftrightarrow> to_kind (kind_C (get_c_obj t m (object_C cc))) \<in> {Buffer, Store}) \<and>
           (\<exists>cid ac. m_caps ?st cid = Some ac \<and> cap_matches cfg st pd sl cc ac))"
        unfolding Let_def kinds[OF c(1)] using c by simp
    qed
    show "\<forall>cid ac. m_caps ?st cid = Some ac \<and> c_holder ac \<noteq> monitor_pd \<longrightarrow>
      (\<exists>pd < pd_cnt s m. \<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<and>
        live_C (get_c_cap s m pd sl) \<noteq> 0 \<and> cap_matches cfg st pd sl (get_c_cap s m pd sl) ac)"
    proof (intro allI impI, elim conjE)
      fix cid ac assume "m_caps ?st cid = Some ac" and h: "c_holder ac \<noteq> monitor_pd"
      then have "m_caps st cid = Some ac" by simp
      from op_state_rel_cap_slot[OF rel this h]
      show "\<exists>pd < pd_cnt s m. \<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<and>
        live_C (get_c_cap s m pd sl) \<noteq> 0 \<and> cap_matches cfg st pd sl (get_c_cap s m pd sl) ac" by blast
    qed
  qed
qed

text \<open>A mapping still to be settled matters only for a buffer.\<close>

lemma op_state_rel_settled:
  assumes rel: "op_state_rel cfg m D P s st"
    and "(pd, ob) \<in> P \<Longrightarrow> ob < obj_cnt s m \<Longrightarrow> to_kind (kind_C (get_c_obj s m ob)) \<noteq> Buffer"
  shows "op_state_rel cfg m D (P - {(pd, ob)}) s st"
proof -
  have "kernel_rel (P - {(pd, ob)}) m s"
    using op_state_relD(2)[OF rel] assms(2) unfolding kernel_rel_def Let_def by blast
  then show ?thesis using rel unfolding op_state_rel_def by blast
qed

section \<open>Clean-up at a tool server\<close>

lemma c_clean_up_endpoint_plat:
  fixes ob badge removed kept :: "32 word"
  defines "abort \<equiv> removed AND 4 \<noteq> 0" and "drain \<equiv> removed AND 2 \<noteq> 0 \<or> (removed AND 4 \<noteq> 0 \<and> kept AND 2 = 0)"
  shows "plat_running (phantom_machine_state_'' (c_clean_up_endpoint ob badge removed kept s)) =
      plat_running (phantom_machine_state_'' s)"
    and "plat_contents (phantom_machine_state_'' (c_clean_up_endpoint ob badge removed kept s)) =
      plat_contents (phantom_machine_state_'' s)"
    and "plat_access (phantom_machine_state_'' (c_clean_up_endpoint ob badge removed kept s)) =
      plat_access (phantom_machine_state_'' s)"
    and "plat_caps (phantom_machine_state_'' (c_clean_up_endpoint ob badge removed kept s)) =
      plat_caps (phantom_machine_state_'' s)"
    and "plat_queue (phantom_machine_state_'' (c_clean_up_endpoint ob badge removed kept s)) x =
      (if x = ob \<and> drain then filter (\<lambda>(b', _, _). b' \<noteq> unat badge) (plat_queue (phantom_machine_state_'' s) x)
       else plat_queue (phantom_machine_state_'' s) x)"
    and "plat_inflight (phantom_machine_state_'' (c_clean_up_endpoint ob badge removed kept s)) x =
      (if x = ob \<and> abort then filter (\<lambda>(b', _, _). b' \<noteq> unat badge) (plat_inflight (phantom_machine_state_'' s) x)
       else plat_inflight (phantom_machine_state_'' s) x)"
  by (simp_all add: c_clean_up_endpoint_def plat_do_ask_server_def Let_def abort_def drain_def)

lemma clean_up_endpoint_refines:
  assumes rel: "op_state_rel cfg m D P s st" and ob: "ob < obj_cnt s m"
    and kind: "to_kind (kind_C (get_c_obj s m ob)) \<notin> {Buffer, Store}"
    and v: "c_obj v = c_obj_name cfg ob" "c_badge v = Some (unat badge)"
    and gone: "\<And>r. r \<in> bits_to_rights removed \<Longrightarrow> r = Write \<or> r = Call \<Longrightarrow>
      \<not> has_badge_right st (c_obj v) (unat badge) r"
    and empty: "\<And>ao. m_objects st (c_obj v) = Some ao \<Longrightarrow> Call \<in> bits_to_rights removed \<Longrightarrow>
      Write \<notin> bits_to_rights removed \<Longrightarrow> Write \<notin> bits_to_rights kept \<Longrightarrow> unat badge \<notin> fst ` set (o_queue ao)"
  shows "op_state_rel cfg m D P (c_clean_up_endpoint ob badge removed kept s)
    (cleanup_one v (bits_to_rights removed) st)"
proof -
  let ?t = "c_clean_up_endpoint ob badge removed kept s" and ?R = "bits_to_rights removed"
  obtain ao where ao: "m_objects st (c_obj_name cfg ob) = Some ao"
    "obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) ob (get_c_obj s m ob) ao"
    by (rule op_state_rel_obj[OF rel ob])
  let ?ao = "ao\<lparr>
      o_queue := if Write \<in> ?R then filter (\<lambda>(b', _, _). b' \<noteq> unat badge) (o_queue ao) else o_queue ao,
      o_inflight := if Call \<in> ?R then filter (\<lambda>(b', _, _). b' \<noteq> unat badge) (o_inflight ao) else o_inflight ao\<rparr>"
  have okind: "o_kind ao \<notin> {Buffer, Store}" using ao(2) kind unfolding obj_rel_def by simp
  have eq: "cleanup_one v ?R st = st\<lparr>m_objects := (m_objects st)(c_obj_name cfg ob \<mapsto> ?ao)\<rparr>"
    using cleanup_one_endpoint[of st v ao "unat badge" ?R] ao(1) okind v gone by simp
  have unused: "filter (\<lambda>(b', _, _). b' \<noteq> unat badge) (o_queue ao) = o_queue ao"
    if "Call \<in> ?R" "Write \<notin> ?R" "Write \<notin> bits_to_rights kept"
    using empty[of ao] that ao(1) v(1) by (intro filter_True) force
  have q: "o_queue ao = plat_queue (phantom_machine_state_'' s) ob"
    "o_inflight ao = plat_inflight (phantom_machine_state_'' s) ob" using ao(2) unfolding obj_rel_def by simp_all
  have q': "o_queue ?ao = plat_queue (phantom_machine_state_'' ?t) ob"
    using unused unfolding c_clean_up_endpoint_plat q by auto
  have i': "o_inflight ?ao = plat_inflight (phantom_machine_state_'' ?t) ob"
    unfolding c_clean_up_endpoint_plat q by auto
  have kernel: "kernel_rel P m ?t"
    using op_state_relD(2)[OF rel]
    by (simp add: kernel_rel_def Let_def c_clean_up_endpoint_plat c_memory_rights_cong[of ?t s])
  have obj: "obj_rel cfg (phantom_machine_state_'' ?t) (pd_cnt s m) ob (get_c_obj ?t m ob) ?ao"
    using ao(2) q' i' unfolding obj_rel_def by (simp add: c_clean_up_endpoint_plat(2))
  show ?thesis
    unfolding eq
    by (rule op_state_rel_object[OF rel ob _ _ _ _ _ _ _ _ _ _ _ _ _ _ kernel obj])
      (use op_state_relD(1)[OF rel] in \<open>simp_all add: c_clean_up_endpoint_plat\<close>)
qed

section \<open>Changing the rights of one capability\<close>

lemma cap_heap_upd_const:
  "heap_agentic_cap_C_update (\<lambda>h. h(p := f (h p))) s =
   heap_agentic_cap_C_update (\<lambda>h. h(p := f (heap_agentic_cap_C s p))) s"
  by (cases s) simp

text \<open>
  This is what \<open>cut_off\<close> and \<open>narrow\<close> do before clean-up. A buffer's mapping has to be settled
  afterwards if the domain lost \<open>read\<close> or \<open>write\<close>.
\<close>

lemma set_rights_refines:
  fixes sl pd :: "32 word"
  assumes rel: "op_state_rel cfg m D P s st" and pd: "pd < pd_cnt s m"
    and sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)" and live: "live_C (get_c_cap s m pd sl) \<noteq> 0"
    and ac: "m_caps st cid = Some ac" "cap_matches cfg st pd sl (get_c_cap s m pd sl) ac"
    and cc': "live_C cc' = live_C (get_c_cap s m pd sl)" "object_C cc' = object_C (get_c_cap s m pd sl)"
      "badge_C cc' = badge_C (get_c_cap s m pd sl)" "valid_rights_word (rights_C cc')" "valid_rights_word (issued_C cc')"
    and ac': "names_eq ac ac'" "c_rights ac' = bits_to_rights (rights_C cc')" "c_issued ac' = bits_to_rights (issued_C cc')"
    and P': "P' = (if to_kind (kind_C (get_c_obj s m (object_C cc'))) = Buffer \<and>
        rights_C cc' AND MASK_RW \<noteq> rights_C (get_c_cap s m pd sl) AND MASK_RW
      then insert (pd, object_C cc') P else P)"
  shows "op_state_rel cfg m D P'
    (heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := cc'))
      (s\<lparr>phantom_machine_state_'' := plat_do_set_rights pd sl (rights_C cc') (phantom_machine_state_'' s)\<rparr>))
    (st\<lparr>m_caps := (m_caps st)(cid \<mapsto> ac')\<rparr>)"
    (is "op_state_rel cfg m D P' ?t ?st")
proof -
  let ?cc = "get_c_cap s m pd sl"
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
    by (simp_all add: plat_do_set_rights_def plat_set_cap_def)
  have pcaps: "plat_caps (phantom_machine_state_'' ?t) q k =
      (if q = pd \<and> k = sl then map_option (\<lambda>(x, _, bd). (x, rights_C cc', bd)) (plat_caps (phantom_machine_state_'' s) pd sl)
       else plat_caps (phantom_machine_state_'' s) q k)" for q k
    by (simp add: plat_do_set_rights_def plat_set_cap_def)
  have slot: "get_c_cap ?t m q k = (if q = pd \<and> k = sl then cc' else get_c_cap s m q k)"
    if "q < pd_cnt s m" "k \<le> slots_C (get_c_pd s m q)" for q k
    using cap_ptr_eq_iff[OF slot_facts(1)[OF rel that] b(1) slot_facts(2)[OF rel that] b(2), of m] by simp
  have rights: "c_memory_rights ?t m q x = c_memory_rights s m q x"
    if q: "q < pd_cnt s m" and same: "\<not> (q = pd \<and> x = object_C cc' \<and>
        rights_C cc' AND MASK_RW \<noteq> rights_C ?cc AND MASK_RW)" for q x
    unfolding c_memory_rights_def heaps
  proof (rule c_memory_rights_upto_cong)
    fix k assume "k < unat (slots_C (get_c_pd s m q))"
    note s1 = slot[OF q index_slot(3)[OF this]]
    show "let ct = get_c_cap ?t m q (of_nat (Suc k)); cs = get_c_cap s m q (of_nat (Suc k)) in
       (live_C ct \<noteq> 0 \<and> object_C ct = x \<longleftrightarrow> live_C cs \<noteq> 0 \<and> object_C cs = x) \<and>
       (live_C cs \<noteq> 0 \<and> object_C cs = x \<longrightarrow> rights_C ct AND MASK_RW = rights_C cs AND MASK_RW)"
      unfolding Let_def s1 using same cc'(1,2) by (cases "q = pd \<and> of_nat (Suc k) = sl") (auto simp del: of_nat_Suc)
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
      then have e: "q = pd" "k = sl" by simp_all
      show ?thesis unfolding slot[OF q(1,3)] pcaps using old live cc'(1-3) unfolding e by (simp add: Let_def)
    next
      case False
      then show ?thesis unfolding slot[OF q(1,3)] pcaps if_not_P[OF False] using old by (simp add: Let_def)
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
    moreover have "\<not> (q = pd \<and> x = object_C cc' \<and> rights_C cc' AND MASK_RW \<noteq> rights_C ?cc AND MASK_RW)"
    proof
      assume a: "q = pd \<and> x = object_C cc' \<and> rights_C cc' AND MASK_RW \<noteq> rights_C ?cc AND MASK_RW"
      then have e: "q = pd" "x = object_C cc'" by simp_all
      have "P' = insert (pd, object_C cc') P" unfolding P' using x(3) a unfolding e by simp
      then show False using x(5) unfolding e by blast
    qed
    ultimately show ?case using rights[OF x(2)] by simp
  qed
  have kept: "\<exists>c. m_caps st i = Some c \<and> names_eq c c'" if "m_caps ?st i = Some c'" for i c'
    using that ac(1) ac'(1) by (cases "i = cid") (auto simp: names_eq_def)
  have names: "caps_named ?st" "badge_owner ?st" "slot_order ?st"
    using names_kept[where st=st and st'="?st", OF kept] r(4-6) by simp_all
  have matches: "cap_matches cfg ?st = cap_matches cfg st" by (intro ext) (simp add: cap_matches_def)
  have new: "cap_matches cfg st pd sl cc' ac'"
    using ac(2) cc'(2,3) ac'(2,3) unfolding cap_matches_def names_eqD[OF ac'(1), symmetric] by simp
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
        have "m_caps ?st cid = Some ac'" by simp
        then have ex: "\<exists>i ac. m_caps ?st i = Some ac \<and> cap_matches cfg st pd sl cc' ac" using new by blast
        have s1: "get_c_cap ?t m q k = cc'" using slot[OF a(1,3)] True by simp
        show ?thesis unfolding s1 Let_def using True c cc' ex by simp
      next
        case False
        have ex: "\<exists>i ac. m_caps ?st i = Some ac \<and> cap_matches cfg st q k (get_c_cap s m q k) ac"
          if "live_C (get_c_cap s m q k) \<noteq> 0"
        proof -
          obtain i d where d: "m_caps st i = Some d" "cap_matches cfg st q k (get_c_cap s m q k) d"
            using c(5) \<open>live_C (get_c_cap s m q k) \<noteq> 0\<close> by blast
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
      show "\<exists>q < pd_cnt s m. \<exists>k. 1 \<le> k \<and> k \<le> slots_C (get_c_pd s m q) \<and>
        live_C (get_c_cap ?t m q k) \<noteq> 0 \<and> cap_matches cfg st q k (get_c_cap ?t m q k) d"
      proof (cases "i = cid")
        case True
        then have "d = ac'" using d by simp
        moreover have "get_c_cap ?t m pd sl = cc'" by simp
        ultimately show ?thesis using pd sl live cc'(1) new by (metis (no_types, lifting))
      next
        case False
        then have d0: "m_caps st i = Some d" using d by simp
        obtain q k where q: "q < pd_cnt s m" "1 \<le> k" "k \<le> slots_C (get_c_pd s m q)"
          "live_C (get_c_cap s m q k) \<noteq> 0" "cap_matches cfg st q k (get_c_cap s m q k) d"
          using op_state_rel_cap_slot[OF rel d0 h] by blast
        have ne: "\<not> (q = pd \<and> k = sl)" using only[OF d0] q(5) False by blast
        have "get_c_cap ?t m q k = get_c_cap s m q k" by (rule trans[OF slot[OF q(1,3)] if_not_P[OF ne]])
        then show ?thesis using q by (metis (no_types, lifting))
      qed
    qed
  qed
qed

section \<open>Cutting one endpoint is \<open>cut_cap\<close>\<close>

lemma bits_to_rights_wc: "bits_to_rights (w AND MASK_WC) = bits_to_rights w \<inter> {Write, Call}"
  "bits_to_rights (w AND NOT MASK_WC) = bits_to_rights w - {Write, Call}"
proof -
  have "bits_to_rights MASK_WC = {Write, Call}" by (auto simp: bits_to_rights_def)
  then show "bits_to_rights (w AND MASK_WC) = bits_to_rights w \<inter> {Write, Call}"
    and "bits_to_rights (w AND NOT MASK_WC) = bits_to_rights w - {Write, Call}"
    by (simp only: bits_to_rights_inter, simp only: bits_to_rights_diff)
qed

lemma cut_endpoint_refines:
  assumes rel: "op_state_rel cfg m D P s st" and pd: "pd < pd_cnt s m"
    and sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)" and live: "live_C (get_c_cap s m pd sl) \<noteq> 0"
    and ac: "m_caps st cid = Some ac" "cap_matches cfg st pd sl (get_c_cap s m pd sl) ac"
    and kind: "to_kind (kind_C (get_c_obj s m (object_C (get_c_cap s m pd sl)))) \<notin> {Buffer, Store}"
    and queue: "queue_has_write st"
  shows "op_state_rel cfg m D P (c_cut_endpoint m pd sl s) (cut_cap ac st)"
proof -
  let ?cc = "get_c_cap s m pd sl"
  let ?kept = "rights_C ?cc AND NOT MASK_WC" and ?removed = "rights_C ?cc AND MASK_WC"
  let ?cc' = "rights_C_update (\<lambda>_. ?kept) ?cc"
  let ?s1 = "heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := ?cc'))
      (s\<lparr>phantom_machine_state_'' := plat_do_set_rights pd sl ?kept (phantom_machine_state_'' s)\<rparr>)"
  let ?st1 = "st\<lparr>m_caps := (m_caps st)(cid \<mapsto> cut_one ac)\<rparr>"
  note c = op_state_rel_capD[OF rel pd sl]
  have id: "c_id ac = cid" using caps_namedD(1)[OF op_state_relD(4)[OF rel] ac(1)] .
  have rights: "c_rights ac = bits_to_rights (rights_C ?cc)" and obj: "c_obj ac = c_obj_name cfg (object_C ?cc)"
    and badge: "c_badge ac = Some (unat (badge_C ?cc))" and holder: "c_holder ac \<noteq> monitor_pd"
    using ac(2) c(5) live kind pd_name_monitor[OF rel pd] unfolding cap_matches_def by simp_all
  have "op_state_rel cfg m D P
      (heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := ?cc'))
        (s\<lparr>phantom_machine_state_'' := plat_do_set_rights pd sl (rights_C ?cc') (phantom_machine_state_'' s)\<rparr>)) ?st1"
  proof (rule set_rights_refines[OF rel pd sl live ac])
    show "names_eq ac (cut_one ac)" by (simp add: names_eq_def)
    have new: "rights_C ?cc' = ?kept" "c_rights (cut_one ac) = c_rights ac - {Write, Call}" by simp_all
    show "c_rights (cut_one ac) = bits_to_rights (rights_C ?cc')" unfolding new rights bits_to_rights_wc ..
    show "c_issued (cut_one ac) = bits_to_rights (issued_C ?cc')" using ac(2) by (simp add: cap_matches_def)
    show "P = (if to_kind (kind_C (get_c_obj s m (object_C ?cc'))) = Buffer \<and>
        rights_C ?cc' AND MASK_RW \<noteq> rights_C ?cc AND MASK_RW then insert (pd, object_C ?cc') P else P)"
      using kind by simp
  qed (use c in simp_all)
  then have rel1: "op_state_rel cfg m D P ?s1 ?st1" by simp
  have loss: "one_loss st ?st1 cid ac (c_rights ac \<inter> {Write, Call})"
    unfolding one_loss_def using ac(1) holder by (auto simp: names_eq_def)
  note named = op_state_relD(4)[OF rel] and owner = op_state_relD(5)[OF rel]
  have R: "bits_to_rights ?removed = c_rights ac \<inter> {Write, Call}" by (simp only: rights bits_to_rights_wc)
  have K: "bits_to_rights ?kept = c_rights ac - {Write, Call}" by (simp only: rights bits_to_rights_wc)
  have "op_state_rel cfg m D P (c_clean_up_endpoint (object_C ?cc) (badge_C ?cc) ?removed ?kept ?s1)
      (cleanup_one (cut_one ac) (bits_to_rights ?removed) ?st1)"
  proof (rule clean_up_endpoint_refines[OF rel1])
    show "\<not> has_badge_right ?st1 (c_obj (cut_one ac)) (unat (badge_C ?cc)) r"
      if "r \<in> bits_to_rights ?removed" for r
      using one_loss_gone[OF loss named owner badge] that unfolding R by simp
    show "unat (badge_C ?cc) \<notin> fst ` set (o_queue ao)"
      if "m_objects ?st1 (c_obj (cut_one ac)) = Some ao" "Write \<notin> bits_to_rights ?removed" for ao
      using one_loss_no_messages[OF loss named owner queue badge] that unfolding R by simp
  qed (use c(1) kind obj badge in simp_all)
  moreover have "cut_cap ac st = cleanup_one (cut_one ac) (bits_to_rights ?removed) ?st1"
    unfolding cut_cap_def Let_def id R cut_one_def ..
  moreover have "c_cut_endpoint m pd sl s = c_clean_up_endpoint (object_C ?cc) (badge_C ?cc) ?removed ?kept ?s1"
    unfolding c_cut_endpoint_def Let_def
    by (subst cap_heap_upd_const) simp
  ultimately show ?thesis by simp
qed

section \<open>The loop over a domain's endpoints\<close>

lemma endpoint_of_cut_set [simp]: "endpoint_of (cut_set H st) pd srv = endpoint_of st pd srv"
  by (intro ext) (auto simp: endpoint_of_def cut_set_def)

lemma endpoint_of_iff:
  assumes rel: "op_state_rel cfg m D P s st" and pd: "pd < pd_cnt s m" and srv: "srv < pd_cnt s m"
    and x: "object_C cc < obj_cnt s m" and c: "cap_matches cfg st pd sl cc c"
  shows "endpoint_of st (c_pd_name cfg pd) (c_pd_name cfg srv) c \<longleftrightarrow>
    to_kind (kind_C (get_c_obj s m (object_C cc))) \<notin> {Buffer, Store} \<and>
    server_C (get_c_obj s m (object_C cc)) = srv"
proof -
  obtain ao where ao: "m_objects st (c_obj_name cfg (object_C cc)) = Some ao"
    "obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) (object_C cc) (get_c_obj s m (object_C cc)) ao"
    by (rule op_state_rel_obj[OF rel x])
  have "o_server ao = Some (c_pd_name cfg srv) \<longleftrightarrow> server_C (get_c_obj s m (object_C cc)) = srv"
    using server_name_eq[OF rel srv] ao(2) unfolding obj_rel_def by simp
  moreover have "o_kind ao = to_kind (kind_C (get_c_obj s m (object_C cc)))" using ao(2) unfolding obj_rel_def by simp
  ultimately show ?thesis using c ao(1) unfolding endpoint_of_def cap_matches_def by simp
qed

lemma cut_endpoints_refines:
  assumes rel: "op_state_rel cfg m D P s st" and pd: "pd < pd_cnt s m" and srv: "srv < pd_cnt s m"
    and queue: "queue_has_write st"
  shows "n \<le> unat (slots_C (get_c_pd s m pd)) \<Longrightarrow>
    op_state_rel cfg m D P (c_cut_endpoints m pd srv n s)
      (cut_set (endpoints_upto st (c_pd_name cfg pd) (c_pd_name cfg srv) n) st)"
proof (induction n)
  case 0
  have "c_slot c \<noteq> 0" if c: "m_caps st cid = Some c" "c_holder c = c_pd_name cfg pd" for cid c
  proof
    assume "c_slot c = 0"
    then have "c_slot c = unat (0 :: 32 word)" by simp
    from cap_at_slot(1)[OF rel pd c this] show False by simp
  qed
  then have "endpoints_upto st (c_pd_name cfg pd) (c_pd_name cfg srv) 0 = {}"
    unfolding endpoints_upto_def endpoint_of_def by auto
  then show ?case using rel by simp
next
  case (Suc n)
  let ?pn = "c_pd_name cfg pd" and ?sn = "c_pd_name cfg srv" and ?sl = "of_nat (Suc n) :: 32 word"
  let ?E = "endpoints_upto st ?pn ?sn"
  let ?t = "c_cut_endpoints m pd srv n s" and ?v = "cut_set (?E n) st"
  let ?cc = "get_c_cap ?t m pd ?sl"
  have rt: "op_state_rel cfg m D P ?t ?v" using Suc by simp
  note named = op_state_relD(4)[OF rel] and owner = op_state_relD(5)[OF rel]
  have "n < unat (slots_C (get_c_pd s m pd))" using Suc.prems by simp
  note i = index_slot[OF this]
  have pdt: "pd < pd_cnt ?t m" "srv < pd_cnt ?t m" using pd srv by simp_all
  have slt: "?sl \<le> slots_C (get_c_pd ?t m pd)" using i(3) by (simp del: of_nat_Suc)
  note cd = op_state_rel_capD[OF rt pdt(1) i(2) slt]
  have step: "c_cut_endpoints m pd srv (Suc n) s = (if c_reaches ?t m pd ?sl srv then c_cut_endpoint m pd ?sl ?t else ?t)"
    by (simp add: Let_def del: of_nat_Suc)
  have later: "?E (Suc n) = ?E n \<union> {cid. \<exists>c. m_caps st cid = Some c \<and> endpoint_of st ?pn ?sn c \<and> c_slot c = Suc n}"
    unfolding endpoints_upto_def by (auto simp: le_Suc_eq)
  show ?case
  proof (cases "live_C ?cc = 0")
    case True
    have "\<not> (m_caps st cid = Some c \<and> endpoint_of st ?pn ?sn c \<and> c_slot c = Suc n)" for cid c
    proof
      assume a: "m_caps st cid = Some c \<and> endpoint_of st ?pn ?sn c \<and> c_slot c = Suc n"
      let ?d = "if cid \<in> ?E n then cut_one c else c"
      have d: "m_caps ?v cid = Some ?d" "c_holder ?d = ?pn" "c_slot ?d = unat ?sl"
        using a i(1) unfolding endpoint_of_def by (simp_all del: of_nat_Suc)
      show False using cap_at_slot(3)[OF rt pdt(1) d] True by blast
    qed
    then have "?E (Suc n) = ?E n" unfolding later by blast
    moreover have "\<not> c_reaches ?t m pd ?sl srv" using True unfolding c_reaches_def Let_def by blast
    ultimately show ?thesis unfolding step using rt by simp
  next
    case live: False
    obtain cid d where d: "m_caps ?v cid = Some d" "cap_matches cfg ?v pd ?sl ?cc d" using cd(5) live by blast
    obtain c where c: "m_caps st cid = Some c" "d = (if cid \<in> ?E n then cut_one c else c)"
      using d(1) by auto
    have slot: "c_slot c = Suc n" "c_holder c = ?pn"
      using d(2) c(2) i(1) unfolding cap_matches_def by (auto split: if_splits)
    have out: "cid \<notin> ?E n" using c(1) slot(1) unfolding endpoints_upto_def by auto
    then have dc: "d = c" using c(2) by simp
    have only: "j = cid" if "m_caps st j = Some e" "c_holder e = ?pn" "c_slot e = Suc n" for j e
      by (rule slot_order_unique[OF op_state_relD(6)[OF rel] that(1) c(1)])
        (simp_all add: that slot pd_name_monitor[OF rel pd])
    have E: "?E (Suc n) = (if endpoint_of st ?pn ?sn c then insert cid (?E n) else ?E n)"
    proof -
      have "{j. \<exists>e. m_caps st j = Some e \<and> endpoint_of st ?pn ?sn e \<and> c_slot e = Suc n} =
          (if endpoint_of st ?pn ?sn c then {cid} else {})"
      proof (rule set_eqI)
        fix j
        have "j = cid \<and> e = c" if "m_caps st j = Some e" "endpoint_of st ?pn ?sn e" "c_slot e = Suc n" for e
          using only[OF that(1) _ that(3)] that(1,2) c(1) unfolding endpoint_of_def by force
        then show "j \<in> {j. \<exists>e. m_caps st j = Some e \<and> endpoint_of st ?pn ?sn e \<and> c_slot e = Suc n} \<longleftrightarrow>
            j \<in> (if endpoint_of st ?pn ?sn c then {cid} else {})"
          using c(1) slot(1) by (cases "endpoint_of st ?pn ?sn c") auto
      qed
      then show ?thesis unfolding later by simp
    qed
    have rights: "c_rights c = bits_to_rights (rights_C ?cc)" using d(2) unfolding dc cap_matches_def by simp
    have ep: "endpoint_of st ?pn ?sn c \<longleftrightarrow> to_kind (kind_C (get_c_obj ?t m (object_C ?cc))) \<notin> {Buffer, Store} \<and>
        server_C (get_c_obj ?t m (object_C ?cc)) = srv"
      using endpoint_of_iff[OF rt pdt cd(1) d(2)] unfolding dc by simp
    have reach: "c_reaches ?t m pd ?sl srv \<longleftrightarrow>
        endpoint_of st ?pn ?sn c \<and> (Write \<in> c_rights c \<or> Call \<in> c_rights c)"
      unfolding c_reaches_def Let_def ep rights bits_to_rights_wc_iff[symmetric] using live by blast
    show ?thesis
    proof (cases "c_reaches ?t m pd ?sl srv")
      case True
      have k: "to_kind (kind_C (get_c_obj ?t m (object_C ?cc))) \<notin> {Buffer, Store}" using True reach ep by blast
      have bd: "c_badge c = Some (unat (badge_C ?cc))"
        using d(2) cd(5) live k unfolding dc cap_matches_def by simp
      obtain ob where ob: "m_objects st (c_obj c) = Some ob" "o_kind ob \<notin> {Buffer, Store}"
        using True reach unfolding endpoint_of_def by blast
      have "op_state_rel cfg m D P (c_cut_endpoint m pd ?sl ?t) (cut_cap c ?v)"
        by (rule cut_endpoint_refines[OF rt pdt(1) i(2) slt live d[unfolded dc] k
            cut_set_queue_has_write[OF named queue]])
      then show ?thesis
        unfolding step cut_cap_step[OF named owner c(1) out ob bd] using True reach E by simp
    next
      case False
      have "cut_set (?E (Suc n)) st = ?v"
      proof (rule cut_set_cong)
        fix j e assume e: "m_caps st j = Some e" "Write \<in> c_rights e \<or> Call \<in> c_rights e"
        show "j \<in> ?E (Suc n) \<longleftrightarrow> j \<in> ?E n"
          using e c(1) False reach unfolding E by (cases "j = cid") auto
      qed
      then show ?thesis unfolding step using False rt by simp
    qed
  qed
qed

section \<open>The server cut-off\<close>

text \<open>Suspending a domain, resuming it and wiping a buffer do not affect what a cut does.\<close>

lemma c_cut_endpoints_phantom:
  fixes K :: "plat_state \<Rightarrow> plat_state"
  assumes rights: "\<And>p sl r ps. K (plat_do_set_rights p sl r ps) = plat_do_set_rights p sl r (K ps)"
    and ask: "\<And>e b dr ab ps. K (plat_do_ask_server e b dr ab ps) = plat_do_ask_server e b dr ab (K ps)"
  shows "c_cut_endpoints m pd srv n (phantom_machine_state_''_update K s) =
    phantom_machine_state_''_update K (c_cut_endpoints m pd srv n s)"
proof -
  have one: "c_cut_endpoint m pd sl (phantom_machine_state_''_update K s) =
      phantom_machine_state_''_update K (c_cut_endpoint m pd sl s)" for sl s
    by (cases s) (simp add: c_cut_endpoint_def c_clean_up_endpoint_def Let_def rights ask)
  show ?thesis by (induction n) (simp_all add: Let_def one c_reaches_def)
qed

lemma phantom_upd_const:
  fixes K :: "plat_state \<Rightarrow> plat_state"
  shows "s\<lparr>phantom_machine_state_'' := K (phantom_machine_state_'' s)\<rparr> = phantom_machine_state_''_update K s"
  by (cases s) simp

lemma plat_commutes:
  "plat_do_suspend q (plat_do_set_rights p sl r ps) = plat_do_set_rights p sl r (plat_do_suspend q ps)"
  "plat_do_suspend q (plat_do_ask_server e b dr ab ps) = plat_do_ask_server e b dr ab (plat_do_suspend q ps)"
  "plat_do_resume q (plat_do_set_rights p sl r ps) = plat_do_set_rights p sl r (plat_do_resume q ps)"
  "plat_do_resume q (plat_do_ask_server e b dr ab ps) = plat_do_ask_server e b dr ab (plat_do_resume q ps)"
  "plat_do_wipe x (plat_do_set_rights p sl r ps) = plat_do_set_rights p sl r (plat_do_wipe x ps)"
  "plat_do_wipe x (plat_do_ask_server e b dr ab ps) = plat_do_ask_server e b dr ab (plat_do_wipe x ps)"
  "plat_do_wipe x (plat_do_suspend q ps) = plat_do_suspend q (plat_do_wipe x ps)"
  "plat_do_wipe x (plat_do_resume q ps) = plat_do_resume q (plat_do_wipe x ps)"
  by (simp_all add: plat_do_suspend_def plat_do_resume_def plat_do_wipe_def plat_do_set_rights_def
      plat_set_cap_def plat_do_ask_server_def)

lemma c_leave_server_wipe:
  "c_leave_server m pd srv (phantom_machine_state_''_update (plat_do_wipe x) s) =
   phantom_machine_state_''_update (plat_do_wipe x) (c_leave_server m pd srv s)"
proof -
  have order: "phantom_machine_state_''_update (plat_do_suspend q) (phantom_machine_state_''_update (plat_do_wipe x) t) =
      phantom_machine_state_''_update (plat_do_wipe x) (phantom_machine_state_''_update (plat_do_suspend q) t)"
    "phantom_machine_state_''_update (plat_do_resume q) (phantom_machine_state_''_update (plat_do_wipe x) t) =
      phantom_machine_state_''_update (plat_do_wipe x) (phantom_machine_state_''_update (plat_do_resume q) t)" for q t
    by (cases t; simp add: plat_commutes)+
  have reach: "c_reaches_server (phantom_machine_state_''_update (plat_do_wipe x) s) m pd srv = c_reaches_server s m pd srv"
    by (simp add: c_reaches_server_def c_reaches_def)
  note cut = c_cut_endpoints_phantom[where K="plat_do_wipe x", OF plat_commutes(5,6)]
  show ?thesis
    unfolding c_leave_server_def Let_def phantom_upd_const reach pd_scalar_frames order cut
    by simp
qed

lemma c_cut_endpoints_running [simp]:
  "plat_running (phantom_machine_state_'' (c_cut_endpoints m pd srv n s)) = plat_running (phantom_machine_state_'' s)"
proof (induction n)
  case (Suc n)
  have "plat_running (phantom_machine_state_'' (c_cut_endpoint m pd sl t)) = plat_running (phantom_machine_state_'' t)" for sl t
    by (simp add: c_cut_endpoint_def Let_def c_clean_up_endpoint_plat(1) plat_do_set_rights_def plat_set_cap_def)
  then show ?case using Suc by (simp add: Let_def)
qed simp

lemma c_cut_endpoints_unreached:
  assumes none: "\<not> c_reaches_server s m pd srv"
  shows "n \<le> unat (slots_C (get_c_pd s m pd)) \<Longrightarrow> c_cut_endpoints m pd srv n s = s"
proof (induction n)
  case (Suc n)
  then have "n < unat (slots_C (get_c_pd s m pd))" by simp
  from index_slot(2,3)[OF this] have "\<not> c_reaches s m pd (of_nat (Suc n)) srv"
    using none unfolding c_reaches_server_def by blast
  then show ?case using Suc by (simp add: Let_def del: of_nat_Suc)
qed simp

text \<open>The domain runs again afterwards if it ran before, so the whole function is one cut.\<close>

lemma c_leave_server_cut:
  assumes rel: "op_state_rel cfg m D P s st" and pd: "pd < pd_cnt s m" and srv: "srv < pd_cnt s m" "pd \<noteq> srv"
  shows "c_leave_server m pd srv s = c_cut_endpoints m pd srv (unat (slots_C (get_c_pd s m pd))) s"
proof -
  let ?n = "unat (slots_C (get_c_pd s m pd))"
  let ?cut = "c_cut_endpoints m pd srv ?n"
  let ?susp = "phantom_machine_state_''_update (plat_do_suspend pd)"
    and ?res = "phantom_machine_state_''_update (plat_do_resume pd)"
  have "srv < 16" using srv(1) op_state_relD(7)[OF rel] by simp
  then have nos: "srv \<noteq> 0xFFFFFFFF" by auto
  obtain ap where ap: "pd_rel cfg (phantom_machine_state_'' s) (pd \<in> D) pd (get_c_pd s m pd) ap"
    using op_state_rel_pd[OF rel pd] by blast
  have resumed: "?res (?susp t) = t" if "plat_running (phantom_machine_state_'' t) pd" for t
    using that by (cases t) (simp add: plat_do_resume_def plat_do_suspend_def fun_upd_idem)
  have cut: "?cut (?susp s) = ?susp (?cut s)"
    by (rule c_cut_endpoints_phantom[OF plat_commutes(1,2)])
  show ?thesis
  proof (cases "c_reaches_server s m pd srv")
    case False
    then show ?thesis using c_cut_endpoints_unreached[OF False order_refl] by (simp add: c_leave_server_def Let_def)
  next
    case True
    show ?thesis
    proof (cases "suspensions_C (get_c_pd s m pd) = 0")
      case True
      then have "plat_running (phantom_machine_state_'' (?cut s)) pd" using ap unfolding pd_rel_def by simp
      from resumed[OF this] show ?thesis
        using True \<open>c_reaches_server s m pd srv\<close> nos srv(2) ap
        unfolding c_leave_server_def Let_def phantom_upd_const cut pd_rel_def by simp
    next
      case False
      then show ?thesis using \<open>c_reaches_server s m pd srv\<close> nos srv(2)
        unfolding c_leave_server_def Let_def by simp
    qed
  qed
qed

theorem leave_server_refines:
  assumes rel: "op_state_rel cfg m D P s st" and pd: "pd < pd_cnt s m" and srv: "srv < pd_cnt s m" "pd \<noteq> srv"
    and queue: "queue_has_write st"
  shows "op_state_rel cfg m D P (c_leave_server m pd srv s)
    (cut_set (endpoints_of st (c_pd_name cfg pd) (c_pd_name cfg srv)) st)"
proof -
  let ?n = "unat (slots_C (get_c_pd s m pd))"
  have "c_slot c \<le> ?n" if c: "m_caps st cid = Some c" "c_holder c = c_pd_name cfg pd" for cid c
  proof -
    have "c_holder c \<noteq> monitor_pd" using c(2) pd_name_monitor[OF rel pd] by simp
    then obtain q sl where "cap_matches cfg st q sl (get_c_cap s m q sl) c"
      using op_state_rel_cap_slot[OF rel c(1)] by blast
    then have sl: "c_slot c = unat sl" unfolding cap_matches_def by simp
    show ?thesis using cap_at_slot(2)[OF rel pd c sl] unfolding sl word_le_nat_alt .
  qed
  then have "endpoints_of st (c_pd_name cfg pd) (c_pd_name cfg srv) =
      endpoints_upto st (c_pd_name cfg pd) (c_pd_name cfg srv) ?n"
    unfolding endpoints_of_def endpoints_upto_def endpoint_of_def by blast
  then show ?thesis
    using cut_endpoints_refines[OF rel pd srv(1) queue order_refl] c_leave_server_cut[OF rel pd srv] by simp
qed

text \<open>
  In the terms of the abstract model: if the domain lost a buffer of this server and nothing else
  was lost, the C function does what @{const leave_servers} does.
\<close>

theorem leave_server'_refines:
  assumes rel: "op_state_rel cfg m D P s st" and pd: "pd < pd_cnt s m" and srv: "srv < pd_cnt s m" "pd \<noteq> srv"
    and queue: "queue_has_write st" and pok: "plat_ok (phantom_machine_state_'' s)"
    and lost: "\<And>p q. lost_buffer s0 st p q \<longleftrightarrow> p = c_pd_name cfg pd \<and> q = c_pd_name cfg srv"
  shows "leave_server' m pd srv \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> op_state_rel cfg m D P s' (leave_servers s0 st) \<rbrace>"
proof -
  have pd16: "pd < 16" using pd op_state_relD(7)[OF rel] by simp
  have caps: "caps_in_bounds s m pd"
    unfolding caps_in_bounds_def
    using op_state_rel_slots[OF rel pd] op_state_rel_capD(1)[OF rel pd] op_state_relD(8)[OF rel]
    by (auto intro: order.strict_trans2)
  have "leave_servers s0 st = cut_set (endpoints_of st (c_pd_name cfg pd) (c_pd_name cfg srv)) st"
    by (rule leave_servers_one[OF op_state_relD(4,5)[OF rel] lost])
  then show ?thesis
    using leave_server_refines[OF rel pd srv queue]
    by (intro runs_to_weaken[OF leave_server'_ok[OF op_state_relD(1)[OF rel] pd16 caps pok]])
      (auto split: exception_or_result_splits)
qed

section \<open>Clean-up of a buffer\<close>

text \<open>@{const c_clean_up_buffer} without the server cut-off.\<close>

definition c_settle_mapping ::
  "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_settle_mapping m pd ob kept s =
    (if mapped_C (get_c_obj s m ob).[unat pd] = 0 then s
     else if kept = 0 then c_clear_mapping m pd ob s
     else s\<lparr>phantom_machine_state_'' := plat_do_map pd ob kept (phantom_machine_state_'' s)\<rparr>)"

definition c_settle_buffer ::
  "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_settle_buffer m pd ob kept s =
    (let s1 = c_settle_mapping m pd ob kept s; obc = get_c_obj s m ob in
     if pd \<noteq> server_C obc \<and>
        \<not> (\<exists>q < pd_cnt s m. mapped_C (get_c_obj s1 m ob).[unat q] \<noteq> 0 \<and> q \<noteq> server_C obc) \<and>
        taint_C (get_c_pd s m pd) AND NOT (label_C obc) = 0
     then phantom_machine_state_''_update (plat_do_wipe ob) s1
     else s1)"

text \<open>The C code wipes after the cut-off. The order of the two makes no difference.\<close>

lemma c_clean_up_buffer_split:
  "c_clean_up_buffer m pd ob kept s =
    (if mapped_C (get_c_obj s m ob).[unat pd] \<noteq> 0 \<and> kept = 0
     then c_leave_server m pd (server_C (get_c_obj s m ob)) (c_settle_buffer m pd ob kept s)
     else c_settle_buffer m pd ob kept s)"
proof -
  have drop: "c_drop_mapping m pd ob kept s =
      (if mapped_C (get_c_obj s m ob).[unat pd] \<noteq> 0 \<and> kept = 0
       then c_leave_server m pd (server_C (get_c_obj s m ob)) (c_settle_mapping m pd ob kept s)
       else c_settle_mapping m pd ob kept s)"
    by (simp add: c_drop_mapping_def c_settle_mapping_def c_unmap_def)
  have objs: "heap_agentic_object_C (c_drop_mapping m pd ob kept s) = heap_agentic_object_C (c_settle_mapping m pd ob kept s)"
    unfolding drop by simp
  have push: "c_leave_server m pd srv (if X then phantom_machine_state_''_update (plat_do_wipe ob) t else t) =
      (if X then phantom_machine_state_''_update (plat_do_wipe ob) (c_leave_server m pd srv t)
       else c_leave_server m pd srv t)" for X srv t
    by (cases X) (simp_all only: if_True if_False c_leave_server_wipe)
  have shape: "(if X then f (if C then a else b) else if C then a else b) =
      (if C then if X then f a else a else if X then f b else b)"
    for X C and f :: "lifted_globals \<Rightarrow> lifted_globals" and a b
    by simp
  show ?thesis
    unfolding c_clean_up_buffer_def c_settle_buffer_def Let_def phantom_upd_const objs
    unfolding drop push by (rule shape)
qed

lemma obj_rel_no_client:
  assumes rel: "op_state_rel cfg m D P s st" and obj: "obj_rel cfg ps (pd_cnt s m) ob obc ao"
  shows "o_mapped ao - server_set ao = {} \<longleftrightarrow> \<not> (\<exists>q < pd_cnt s m. mapped_C obc.[unat q] \<noteq> 0 \<and> q \<noteq> server_C obc)"
proof -
  have srv: "o_server ao = to_server (c_pd_name cfg) (server_C obc)"
    "server_C obc = 0xFFFFFFFF \<or> server_C obc < pd_cnt s m" using obj unfolding obj_rel_def by simp_all
  have own: "c_pd_name cfg q \<in> server_set ao \<longleftrightarrow> q = server_C obc" if "q < pd_cnt s m" for q
    using server_name_eq[OF rel that srv(2)] unfolding server_set_def srv(1) by (auto split: option.splits)
  have maps: "c_pd_name cfg q \<in> o_mapped ao \<longleftrightarrow> mapped_C obc.[unat q] \<noteq> 0" if "q < pd_cnt s m" for q
    using obj that unfolding obj_rel_def by blast
  show ?thesis
  proof
    assume none: "o_mapped ao - server_set ao = {}"
    show "\<not> (\<exists>q < pd_cnt s m. mapped_C obc.[unat q] \<noteq> 0 \<and> q \<noteq> server_C obc)"
    proof
      assume "\<exists>q < pd_cnt s m. mapped_C obc.[unat q] \<noteq> 0 \<and> q \<noteq> server_C obc"
      then obtain q where q: "q < pd_cnt s m" "mapped_C obc.[unat q] \<noteq> 0" "q \<noteq> server_C obc" by blast
      have "c_pd_name cfg q \<in> o_mapped ao - server_set ao" using maps[OF q(1)] own[OF q(1)] q(2,3) by blast
      then show False unfolding none by (rule emptyE)
    qed
  next
    assume none: "\<not> (\<exists>q < pd_cnt s m. mapped_C obc.[unat q] \<noteq> 0 \<and> q \<noteq> server_C obc)"
    have False if p: "p \<in> o_mapped ao" "p \<notin> server_set ao" for p
    proof -
      have "o_mapped ao \<subseteq> c_pd_name cfg ` {pd. pd < pd_cnt s m}" using obj unfolding obj_rel_def by blast
      then obtain q where q: "q < pd_cnt s m" "p = c_pd_name cfg q" using p(1) by blast
      show False using none maps[OF q(1)] own[OF q(1)] q(1) p unfolding q(2) by blast
    qed
    then show "o_mapped ao - server_set ao = {}" by blast
  qed
qed

lemma settle_buffer_refines:
  assumes rel: "op_state_rel cfg m D P s st" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and kind: "to_kind (kind_C (get_c_obj s m ob)) = Buffer"
    and v: "c_obj v = c_obj_name cfg ob" "c_holder v = c_pd_name cfg pd" and R: "Read \<in> R \<or> Write \<in> R"
    and had: "mapped_C (get_c_obj s m ob).[unat pd] \<noteq> 0"
  shows "op_state_rel cfg m D (P - {(pd, ob)})
    (c_settle_buffer m pd ob (c_memory_rights s m pd ob) s) (cleanup_one v R st)"
proof -
  let ?kept = "c_memory_rights s m pd ob" and ?obc = "get_c_obj s m ob" and ?ps = "phantom_machine_state_'' s"
  let ?s1 = "c_settle_mapping m pd ob ?kept s" and ?t = "c_settle_buffer m pd ob ?kept s"
  let ?pn = "c_pd_name cfg pd" and ?on = "c_obj_name cfg ob"
  note r = op_state_relD[OF rel]
  have b: "pd < 16" "ob < 32" using pd ob r(7,8) by simp_all
  obtain ao where ao: "m_objects st ?on = Some ao" "obj_rel cfg ?ps (pd_cnt s m) ob ?obc ao"
    by (rule op_state_rel_obj[OF rel ob])
  obtain ap where ap: "m_pds st ?pn = Some ap" "pd_rel cfg ?ps (pd \<in> D) pd (get_c_pd s m pd) ap"
    by (rule op_state_rel_pd[OF rel pd])
  have srv: "server_C ?obc = 0xFFFFFFFF \<or> server_C ?obc < pd_cnt s m" "o_server ao = to_server (c_pd_name cfg) (server_C ?obc)"
    using ao(2) unfolding obj_rel_def by simp_all
  have rw: "has_rw_cap st ?pn ?on \<longleftrightarrow> ?kept \<noteq> 0" using memory_rights_has_rw[OF rel pd ob] by blast
  define mp where "mp = (if ?kept \<noteq> 0 then o_mapped ao else o_mapped ao - {?pn})"
  let ?a1 = "ao\<lparr>o_mapped := mp\<rparr>"
  have s1: "get_c_obj ?s1 m x = (if x = ob \<and> ?kept = 0 then mapped_C_update (\<lambda>a. Arrays.update a (unat pd) 0) ?obc
      else get_c_obj s m x)" if "x < 32" for x
    using had obj_ptr_eq_iff[OF that b(2), of m] by (simp add: c_settle_mapping_def c_clear_mapping_def)
  have ps1: "phantom_machine_state_'' ?s1 = (if ?kept = 0 then plat_do_unmap pd ob ?ps else plat_do_map pd ob ?kept ?ps)"
    using had by (simp add: c_settle_mapping_def c_clear_mapping_def)
  have access: "plat_access (phantom_machine_state_'' ?s1) x q = (if x = ob \<and> q = pd then ?kept else plat_access ?ps x q)" for x q
    unfolding ps1 by (simp add: plat_do_unmap_def plat_do_map_def)
  have same1: "plat_running (phantom_machine_state_'' ?s1) = plat_running ?ps"
    "plat_contents (phantom_machine_state_'' ?s1) = plat_contents ?ps" "plat_queue (phantom_machine_state_'' ?s1) = plat_queue ?ps"
    "plat_inflight (phantom_machine_state_'' ?s1) = plat_inflight ?ps" "plat_caps (phantom_machine_state_'' ?s1) = plat_caps ?ps"
    unfolding ps1 by (simp_all add: plat_do_unmap_def plat_do_map_def)
  have mapped: "mapped_C (get_c_obj ?s1 m ob).[unat q] = (if q = pd \<and> ?kept = 0 then 0 else mapped_C ?obc.[unat q])"
    if "q < 16" for q
  proof -
    have small: "unat q < 16" "unat pd < 16" using that b(1) by unat_arith+
    show ?thesis
    proof (cases "q = pd")
      case True
      then show ?thesis unfolding s1[OF b(2)] using small by simp
    next
      case False
      then have "unat q \<noteq> unat pd" using unat_inj by blast
      then show ?thesis unfolding s1[OF b(2)] using small False by simp
    qed
  qed
  have o1: "obj_rel cfg (phantom_machine_state_'' ?s1) (pd_cnt s m) ob (get_c_obj ?s1 m ob) ?a1"
  proof -
    have small: "q < 16" if "q < pd_cnt s m" for q using that r(7) by simp
    have members: "\<forall>q < pd_cnt s m. c_pd_name cfg q \<in> mp \<longleftrightarrow> mapped_C (get_c_obj ?s1 m ob).[unat q] \<noteq> 0"
    proof (intro allI impI)
      fix q assume q: "q < pd_cnt s m"
      have "c_pd_name cfg q \<in> o_mapped ao \<longleftrightarrow> mapped_C ?obc.[unat q] \<noteq> 0" using ao(2) q unfolding obj_rel_def by blast
      then show "c_pd_name cfg q \<in> mp \<longleftrightarrow> mapped_C (get_c_obj ?s1 m ob).[unat q] \<noteq> 0"
        unfolding mapped[OF small[OF q]] mp_def using pd_name_eq[OF rel q pd] by auto
    qed
    have unused: "\<forall>q. pd_cnt s m \<le> q \<and> q < 16 \<longrightarrow> mapped_C (get_c_obj ?s1 m ob).[unat q] = 0"
      using ao(2) mapped unfolding obj_rel_def by simp
    have fields: "kind_C (get_c_obj ?s1 m ob) = kind_C ?obc" "label_C (get_c_obj ?s1 m ob) = label_C ?obc"
      "clearance_C (get_c_obj ?s1 m ob) = clearance_C ?obc" "server_C (get_c_obj ?s1 m ob) = server_C ?obc"
      "badge_used_C (get_c_obj ?s1 m ob) = badge_used_C ?obc"
      "badge_first_C (get_c_obj ?s1 m ob) = badge_first_C ?obc" "badge_last_C (get_c_obj ?s1 m ob) = badge_last_C ?obc"
      unfolding s1[OF b(2)] by simp_all
    have "mp \<subseteq> c_pd_name cfg ` {pd. pd < pd_cnt s m}" using ao(2) unfolding obj_rel_def mp_def by auto
    then show ?thesis using ao(2) members unused unfolding obj_rel_def fields same1 by simp
  qed
  define wipes where "wipes \<longleftrightarrow> ?pn \<notin> server_set ao \<and> mp - server_set ao = {} \<and> taint_of st ?pn \<subseteq> o_label ao"
  have wipe: "?t = (if wipes then phantom_machine_state_''_update (plat_do_wipe ob) ?s1 else ?s1)"
  proof -
    have a: "?pn \<in> server_set ao \<longleftrightarrow> pd = server_C ?obc"
      using server_name_eq[OF rel pd srv(1)] unfolding server_set_def srv(2) by (auto split: option.splits)
    have b': "mp - server_set ao = {} \<longleftrightarrow>
        \<not> (\<exists>q < pd_cnt s m. mapped_C (get_c_obj ?s1 m ob).[unat q] \<noteq> 0 \<and> q \<noteq> server_C ?obc)"
      using obj_rel_no_client[OF rel o1] by (simp add: s1[OF b(2)])
    have d: "taint_of st ?pn \<subseteq> o_label ao \<longleftrightarrow> taint_C (get_c_pd s m pd) AND NOT (label_C ?obc) = 0"
    proof -
      have "inj_on (c_lbl_name cfg) {..<64}" using r(3) unfolding c_cfg_ok_def by simp
      moreover have "taint_of st ?pn = bits_to_label (c_lbl_name cfg) (taint_C (get_c_pd s m pd))"
        using ap unfolding pd_rel_def taint_of_def by simp
      moreover have "o_label ao = bits_to_label (c_lbl_name cfg) (label_C ?obc)" using ao(2) unfolding obj_rel_def by simp
      ultimately show ?thesis using bits_to_label_subset_iff by simp
    qed
    show ?thesis unfolding c_settle_buffer_def Let_def wipes_def a b' d by (rule refl)
  qed
  let ?a2 = "if wipes then ao\<lparr>o_mapped := mp, o_contents := ''''\<rparr> else ?a1"
  have okind: "o_kind ao = Buffer" using ao(2) kind unfolding obj_rel_def by simp
  have eq: "cleanup_one v R st = st\<lparr>m_objects := (m_objects st)(?on \<mapsto> ?a2)\<rparr>"
  proof -
    have same: "(if wipes \<and> o_contents ao \<noteq> '''' then ao\<lparr>o_mapped := mp, o_contents := ''''\<rparr> else ?a1) = ?a2"
      by (cases ao) simp
    have mp: "(if has_rw_cap st ?pn ?on then o_mapped ao else o_mapped ao - {?pn}) = mp"
      unfolding mp_def rw ..
    have "cleanup_one v R st = st\<lparr>m_objects := (m_objects st)(?on \<mapsto>
        (if wipes \<and> o_contents ao \<noteq> '''' then ao\<lparr>o_mapped := mp, o_contents := ''''\<rparr> else ?a1))\<rparr>"
      by (simp only: cleanup_one_def Let_def v ao(1) option.case okind R simp_thms if_True mp wipes_def conj_assoc)
    then show ?thesis unfolding same .
  qed
  have ph: "phantom_machine_state_'' ?t = (if wipes then plat_do_wipe ob (phantom_machine_state_'' ?s1) else phantom_machine_state_'' ?s1)"
    unfolding wipe by simp
  have heap1: "heap_agentic_object_C ?t = heap_agentic_object_C ?s1" unfolding wipe by simp
  have heaps: "heap_agentic_object_C ?t = heap_agentic_object_C ?s1" "heap_agentic_cap_C ?t = heap_agentic_cap_C s"
    "mon_valid ?t m = mon_valid s m" "pd_cnt ?t m = pd_cnt s m" "obj_cnt ?t m = obj_cnt s m"
    "\<And>q. slots_C (get_c_pd ?t m q) = slots_C (get_c_pd s m q)" "\<And>q. taint_C (get_c_pd ?t m q) = taint_C (get_c_pd s m q)"
    "\<And>q. suspensions_C (get_c_pd ?t m q) = suspensions_C (get_c_pd s m q)"
    "\<And>q. failed_C (get_c_pd ?t m q) = failed_C (get_c_pd s m q)"
    by (fact heap1) (unfold wipe, simp_all add: c_settle_mapping_def c_clear_mapping_def)
  have same: "plat_running (phantom_machine_state_'' ?t) = plat_running ?ps" "plat_queue (phantom_machine_state_'' ?t) = plat_queue ?ps"
    "plat_inflight (phantom_machine_state_'' ?t) = plat_inflight ?ps" "plat_caps (phantom_machine_state_'' ?t) = plat_caps ?ps"
    "plat_access (phantom_machine_state_'' ?t) = plat_access (phantom_machine_state_'' ?s1)"
    "\<And>x. plat_contents (phantom_machine_state_'' ?t) x = (if x = ob \<and> wipes then '''' else plat_contents ?ps x)"
    unfolding ph by (simp_all add: plat_do_wipe_def same1)
  have o2: "obj_rel cfg (phantom_machine_state_'' ?t) (pd_cnt s m) ob (get_c_obj ?t m ob) ?a2"
    using o1 unfolding obj_rel_def heaps(1) same same1 by simp
  have unchanged: "kind_C (get_c_obj ?s1 m x) = kind_C (get_c_obj s m x)"
    "server_C (get_c_obj ?s1 m x) = server_C (get_c_obj s m x)" if "x < 32" for x
    unfolding s1[OF that] by simp_all
  have before: "mapped_C (get_c_obj s m x).[unat q] = 0 \<Longrightarrow> plat_access ?ps x q = 0"
    "(q, x) \<notin> P \<Longrightarrow> plat_access ?ps x q = c_memory_rights s m q x"
    if "x < obj_cnt s m" "q < pd_cnt s m" "to_kind (kind_C (get_c_obj s m x)) = Buffer \<and> q \<noteq> server_C (get_c_obj s m x)"
    for x q
    using r(2) that unfolding kernel_rel_def Let_def by blast+
  have kernel: "kernel_rel (P - {(pd, ob)}) m ?t"
    unfolding kernel_rel_def Let_def heaps same access c_memory_rights_cong[OF heaps(2,6)]
  proof (intro conjI allI impI, goal_cases)
    case (1 q k)
    then show ?case using r(2) unfolding kernel_rel_def Let_def by blast
  next
    case (2 x q)
    then have x: "x < 32" "q < 16" using r(7,8) by simp_all
    note old = before(1)[OF 2(1,2) 2(3)[unfolded unchanged[OF x(1)]]]
    show ?case
    proof (cases "x = ob \<and> q = pd")
      case True
      then have e: "x = ob" "q = pd" by simp_all
      show ?thesis
        using 2(4) had unfolding e mapped[OF b(1)] by (cases "?kept = 0") simp_all
    next
      case False
      have "mapped_C (get_c_obj ?s1 m x).[unat q] = mapped_C (get_c_obj s m x).[unat q]"
      proof (cases "x = ob")
        case True
        then have "q \<noteq> pd" using False by blast
        then show ?thesis unfolding True mapped[OF x(2)] by simp
      next
        case other: False
        then show ?thesis unfolding s1[OF x(1)] by simp
      qed
      then have "plat_access ?ps x q = 0" using old 2(4) by simp
      then show ?thesis unfolding if_not_P[OF False] .
    qed
  next
    case (3 x q)
    then have x: "x < 32" using r(8) by simp
    note old = before(2)[OF 3(1,2) 3(3)[unfolded unchanged[OF x]]]
    show ?case
    proof (cases "x = ob \<and> q = pd")
      case True
      then show ?thesis by simp
    next
      case False
      then have "(q, x) \<notin> P" using 3(4) by blast
      then show ?thesis unfolding if_not_P[OF False] by (rule old)
    qed
  qed
  show ?thesis
    unfolding eq
  proof (rule op_state_rel_object[OF rel ob _ _ _ _ _ _ _ _ _ _ _ _ _ _ kernel o2])
    show "get_c_obj ?t m x = get_c_obj s m x" if "x < 32" "x \<noteq> ob" for x
      unfolding heaps(1) s1[OF that(1)] using that(2) by simp
    show "kind_C (get_c_obj ?t m ob) = kind_C ?obc" unfolding heaps(1) s1[OF b(2)] by simp
  qed (use r(1) in \<open>simp_all add: heaps(2-) same\<close>)
qed

section \<open>\<open>clean_up\<close> as a whole\<close>

text \<open>Whether \<open>clean_up\<close> also cuts the domain off from a server.\<close>

definition c_loses_buffer ::
  "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> bool" where
  "c_loses_buffer s m pd ob removed \<longleftrightarrow>
    to_kind (kind_C (get_c_obj s m ob)) = Buffer \<and> removed AND MASK_RW \<noteq> 0 \<and> c_memory_rights s m pd ob = 0"

text \<open>
  Apart from the server cut-off, @{const clean_up'} does what @{const cleanup_one} does. The
  hypotheses \<open>gone\<close>, \<open>empty\<close>, \<open>had\<close> and \<open>pending\<close> hold after a change to one capability, as
  @{text clean_up'_refines} below shows.
\<close>

theorem clean_up'_refines_cleanup_one:
  assumes rel: "op_state_rel cfg m D P s st" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and pok: "plat_ok (phantom_machine_state_'' s)"
    and v: "c_obj v = c_obj_name cfg ob" "c_holder v = c_pd_name cfg pd"
      "c_badge v = (if badge = 0 then None else Some (unat badge))"
    and badge: "badge = 0 \<longleftrightarrow> to_kind (kind_C (get_c_obj s m ob)) \<in> {Buffer, Store}"
    and gone: "\<And>r. r \<in> bits_to_rights removed \<Longrightarrow> badge \<noteq> 0 \<Longrightarrow> \<not> has_badge_right st (c_obj v) (unat badge) r"
    and empty: "\<And>ao. m_objects st (c_obj v) = Some ao \<Longrightarrow> badge \<noteq> 0 \<Longrightarrow> Write \<notin> bits_to_rights removed \<Longrightarrow>
      Write \<notin> bits_to_rights kept \<Longrightarrow> unat badge \<notin> fst ` set (o_queue ao)"
    and had: "to_kind (kind_C (get_c_obj s m ob)) = Buffer \<Longrightarrow> removed AND MASK_RW \<noteq> 0 \<Longrightarrow>
      mapped_C (get_c_obj s m ob).[unat pd] \<noteq> 0"
    and pending: "to_kind (kind_C (get_c_obj s m ob)) = Buffer \<Longrightarrow> removed AND MASK_RW = 0 \<Longrightarrow> (pd, ob) \<notin> P"
  shows "clean_up' m pd ob badge removed kept \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and>
        (\<exists>t. op_state_rel cfg m D (P - {(pd, ob)}) t (cleanup_one v (bits_to_rights removed) st) \<and>
          pd_cnt t m = pd_cnt s m \<and>
          s' = (if c_loses_buffer s m pd ob removed
                then c_leave_server m pd (server_C (get_c_obj s m ob)) t else t)) \<rbrace>"
proof -
  let ?k = "to_kind (kind_C (get_c_obj s m ob))" and ?R = "bits_to_rights removed"
  have b: "pd < 16" "ob < 32" using pd ob op_state_relD(7,8)[OF rel] by simp_all
  have caps: "caps_in_bounds s m pd"
    unfolding caps_in_bounds_def
    using op_state_rel_slots[OF rel pd] op_state_rel_capD(1)[OF rel pd] op_state_relD(8)[OF rel]
    by (auto intro: order.strict_trans2)
  note ok = clean_up'_ok[OF op_state_relD(1)[OF rel] b caps op_state_relD(7)[OF rel] pok]
  obtain ao where ao: "m_objects st (c_obj_name cfg ob) = Some ao"
    "obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) ob (get_c_obj s m ob) ao"
    by (rule op_state_rel_obj[OF rel ob])
  have okind: "o_kind ao = ?k" using ao(2) unfolding obj_rel_def by simp
  consider (endpoint) "?k \<notin> {Buffer, Store}" | (buffer) "?k = Buffer" "removed AND MASK_RW \<noteq> 0"
    | (idle) "?k = Store \<or> ?k = Buffer \<and> removed AND MASK_RW = 0" by blast
  then have "\<exists>t. op_state_rel cfg m D (P - {(pd, ob)}) t (cleanup_one v ?R st) \<and> pd_cnt t m = pd_cnt s m \<and>
      (if ?k \<notin> {Buffer, Store} then c_clean_up_endpoint ob badge removed kept s
       else if ?k = Buffer \<and> removed AND MASK_RW \<noteq> 0 then c_clean_up_buffer m pd ob (c_memory_rights s m pd ob) s
       else s) = (if c_loses_buffer s m pd ob removed
          then c_leave_server m pd (server_C (get_c_obj s m ob)) t else t)"
  proof cases
    case endpoint
    then have bd: "badge \<noteq> 0" using badge by blast
    have "op_state_rel cfg m D P (c_clean_up_endpoint ob badge removed kept s) (cleanup_one v ?R st)"
      by (rule clean_up_endpoint_refines[OF rel ob endpoint v(1)]) (use v(3) bd gone empty in auto)
    then have "op_state_rel cfg m D (P - {(pd, ob)}) (c_clean_up_endpoint ob badge removed kept s) (cleanup_one v ?R st)"
      by (rule op_state_rel_settled) (use endpoint in simp)
    then show ?thesis using endpoint by (intro exI[of _ "c_clean_up_endpoint ob badge removed kept s"])
      (simp add: c_loses_buffer_def)
  next
    case buffer
    have "op_state_rel cfg m D (P - {(pd, ob)}) (c_settle_buffer m pd ob (c_memory_rights s m pd ob) s) (cleanup_one v ?R st)"
      by (rule settle_buffer_refines[OF rel pd ob buffer(1) v(1,2) _ had[OF buffer]])
        (use buffer(2) bits_to_rights_rw_iff in blast)
    moreover have "pd_cnt (c_settle_buffer m pd ob (c_memory_rights s m pd ob) s) m = pd_cnt s m"
      by (simp add: c_settle_buffer_def c_settle_mapping_def Let_def)
    ultimately show ?thesis using buffer had[OF buffer]
      by (intro exI[of _ "c_settle_buffer m pd ob (c_memory_rights s m pd ob) s"])
        (simp add: c_loses_buffer_def c_clean_up_buffer_split)
  next
    case idle
    have none: "o_kind ao = Store \<or> o_kind ao = Buffer \<and> \<not> (Read \<in> ?R \<or> Write \<in> ?R)"
      unfolding okind using idle bits_to_rights_rw_iff[of removed] by blast
    have "cleanup_one v ?R st = st"
      unfolding cleanup_one_def Let_def v(1) ao(1) option.case using none by (elim disjE conjE) simp_all
    moreover have "op_state_rel cfg m D (P - {(pd, ob)}) s st"
      by (rule op_state_rel_settled[OF rel]) (use idle pending in auto)
    ultimately show ?thesis using idle by (intro exI[of _ s]) (auto simp: c_loses_buffer_def)
  qed
  then show ?thesis
    by (intro runs_to_weaken[OF ok]) (auto split: exception_or_result_splits if_splits)
qed

text \<open>
  The form that the proofs of the operations use. \<open>s0\<close> is the abstract state before the request
  and \<open>st\<close> the state after one capability lost the rights in \<open>removed\<close>. After \<open>clean_up\<close>, the C
  state matches the abstract state at the end of the request, with @{const leave_servers} done.
\<close>

theorem clean_up'_refines:
  assumes rel: "op_state_rel cfg m D P s st" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and pok: "plat_ok (phantom_machine_state_'' s)"
    and s0: "caps_named s0" "badge_owner s0" "queue_has_write s0" "inv_holder_mapped s0"
    and loss: "one_loss s0 st cid c (bits_to_rights removed)"
    and c: "c_obj c = c_obj_name cfg ob" "c_holder c = c_pd_name cfg pd"
      "c_badge c = (if badge = 0 then None else Some (unat badge))"
    and badge: "badge = 0 \<longleftrightarrow> to_kind (kind_C (get_c_obj s m ob)) \<in> {Buffer, Store}"
    and kept: "Write \<in> c_rights c \<Longrightarrow> Write \<notin> bits_to_rights removed \<Longrightarrow> Write \<in> bits_to_rights kept"
    and pending: "to_kind (kind_C (get_c_obj s m ob)) = Buffer \<Longrightarrow> removed AND MASK_RW = 0 \<Longrightarrow> (pd, ob) \<notin> P"
    and v: "names_eq c v"
  shows "clean_up' m pd ob badge removed kept \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and>
        op_state_rel cfg m D (P - {(pd, ob)}) s'
          (leave_servers s0 (cleanup_one v (bits_to_rights removed) st)) \<and>
        queue_has_write (leave_servers s0 (cleanup_one v (bits_to_rights removed) st)) \<rbrace>"
proof -
  let ?k = "to_kind (kind_C (get_c_obj s m ob))" and ?R = "bits_to_rights removed"
  let ?u = "cleanup_one v ?R st" and ?srv = "server_C (get_c_obj s m ob)"
  note vc = names_eqD[OF v, symmetric]
  obtain ao where ao: "m_objects st (c_obj c) = Some ao"
    "obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) ob (get_c_obj s m ob) ao"
    using op_state_rel_obj[OF rel ob] unfolding c(1) by blast
  have okind: "o_kind ao = ?k" and oserver: "o_server ao = to_server (c_pd_name cfg) ?srv"
    and srv: "?srv = 0xFFFFFFFF \<or> ?srv < pd_cnt s m"
    and omapped: "c_pd_name cfg pd \<in> o_mapped ao \<longleftrightarrow> mapped_C (get_c_obj s m ob).[unat pd] \<noteq> 0"
    using ao(2) pd unfolding obj_rel_def by simp_all
  have named: "caps_named ?u" "badge_owner ?u"
    using cleanup_one_names(1,2) op_state_relD(4,5)[OF rel] by blast+
  have queue: "queue_has_write ?u"
  proof (cases "?k \<in> {Buffer, Store}")
    case True
    then have "c_badge c = None" using badge c(3) by simp
    then have "queue_has_write st" by (rule one_loss_queue_buffer[OF loss s0(1,3)])
    then show ?thesis by (intro cleanup_one_queue_has_write) (unfold queue_has_write_def, blast)
  next
    case False
    show ?thesis by (rule one_loss_queue_endpoint[OF loss s0(1,3) vc(4,5) ao(1)]) (use False okind in simp)
  qed
  have rw: "has_rw_cap ?u = has_rw_cap st" by (rule has_rw_cong) simp_all
  have lost: "lost_buffer s0 ?u p q \<longleftrightarrow> c_loses_buffer s m pd ob removed \<and>
      p = c_pd_name cfg pd \<and> to_server (c_pd_name cfg) ?srv = Some q \<and> p \<noteq> q" for p q
  proof -
    have "lost_buffer s0 ?u p q = lost_buffer s0 st p q" unfolding lost_buffer_def rw ..
    then show ?thesis
      unfolding one_loss_lost_buffer[OF loss s0(1) ao(1)] c_loses_buffer_def okind oserver
        bits_to_rights_rw_iff[of removed] c(1,2)
      using memory_rights_has_rw[OF rel pd ob] by blast
  qed
  have main: "clean_up' m pd ob badge removed kept \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and>
        (\<exists>t. op_state_rel cfg m D (P - {(pd, ob)}) t ?u \<and> pd_cnt t m = pd_cnt s m \<and>
          s' = (if c_loses_buffer s m pd ob removed then c_leave_server m pd ?srv t else t)) \<rbrace>"
  proof (rule clean_up'_refines_cleanup_one[OF rel pd ob pok _ _ _ badge _ _ _ pending])
    show "c_obj v = c_obj_name cfg ob" "c_holder v = c_pd_name cfg pd"
      "c_badge v = (if badge = 0 then None else Some (unat badge))" by (simp_all only: vc c)
    show "\<not> has_badge_right st (c_obj v) (unat badge) r" if "r \<in> ?R" "badge \<noteq> 0" for r
      unfolding vc(4) by (rule one_loss_gone[OF loss s0(1,2) _ that(1)]) (use c(3) that(2) in simp)
    show "unat badge \<notin> fst ` set (o_queue ao')"
      if a: "m_objects st (c_obj v) = Some ao'" "badge \<noteq> 0" "Write \<notin> ?R" "Write \<notin> bits_to_rights kept" for ao'
    proof (rule one_loss_no_messages[OF loss s0(1-3)])
      show "Write \<notin> c_rights c" using kept a(3,4) by blast
    qed (use a c(3) vc(4) in simp_all)
    show "mapped_C (get_c_obj s m ob).[unat pd] \<noteq> 0" if "?k = Buffer" "removed AND MASK_RW \<noteq> 0"
    proof -
      have "Read \<in> c_rights c \<or> Write \<in> c_rights c"
        using that(2) one_lossD(3)[OF loss] unfolding bits_to_rights_rw_iff by blast
      then have "has_rw_cap s0 (c_holder c) (c_obj c)"
        unfolding has_rw_cap_iff[OF caps_namedD(2)[OF s0(1)]] using one_lossD(1)[OF loss] by blast
      moreover have "m_objects s0 (c_obj c) = Some ao" using ao(1) one_lossD(4)[OF loss] by simp
      ultimately have "c_holder c \<in> o_mapped ao"
        using s0(4) okind that(1) one_lossD(2)[OF loss] unfolding inv_holder_mapped_def by metis
      then show ?thesis using omapped c(2) by simp
    qed
  qed
  have result: "op_state_rel cfg m D (P - {(pd, ob)})
      (if c_loses_buffer s m pd ob removed then c_leave_server m pd ?srv t else t) (leave_servers s0 ?u) \<and>
      queue_has_write (leave_servers s0 ?u)"
    if t: "op_state_rel cfg m D (P - {(pd, ob)}) t ?u" "pd_cnt t m = pd_cnt s m" for t
  proof (cases "c_loses_buffer s m pd ob removed \<and> ?srv \<noteq> 0xFFFFFFFF \<and> pd \<noteq> ?srv")
    case True
    then have sb: "?srv < pd_cnt s m" using srv by blast
    have "lost_buffer s0 ?u p q \<longleftrightarrow> p = c_pd_name cfg pd \<and> q = c_pd_name cfg ?srv" for p q
      unfolding lost using True pd_name_eq[OF rel pd sb] by (auto simp: to_server_def)
    from leave_servers_one[OF named this]
    show ?thesis
      using leave_server_refines[OF t(1) _ _ _ queue, of pd ?srv] cut_set_queue_has_write[OF named(1) queue] True pd sb t(2)
      by simp
  next
    case False
    have "\<not> lost_buffer s0 ?u p q" for p q
      unfolding lost using False by (auto simp: to_server_def)
    then have "leave_servers s0 ?u = ?u" by (rule lost_buffer_none)
    moreover have "(if c_loses_buffer s m pd ob removed then c_leave_server m pd ?srv t else t) = t"
      using False by (auto simp: c_leave_server_def)
    ultimately show ?thesis using t(1) queue by simp
  qed
  show ?thesis
    by (rule runs_to_weaken[OF main]) (use result in \<open>auto split: exception_or_result_splits\<close>)
qed

end
