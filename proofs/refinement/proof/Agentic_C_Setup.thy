(*
 * agentic_init, agentic_add_pd, agentic_add_object and agentic_set_badges leave the monitor in a state
 * that satisfies state_rel with a reachable abstract state. The theorems about the operations start from there.
 *)

theory Agentic_C_Setup
  imports Agentic_C_Mint
begin

section \<open>Domains in the abstract model\<close>

text \<open>
  The C monitor counts its domains before it knows any object. In the model, @{const booted} creates
  a domain only as the server of an object, and any other domain appears when an operation first
  names it. So the model state that matches the C state after set-up is a booted one with further
  domains. It is still reachable, because a taint with no labels creates a domain and does nothing
  else.
\<close>

lemma ensure_pd_simps [simp]:
  "m_objects (ensure_pd p s) = m_objects s" "m_caps (ensure_pd p s) = m_caps s"
  "m_originals (ensure_pd p s) = m_originals s" "m_next_id (ensure_pd p s) = m_next_id s"
  by (simp_all add: ensure_pd_def split: option.split)

lemma ensure_pd_known: "m_pds s p \<noteq> None \<Longrightarrow> ensure_pd p s = s"
  by (auto simp: ensure_pd_def)

lemma ensure_pd_new:
  "m_pds s p = None \<Longrightarrow> m_pds (ensure_pd p s) = (m_pds s)(p \<mapsto> \<lparr>p_name = p, p_taint = {}, p_running = True, p_slots = 0\<rparr>)"
  by (simp add: ensure_pd_def)

lemma ensure_pd_commute: "ensure_pd p (ensure_pd q s) = ensure_pd q (ensure_pd p s)"
  by (cases "p = q"; cases "m_pds s p"; cases "m_pds s q") (simp_all add: ensure_pd_def fun_upd_twist)

lemma ensure_pd_monitor:
  assumes "p \<noteq> monitor_pd"
  shows "use_slot monitor_pd (ensure_pd p s) = ensure_pd p (use_slot monitor_pd s)"
    and "next_slot (ensure_pd p s) monitor_pd = next_slot s monitor_pd"
  using assms
  by (cases "m_pds s p"; cases "m_pds s monitor_pd"; simp add: ensure_pd_def use_slot_def next_slot_def fun_upd_twist)+

lemma ensure_pd_tables:
  "(ensure_pd p s)\<lparr>m_objects := a, m_caps := b, m_originals := c, m_next_id := d\<rparr> =
    ensure_pd p (s\<lparr>m_objects := a, m_caps := b, m_originals := c, m_next_id := d\<rparr>)"
  by (cases "m_pds s p") (simp_all add: ensure_pd_def)

lemma add_object_ensure_pd:
  assumes "p \<noteq> monitor_pd"
  shows "add_object ob (ensure_pd p s) = map_option (ensure_pd p) (add_object ob s)"
  by (cases "o_server ob")
    (simp_all add: add_object_def Let_def ensure_pd_commute[of _ p] ensure_pd_monitor[OF assms] ensure_pd_tables)

lemma reachable_ensure_pd:
  assumes "reachable s" "p \<noteq> monitor_pd"
  shows "reachable (ensure_pd p s)"
proof -
  have "m_pds (ensure_pd p s) p \<noteq> None" by (simp add: ensure_pd_def split: option.split)
  then obtain q where q: "m_pds (ensure_pd p s) p = Some q" by blast
  have "do_taint p {} s = ensure_pd p s" using assms(2) q by (simp add: do_taint_def Let_def)
  then have "exec_raw (OpTaint monitor_pd p {}) s = Some (RetLabel (p_taint q), ensure_pd p s)"
    using assms(2) q by (simp add: exec_raw_def Let_def)
  then show ?thesis
    by (intro reachable_exec[OF assms(1) exec_via] leave_same_caps) simp_all
qed

definition set_up :: "monitor_state \<Rightarrow> bool" where
  "set_up st \<equiv> \<exists>b ps. booted b \<and> monitor_pd \<notin> set ps \<and> st = fold ensure_pd ps b"

lemma set_up_init: "set_up init_state"
  unfolding set_up_def by (intro exI[of _ init_state] exI[of _ "[]"]) (simp add: booted_init)

lemma set_up_ensure_pd:
  assumes "set_up st" "p \<noteq> monitor_pd"
  shows "set_up (ensure_pd p st)"
proof -
  obtain b ps where "booted b" "monitor_pd \<notin> set ps" "st = fold ensure_pd ps b"
    using assms(1) unfolding set_up_def by blast
  then show ?thesis using assms(2) unfolding set_up_def by (intro exI[of _ b] exI[of _ "ps @ [p]"]) simp
qed

lemma add_object_fold:
  "monitor_pd \<notin> set ps \<Longrightarrow> add_object ob (fold ensure_pd ps b) = map_option (fold ensure_pd ps) (add_object ob b)"
  by (induction ps arbitrary: b) (simp_all add: option.map_id0 add_object_ensure_pd[OF not_sym] option.map_comp comp_def)

lemma set_up_add_object:
  assumes "set_up st" "add_object ob st = Some st'"
  shows "set_up st'"
proof -
  obtain b ps where b: "booted b" "monitor_pd \<notin> set ps" "st = fold ensure_pd ps b"
    using assms(1) unfolding set_up_def by blast
  then obtain b' where "add_object ob b = Some b'" "st' = fold ensure_pd ps b'"
    using assms(2) add_object_fold[OF b(2), of ob b] by auto
  then show ?thesis using b(2) booted_add[OF b(1)] unfolding set_up_def by blast
qed

text \<open>
  The C code says which badges select a buffer after it has added the buffer, and the model when it
  adds it. The state is the same as if the buffer had been added with these badges.
\<close>

definition select_by :: "obj_id \<Rightarrow> badge set \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "select_by x bs s = s\<lparr>m_objects := (m_objects s)(x := map_option (o_selected_by_update (\<lambda>_. bs)) (m_objects s x))\<rparr>"

lemma select_by_fields [simp]:
  "m_caps (select_by x bs s) = m_caps s" "m_pds (select_by x bs s) = m_pds s"
  "m_originals (select_by x bs s) = m_originals s" "m_next_id (select_by x bs s) = m_next_id s"
  "m_objects (select_by x bs s) = (m_objects s)(x := map_option (o_selected_by_update (\<lambda>_. bs)) (m_objects s x))"
  by (simp_all add: select_by_def)

lemma select_by_ensure_pd: "select_by x bs (ensure_pd p s) = ensure_pd p (select_by x bs s)"
  by (cases "m_pds s p") (simp_all add: ensure_pd_def select_by_def)

lemma select_by_fold: "select_by x bs (fold ensure_pd ps b) = fold ensure_pd ps (select_by x bs b)"
  by (induction ps arbitrary: b) (simp_all add: select_by_ensure_pd)

lemma select_by_add_object:
  assumes "add_object ob s = Some t"
  shows "add_object (if o_name ob = x then ob\<lparr>o_selected_by := bs\<rparr> else ob) (select_by x bs s) = Some (select_by x bs t)"
proof -
  have new: "m_objects s (o_name ob) = None" using assms by (auto simp: add_object_def Let_def split: if_split_asm)
  have slot: "use_slot monitor_pd (select_by x bs u) = select_by x bs (use_slot monitor_pd u)"
    "next_slot (select_by x bs u) monitor_pd = next_slot u monitor_pd" for u
    by (simp_all add: use_slot_def next_slot_def select_by_def split: option.split)
  show ?thesis
    using assms new
    apply (cases "o_server ob"; cases "x = o_name ob")
    apply (auto simp: add_object_def Let_def slot domIff simp flip: select_by_ensure_pd)
    apply (auto simp: select_by_def use_slot_def ensure_pd_def next_slot_def fun_eq_iff split: option.split)
    done
qed

lemma booted_select_by: "booted b \<Longrightarrow> booted (select_by x bs b)"
proof (induction rule: booted.induct)
  case booted_init
  have "select_by x bs init_state = init_state" by (simp add: select_by_def init_state_def fun_upd_idem)
  then show ?case by (simp add: booted.booted_init)
next
  case (booted_add s ob s')
  show ?case by (rule booted.booted_add[OF booted_add.IH select_by_add_object[OF booted_add.hyps(2)]])
qed

lemma set_up_select_by:
  assumes "set_up st"
  shows "set_up (select_by x bs st)"
proof -
  obtain b ps where "booted b" "monitor_pd \<notin> set ps" "st = fold ensure_pd ps b"
    using assms unfolding set_up_def by blast
  then show ?thesis using booted_select_by select_by_fold unfolding set_up_def by blast
qed

lemma set_up_reachable:
  assumes "set_up st"
  shows "reachable st"
proof -
  obtain b ps where b: "booted b" "monitor_pd \<notin> set ps" "st = fold ensure_pd ps b"
    using assms unfolding set_up_def by blast
  have "reachable b" using b(1) unfolding reachable_def by blast
  then have "reachable (fold ensure_pd ps b)" using b(2)
    by (induction ps arbitrary: b) (simp_all add: reachable_ensure_pd[OF _ not_sym])
  then show ?thesis using b(3) by simp
qed

section \<open>What the set-up starts from\<close>

text \<open>
  The caller provides zeroed memory, as static storage is. The proofs need only these fields to be
  zero, and only where no domain or object has been added yet.
\<close>

definition unused_pd :: "agentic_pd_C \<Rightarrow> bool" where
  "unused_pd p \<equiv> taint_C p = 0 \<and> suspensions_C p = 0 \<and> failed_C p = 0 \<and> slots_C p = 0"

definition unused_obj :: "agentic_object_C \<Rightarrow> bool" where
  "unused_obj ob \<equiv> (\<forall>pd < 16. mapped_C ob.[pd] = 0) \<and> (\<forall>b < 256. badge_used_C ob.[b] = 0) \<and>
    badge_first_C ob = 0"

text \<open>
  No domain is suspended, no server has work, and no domain has a buffer mapped by the monitor. What
  the buffers contain does not matter.
\<close>

definition idle_plat :: "plat_state \<Rightarrow> bool" where
  "idle_plat ps \<equiv> (\<forall>pd < 16. plat_running ps pd) \<and>
    (\<forall>ob < 32. plat_queue ps ob = [] \<and> plat_inflight ps ob = [] \<and> (\<forall>pd < 16. plat_access ps ob pd = 0))"

definition before_setup :: "c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "before_setup cfg m s \<equiv> mon_valid s m \<and> c_cfg_ok cfg \<and> idle_plat (phantom_machine_state_'' s) \<and>
    (\<forall>pd < 16. unused_pd (get_c_pd s m pd)) \<and> (\<forall>ob < 32. unused_obj (get_c_obj s m ob))"

text \<open>The relation during set-up. Nobody but the monitor holds a capability yet.\<close>

definition setup_rel :: "c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "setup_rel cfg m s st \<equiv> state_rel cfg m s st \<and> set_up st \<and> idle_plat (phantom_machine_state_'' s) \<and>
    (\<forall>pd < 16. unused_pd (get_c_pd s m pd)) \<and>
    (\<forall>ob < 32. obj_cnt s m \<le> ob \<longrightarrow> unused_obj (get_c_obj s m ob)) \<and>
    (\<forall>cid c. m_caps st cid = Some c \<longrightarrow> c_holder c = monitor_pd \<and> c_badge c = None)"

lemma setup_relD:
  assumes "setup_rel cfg m s st"
  shows "state_rel cfg m s st" "set_up st" "reachable st" "idle_plat (phantom_machine_state_'' s)"
    and "pd < 16 \<Longrightarrow> unused_pd (get_c_pd s m pd)"
    and "ob < 32 \<Longrightarrow> obj_cnt s m \<le> ob \<Longrightarrow> unused_obj (get_c_obj s m ob)"
    and "m_caps st cid = Some c \<Longrightarrow> c_holder c = monitor_pd \<and> c_badge c = None"
  using assms set_up_reachable unfolding setup_rel_def by blast+

text \<open>While no domain has used a slot, most of the relation is about the tables of domains and objects.\<close>

lemma setup_relI:
  assumes valid: "mon_valid s m" and cfg: "c_cfg_ok cfg" and up: "set_up st"
    and idle: "idle_plat (phantom_machine_state_'' s)"
    and cnt: "pd_cnt s m \<le> 16" "obj_cnt s m \<le> 32"
    and pds: "\<And>pd. pd < 16 \<Longrightarrow> unused_pd (get_c_pd s m pd)"
    and objs: "\<And>ob. ob < 32 \<Longrightarrow> obj_cnt s m \<le> ob \<Longrightarrow> unused_obj (get_c_obj s m ob)"
    and caps: "\<And>cid c. m_caps st cid = Some c \<Longrightarrow> c_holder c = monitor_pd \<and> c_badge c = None"
    and dom: "dom (m_pds st) = insert monitor_pd (c_pd_name cfg ` {pd. pd < pd_cnt s m})"
      "dom (m_objects st) = c_obj_name cfg ` {ob. ob < obj_cnt s m}"
    and pd: "\<And>pd. pd < pd_cnt s m \<Longrightarrow> \<exists>ap. m_pds st (c_pd_name cfg pd) = Some ap \<and> p_taint ap = {} \<and> p_slots ap = 0 \<and> p_running ap"
    and ob: "\<And>ob. ob < obj_cnt s m \<Longrightarrow> \<exists>ao. m_objects st (c_obj_name cfg ob) = Some ao \<and>
      obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) ob (get_c_obj s m ob) ao"
  shows "setup_rel cfg m s st"
proof -
  have core: "core_inv st" using reachable_core[OF set_up_reachable[OF up]] .
  have pd16: "p < 16" if "p < pd_cnt s m" for p using that cnt(1) by simp
  have ob32: "x < 32" if "x < obj_cnt s m" for x using that cnt(2) by simp
  have slots: "slots_C (get_c_pd s m p) = 0" if "p < pd_cnt s m" for p
    using pds[OF pd16[OF that]] by (simp add: unused_pd_def)
  have none: "\<not> (1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m p))" if "p < pd_cnt s m" for p sl
    unfolding slots[OF that] by (metis linorder_not_less word_gt_0 word_le_0_iff zero_neq_one)
  have kernel: "kernel_rel {} m s"
    unfolding kernel_rel_def Let_def
    using none idle pd16 ob32 slots by (auto simp: c_memory_rights_def idle_plat_def)
  have named: "caps_named st" using wf_capD[OF core_wf[OF core]] unfolding caps_named_def wf_cap_def by blast
  have owner: "badge_owner st" and order: "slot_order st"
    using caps unfolding badge_owner_def slot_order_def by (metis option.distinct(1))+
  have rel_pd: "\<exists>ap. m_pds st (c_pd_name cfg p) = Some ap \<and>
      pd_rel cfg (phantom_machine_state_'' s) (p \<in> {}) p (get_c_pd s m p) ap" if "p < pd_cnt s m" for p
    using pd[OF that] pds[OF pd16[OF that]] idle pd16[OF that] by (auto simp: pd_rel_def unused_pd_def idle_plat_def)
  have op: "op_state_rel cfg m {} {} s st"
    unfolding op_state_rel_def
    apply (intro conjI valid kernel cfg named owner order cnt dom)
    subgoal using rel_pd by blast
    subgoal using ob by blast
    subgoal using none by blast
    subgoal using caps by blast
    done
  have "o_queue ao = []" if ao: "m_objects st x = Some ao" for x ao
  proof -
    obtain o1 where "o1 < obj_cnt s m" "x = c_obj_name cfg o1" using ao dom(2) by blast
    then show ?thesis using ob[of o1] ao idle ob32[of o1] by (auto simp: obj_rel_def idle_plat_def)
  qed
  then have "queue_has_write st" unfolding queue_has_write_def by fastforce
  then have "state_rel cfg m s st"
    using op core unfolding state_rel_def core_inv_def by (blast intro: base_state_relI)
  then show ?thesis unfolding setup_rel_def using up idle pds objs caps by blast
qed
section \<open>What the C functions do to the monitor's tables\<close>

definition c_init :: "agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_init m s = dedicated_heap_agentic_monitor_C_update (upd_fun m (object_count_C_update (\<lambda>_. 0)))
    (dedicated_heap_agentic_monitor_C_update (upd_fun m (pd_count_C_update (\<lambda>_. 0))) s)"

definition c_add_pd :: "agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_add_pd m s = dedicated_heap_agentic_monitor_C_update (upd_fun m (pd_count_C_update (\<lambda>n. n + 1))) s"

definition c_new_object ::
  "32 signed word \<Rightarrow> 64 word \<Rightarrow> 64 word \<Rightarrow> 32 word \<Rightarrow> agentic_object_C \<Rightarrow> agentic_object_C" where
  "c_new_object kind label clearance server old = agentic_object_C kind label
    (if kind = AGENTIC_KIND_SANITISER then -1 else clearance) server
    (if kind = AGENTIC_KIND_BUFFER \<and> server \<noteq> 0xFFFFFFFF then Arrays.update (mapped_C old) (unat server) 1
     else mapped_C old) (badge_used_C old) (badge_first_C old) (badge_last_C old)"

definition c_add_object :: "agentic_monitor_C ptr \<Rightarrow> 32 signed word \<Rightarrow> 64 word \<Rightarrow> 64 word \<Rightarrow> 32 word \<Rightarrow>
    lifted_globals \<Rightarrow> lifted_globals" where
  "c_add_object m kind label clearance server s =
    dedicated_heap_agentic_monitor_C_update (upd_fun m (object_count_C_update (\<lambda>n. n + 1)))
      (heap_agentic_object_C_update (\<lambda>h. h(obj_ptr m (obj_cnt s m) :=
        c_new_object kind label clearance server (h (obj_ptr m (obj_cnt s m))))) s)"

lemma unused_pd_frames [simp]:
  "unused_pd (heap_agentic_pd_C (dedicated_heap_agentic_monitor_C_update f s) p) = unused_pd (heap_agentic_pd_C s p)"
  "unused_pd (heap_agentic_pd_C (heap_agentic_object_C_update g s) p) = unused_pd (heap_agentic_pd_C s p)"
  by (simp_all add: unused_pd_def heap_agentic_pd_C_def)

lemma c_init_frames [simp]:
  "mon_valid (c_init m s) m = mon_valid s m" "pd_cnt (c_init m s) m = 0" "obj_cnt (c_init m s) m = 0"
  "phantom_machine_state_'' (c_init m s) = phantom_machine_state_'' s"
  "heap_agentic_object_C (c_init m s) = heap_agentic_object_C s"
  "unused_pd (heap_agentic_pd_C (c_init m s) p) = unused_pd (heap_agentic_pd_C s p)"
  by (simp_all add: c_init_def heap_agentic_monitor_C_def upd_fun_def)

lemma c_add_pd_frames [simp]:
  "mon_valid (c_add_pd m s) m = mon_valid s m"
  "pd_cnt (c_add_pd m s) m = pd_cnt s m + 1" "obj_cnt (c_add_pd m s) m = obj_cnt s m"
  "phantom_machine_state_'' (c_add_pd m s) = phantom_machine_state_'' s"
  "heap_agentic_object_C (c_add_pd m s) = heap_agentic_object_C s"
  "unused_pd (heap_agentic_pd_C (c_add_pd m s) p) = unused_pd (heap_agentic_pd_C s p)"
  by (simp_all add: c_add_pd_def)

lemma c_add_object_frames [simp]:
  "mon_valid (c_add_object m kind label clearance server s) m = mon_valid s m"
  "pd_cnt (c_add_object m kind label clearance server s) m = pd_cnt s m"
  "obj_cnt (c_add_object m kind label clearance server s) m = obj_cnt s m + 1"
  "phantom_machine_state_'' (c_add_object m kind label clearance server s) = phantom_machine_state_'' s"
  "unused_pd (heap_agentic_pd_C (c_add_object m kind label clearance server s) p) = unused_pd (heap_agentic_pd_C s p)"
  by (simp_all add: c_add_object_def)

lemma c_add_object_objs:
  assumes "obj_cnt s m < 32" "ob < 32"
  shows "get_c_obj (c_add_object m kind label clearance server s) m ob =
    (if ob = obj_cnt s m then c_new_object kind label clearance server (get_c_obj s m ob) else get_c_obj s m ob)"
  using obj_ptr_eq_iff[OF assms(2,1), of m] by (simp add: c_add_object_def)

lemma agentic_init'_does:
  assumes "mon_valid s m"
  shows "agentic_init' m \<bullet> s \<lbrace> \<lambda>Res r s'. s' = c_init m s \<rbrace>"
  unfolding agentic_init'_def c_init_def
  by runs_to_vcg (use mon_validD(1)[OF assms] in simp_all)

lemma agentic_add_pd'_does:
  assumes "mon_valid s m"
  shows "agentic_add_pd' m \<bullet> s \<lbrace> \<lambda>Res r s'.
    if pd_cnt s m < 16 then r = 1 \<and> s' = c_add_pd m s else r = 0 \<and> s' = s \<rbrace>"
  unfolding agentic_add_pd'_def c_add_pd_def
  by runs_to_vcg (use mon_validD(1)[OF assms] in \<open>simp_all add: not_le\<close>)

text \<open>
  The C code does not check the kind. A kind outside the enumeration would be stored as it is, so the
  theorems about new objects assume a named one.
\<close>

definition named_kind :: "int \<Rightarrow> bool" where
  "named_kind k \<equiv> k \<in> sint ` {AGENTIC_KIND_BUFFER, AGENTIC_KIND_STORE, AGENTIC_KIND_TOOL, AGENTIC_KIND_SANITISER}"

definition known_server :: "agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> 32 word \<Rightarrow> bool" where
  "known_server m s server \<equiv> server = 0xFFFFFFFF \<or> server < pd_cnt s m"

lemma named_kindD:
  assumes "named_kind k"
  shows "valid_kind_word (word_of_int k)" "k = sint (kw :: 32 signed word) \<longleftrightarrow> word_of_int k = kw"
  using assms unfolding named_kind_def valid_kind_word_def by auto

lemma agentic_add_object'_does:
  assumes mv: "mon_valid s m" and cnt: "pd_cnt s m \<le> 16" and kind: "named_kind kind"
  shows "agentic_add_object' m kind label clearance server \<bullet> s \<lbrace> \<lambda>Res r s'.
    if obj_cnt s m < 32 \<and> known_server m s server
    then r = 1 \<and> s' = c_add_object m (word_of_int kind) label clearance server s else r = 0 \<and> s' = s \<rbrace>"
proof -
  have ob: "obj_cnt s m < 32 \<Longrightarrow> IS_VALID(agentic_object_C) s (obj_ptr m (obj_cnt s m))" by (rule mon_validD(4)[OF mv])
  have srv: "server < 16" if "server < pd_cnt s m" using that cnt by simp
  have eq: "c_new_object (word_of_int kind) label clearance server old = (let new =
      server_C_update (\<lambda>_. server) (clearance_C_update (\<lambda>_. if word_of_int kind = AGENTIC_KIND_SANITISER then -1 else clearance)
        (label_C_update (\<lambda>_. label) (kind_C_update (\<lambda>_. word_of_int kind) old))) in
      if word_of_int kind = AGENTIC_KIND_BUFFER \<and> server \<noteq> 0xFFFFFFFF
      then mapped_C_update (\<lambda>a. Arrays.update a (unat server) 1) new else new)" for old
    by (cases old) (simp add: c_new_object_def Let_def)
  have upd: "dedicated_heap_agentic_monitor_C_update f (heap_agentic_object_C_update g s) =
      dedicated_heap_agentic_monitor_C_update f (heap_agentic_object_C_update h s)" if "g = h" for f g h
    using that by simp
  note un = agentic_add_object'_def named_kindD(2)[OF kind] c_add_object_def eq Let_def known_server_def
  note m = mon_validD(1)[OF mv]
  show ?thesis
  proof (cases "obj_cnt s m < 32")
    case True
    show ?thesis
      unfolding un
      apply (runs_to_vcg (nosplit))
      apply (all \<open>(rule upd, rule ext, simp add: array_ptr_index_obj_ptr[OF True])?\<close>)
      using m ob[OF True] srv True
      apply (simp_all add: not_le not_less array_ptr_index_obj_ptr[OF True])
      apply auto
      done
  next
    case False
    then show ?thesis unfolding un by (runs_to_vcg (nosplit)) (use m in simp_all)
  qed
qed

definition c_set_badges :: "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_set_badges m ob lo hi s = heap_agentic_object_C_update (\<lambda>h. h(obj_ptr m ob :=
    badge_last_C_update (\<lambda>_. hi) (badge_first_C_update (\<lambda>_. lo) (h (obj_ptr m ob))))) s"

lemma c_set_badges_frames [simp]:
  "mon_valid (c_set_badges m ob lo hi s) m = mon_valid s m"
  "pd_cnt (c_set_badges m ob lo hi s) m = pd_cnt s m" "obj_cnt (c_set_badges m ob lo hi s) m = obj_cnt s m"
  "phantom_machine_state_'' (c_set_badges m ob lo hi s) = phantom_machine_state_'' s"
  "unused_pd (heap_agentic_pd_C (c_set_badges m ob lo hi s) p) = unused_pd (heap_agentic_pd_C s p)"
  by (simp_all add: c_set_badges_def)

lemma c_set_badges_objs:
  assumes "x < 32" "ob < 32"
  shows "get_c_obj (c_set_badges m x lo hi s) m ob = (if ob = x
    then badge_last_C_update (\<lambda>_. hi) (badge_first_C_update (\<lambda>_. lo) (get_c_obj s m ob)) else get_c_obj s m ob)"
  using obj_ptr_eq_iff[OF assms(2,1), of m] by (simp add: c_set_badges_def)

definition badges_ok :: "agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> bool" where
  "badges_ok m s ob lo hi \<equiv> ob < obj_cnt s m \<and> lo \<noteq> 0 \<and> lo \<le> hi \<and> hi \<le> 255 \<and>
    kind_C (get_c_obj s m ob) = AGENTIC_KIND_BUFFER"

lemma agentic_set_badges'_does:
  assumes mv: "mon_valid s m" and cnt: "obj_cnt s m \<le> 32"
  shows "agentic_set_badges' m ob lo hi \<bullet> s \<lbrace> \<lambda>Res r s'. if badges_ok m s ob lo hi
    then r = 1 \<and> s' = c_set_badges m ob lo hi s else r = 0 \<and> s' = s \<rbrace>"
proof (cases "ob < obj_cnt s m")
  case True
  then have ob: "ob < 32" using cnt by simp
  show ?thesis
    unfolding agentic_set_badges'_def badges_ok_def c_set_badges_def
    apply runs_to_vcg
    using mon_validD(1)[OF mv] mon_validD(4)[OF mv ob] True ob
    by (auto simp: array_ptr_index_obj_ptr[OF ob] not_le not_less fun_upd_def comp_def)
next
  case False
  then show ?thesis
    unfolding agentic_set_badges'_def badges_ok_def
    by runs_to_vcg (use mon_validD(1)[OF mv] in \<open>auto simp: not_less\<close>)
qed

section \<open>Each function keeps the relation\<close>

lemma less_one_more:
  fixes n x :: "32 word"
  assumes "n < k" "k \<le> 32"
  shows "x < n + 1 \<longleftrightarrow> x < n \<or> x = n" "n + 1 \<le> k"
  using assms by unat_arith+

lemma c_init_rel:
  assumes "before_setup cfg m s"
  shows "setup_rel cfg m (c_init m s) init_state"
proof -
  have b: "mon_valid s m" "c_cfg_ok cfg" "idle_plat (phantom_machine_state_'' s)"
    "\<And>pd. pd < 16 \<Longrightarrow> unused_pd (get_c_pd s m pd)" "\<And>ob. ob < 32 \<Longrightarrow> unused_obj (get_c_obj s m ob)"
    using assms unfolding before_setup_def by blast+
  show ?thesis by (rule setup_relI[OF _ b(2) set_up_init]) (use b in \<open>simp_all add: init_state_def\<close>)
qed

theorem agentic_init'_starts:
  assumes "before_setup cfg m s"
  shows "agentic_init' m \<bullet> s \<lbrace> \<lambda>Res r s'. s' = c_init m s \<and> setup_rel cfg m s' init_state \<rbrace>"
proof -
  have "mon_valid s m" using assms unfolding before_setup_def by blast
  then show ?thesis
    by (rule runs_to_weaken[OF agentic_init'_does]) (auto simp: c_init_rel[OF assms] split: exception_or_result_splits)
qed

lemma setup_rel_parts:
  assumes "setup_rel cfg m s st"
  shows "mon_valid s m" "c_cfg_ok cfg" "pd_cnt s m \<le> 16" "obj_cnt s m \<le> 32"
    and "dom (m_pds st) = insert monitor_pd (c_pd_name cfg ` {pd. pd < pd_cnt s m})"
    and "dom (m_objects st) = c_obj_name cfg ` {ob. ob < obj_cnt s m}"
  using op_state_relD[OF base_state_rel_op[OF state_rel_base[OF setup_relD(1)[OF assms]]]] by blast+

lemma setup_rel_pd:
  assumes rel: "setup_rel cfg m s st" and pd: "pd < pd_cnt s m"
  shows "\<exists>ap. m_pds st (c_pd_name cfg pd) = Some ap \<and> p_taint ap = {} \<and> p_slots ap = 0 \<and> p_running ap"
proof -
  have "pd < 16" using pd setup_rel_parts(3)[OF rel] by simp
  then have "unused_pd (get_c_pd s m pd)" by (rule setup_relD(5)[OF rel])
  then show ?thesis
    using base_state_rel_pdD(5)[OF state_rel_base[OF setup_relD(1)[OF rel]] pd] by (auto simp: unused_pd_def)
qed

lemma setup_rel_obj:
  assumes rel: "setup_rel cfg m s st" and ob: "ob < obj_cnt s m"
  shows "\<exists>ao. m_objects st (c_obj_name cfg ob) = Some ao \<and>
    obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) ob (get_c_obj s m ob) ao"
  by (rule base_state_rel_objD[OF state_rel_base[OF setup_relD(1)[OF rel]] ob]) blast

lemma cfg_names:
  assumes "c_cfg_ok cfg"
  shows "pd < 16 \<Longrightarrow> pd' < 16 \<Longrightarrow> c_pd_name cfg pd = c_pd_name cfg pd' \<longleftrightarrow> pd = pd'"
    and "pd < 16 \<Longrightarrow> c_pd_name cfg pd \<noteq> monitor_pd"
    and "ob < 32 \<Longrightarrow> ob' < 32 \<Longrightarrow> c_obj_name cfg ob = c_obj_name cfg ob' \<longleftrightarrow> ob = ob'"
  using assms unfolding c_cfg_ok_def inj_on_def by blast+

text \<open>A new domain is one that the model creates with no taint and no capabilities.\<close>

lemma c_add_pd_rel:
  assumes rel: "setup_rel cfg m s st" and room: "pd_cnt s m < 16"
  shows "m_pds st (c_pd_name cfg (pd_cnt s m)) = None \<and>
    setup_rel cfg m (c_add_pd m s) (ensure_pd (c_pd_name cfg (pd_cnt s m)) st)"
proof -
  let ?n = "pd_cnt s m" and ?t = "c_add_pd m s"
  let ?p = "c_pd_name cfg ?n"
  let ?st = "ensure_pd ?p st"
  note parts = setup_rel_parts[OF rel] and names = cfg_names[OF setup_rel_parts(2)[OF rel]]
  have less: "x < ?n + 1 \<longleftrightarrow> x < ?n \<or> x = ?n" "?n + 1 \<le> 16" for x
    using less_one_more[OF room] by simp_all
  have lt16: "x < 16" if "x < ?n" for x using that room by simp
  have new: "m_pds st ?p = None"
  proof (rule ccontr)
    assume "m_pds st ?p \<noteq> None"
    then have "?p \<in> insert monitor_pd (c_pd_name cfg ` {pd. pd < ?n})" using parts(5) by blast
    then show False using names(1)[OF room lt16] names(2)[OF room] by auto
  qed
  note pds = ensure_pd_new[OF new]
  have set: "{x. x < ?n + 1} = insert ?n {x. x < ?n}" using less(1) by auto
  have "setup_rel cfg m ?t ?st"
  proof (rule setup_relI[OF _ parts(2) set_up_ensure_pd[OF setup_relD(2)[OF rel] names(2)[OF room]]])
    show "dom (m_pds ?st) = insert monitor_pd (c_pd_name cfg ` {pd. pd < pd_cnt ?t m})"
      unfolding pds c_add_pd_frames set using parts(5) by auto
    show "\<exists>ap. m_pds ?st (c_pd_name cfg pd) = Some ap \<and> p_taint ap = {} \<and> p_slots ap = 0 \<and> p_running ap"
      if "pd < pd_cnt ?t m" for pd
      using that setup_rel_pd[OF rel, of pd] less(1) unfolding pds by (cases "c_pd_name cfg pd = ?p") auto
    show "\<exists>ao. m_objects ?st (c_obj_name cfg ob) = Some ao \<and>
        obj_rel cfg (phantom_machine_state_'' ?t) (pd_cnt ?t m) ob (get_c_obj ?t m ob) ao" if "ob < obj_cnt ?t m" for ob
    proof -
      obtain ao where ao: "m_objects st (c_obj_name cfg ob) = Some ao"
        "obj_rel cfg (phantom_machine_state_'' s) ?n ob (get_c_obj s m ob) ao"
        using setup_rel_obj[OF rel, of ob] \<open>ob < obj_cnt ?t m\<close> by auto
      have out: "?p \<notin> o_mapped ao"
      proof
        assume "?p \<in> o_mapped ao"
        moreover have "o_mapped ao \<subseteq> c_pd_name cfg ` {pd. pd < ?n}" using ao(2) unfolding obj_rel_def by blast
        ultimately obtain q where "q < ?n" "?p = c_pd_name cfg q" by blast
        then show False using names(1)[OF room lt16] by auto
      qed
      have beyond: "?n \<le> x" if "?n + 1 \<le> x" for x using that less(1)[of x] by (simp add: not_less[symmetric])
      have "obj_rel cfg (phantom_machine_state_'' s) (?n + 1) ob (get_c_obj s m ob) ao"
        using ao(2) out beyond order_refl[of ?n] room unfolding obj_rel_def less(1) set
        by (elim conjE, intro conjI) (assumption | blast)+
      then show ?thesis using ao(1) by simp
    qed
  qed (use parts less(2) setup_relD(4-7)[OF rel] in simp_all)
  then show ?thesis using new by blast
qed

theorem agentic_add_pd'_refines:
  assumes rel: "setup_rel cfg m s st" and room: "pd_cnt s m < 16"
  shows "agentic_add_pd' m \<bullet> s \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = c_add_pd m s \<and>
    m_pds st (c_pd_name cfg (pd_cnt s m)) = None \<and>
    setup_rel cfg m s' (ensure_pd (c_pd_name cfg (pd_cnt s m)) st) \<rbrace>"
  using c_add_pd_rel[OF assms] room
  by (auto intro!: runs_to_weaken[OF agentic_add_pd'_does[OF setup_rel_parts(1)[OF rel]]] split: exception_or_result_splits)

theorem agentic_add_pd'_full:
  assumes "mon_valid s m" "\<not> pd_cnt s m < 16"
  shows "agentic_add_pd' m \<bullet> s \<lbrace> \<lambda>Res r s'. r = 0 \<and> s' = s \<rbrace>"
  using assms(2) by (auto intro!: runs_to_weaken[OF agentic_add_pd'_does[OF assms(1)]] split: exception_or_result_splits)

text \<open>
  The object that the model registers. It has the contents that the memory had before, because
  nothing in the set-up wipes it. The fields that the C monitor has no counterpart for are those of
  @{const a_store}.
\<close>

definition new_object :: "c_cfg \<Rightarrow> plat_state \<Rightarrow> 32 word \<Rightarrow> 32 signed word \<Rightarrow> 64 word \<Rightarrow> 64 word \<Rightarrow> 32 word \<Rightarrow> obj_state" where
  "new_object cfg ps ob kind label clearance server = a_store\<lparr>o_name := c_obj_name cfg ob, o_kind := to_kind kind,
    o_label := bits_to_label (c_lbl_name cfg) label,
    o_clearance := to_clearance (c_lbl_name cfg) (to_kind kind) clearance,
    o_server := to_server (c_pd_name cfg) server, o_contents := plat_contents ps ob\<rparr>"

lemma c_add_object_rel:
  assumes rel: "setup_rel cfg m s st" and room: "obj_cnt s m < 32"
    and kind: "named_kind kind" and server: "known_server m s server"
  shows "\<exists>st'. add_object (new_object cfg (phantom_machine_state_'' s) (obj_cnt s m) (word_of_int kind) label clearance server) st =
      Some st' \<and> setup_rel cfg m (c_add_object m (word_of_int kind) label clearance server s) st'"
proof -
  let ?n = "obj_cnt s m" and ?k = "word_of_int kind :: 32 signed word" and ?ps = "phantom_machine_state_'' s"
  let ?t = "c_add_object m ?k label clearance server s" and ?x = "c_obj_name cfg ?n"
  let ?new = "new_object cfg ?ps ?n ?k label clearance server"
  note parts = setup_rel_parts[OF rel] and names = cfg_names[OF setup_rel_parts(2)[OF rel]]
  note idle = setup_relD(4)[OF rel] and vk = named_kindD(1)[OF kind]
  have less: "x < ?n + 1 \<longleftrightarrow> x < ?n \<or> x = ?n" "?n + 1 \<le> 32" for x
    using less_one_more[OF room] by simp_all
  have lt32: "x < 32" if "x < ?n" for x using that room by simp
  have lt16: "x < 16" if "x < pd_cnt s m" for x using that parts(3) by simp
  have set: "{x. x < ?n + 1} = insert ?n {x. x < ?n}" using less(1) by auto
  have new: "m_objects st ?x = None"
  proof (rule ccontr)
    assume "m_objects st ?x \<noteq> None"
    then have "?x \<in> c_obj_name cfg ` {ob. ob < ?n}" using parts(6) by blast
    then show False using names(3)[OF room lt32] by auto
  qed
  let ?maps = "case o_server ?new of Some srv \<Rightarrow> if o_kind ?new = Buffer then {srv} else {} | None \<Rightarrow> {}"
  let ?ao = "?new\<lparr>o_mapped := ?maps\<rparr>"
  have srv: "o_server ?new = Some q \<Longrightarrow> m_pds st q \<noteq> None" for q
    using server setup_rel_pd[OF rel, of server]
    by (auto simp: new_object_def to_server_def known_server_def split: if_split_asm)
  have clr: "o_kind ?new = Sanitiser \<Longrightarrow> o_clearance ?new = None" and ext: "\<not> o_external ?new"
    and nm: "o_name ?new = ?x" and empty: "o_queue ?new = []" "o_inflight ?new = []" "o_received ?new = []" "o_badges ?new = {}"
    by (simp_all add: new_object_def a_store_def to_clearance_def)
  obtain st' where st': "add_object ?new st = Some st'" "m_objects st' = (m_objects st)(?x \<mapsto> ?ao)"
    "dom (m_pds st') = dom (m_pds st)"
    "\<And>q. q \<noteq> monitor_pd \<Longrightarrow> m_pds st' q = m_pds st q"
    "\<And>cid c. m_caps st' cid = Some c \<Longrightarrow> m_caps st cid = Some c \<or> c_holder c = monitor_pd \<and> c_badge c = None"
  proof -
    obtain mp where mp: "m_pds st monitor_pd = Some mp" using parts(5) by blast
    have same: "(case o_server ?new of Some q \<Rightarrow> ensure_pd q st | None \<Rightarrow> st) = st"
      using srv ensure_pd_known by (auto split: option.split)
    have obj: "?new\<lparr>o_clearance := if o_kind ?new = Sanitiser then None
        else if o_external ?new \<and> o_clearance ?new = None then Some {} else o_clearance ?new,
        o_mapped := ?maps, o_queue := [], o_inflight := [], o_received := []\<rparr> = ?ao"
      using clr ext empty by (cases ?new) auto
    let ?c = "\<lparr>c_id = m_next_id st, c_slot = next_slot st monitor_pd, c_holder = monitor_pd, c_obj = ?x,
      c_rights = all_rights, c_issued = all_rights, c_badge = None, c_parent = None\<rparr>"
    have "add_object ?new st = Some (use_slot monitor_pd (st\<lparr>m_objects := (m_objects st)(?x \<mapsto> ?ao),
        m_caps := (m_caps st)(m_next_id st \<mapsto> ?c), m_originals := (m_originals st)(?x \<mapsto> m_next_id st),
        m_next_id := Suc (m_next_id st)\<rparr>))"
      using new unfolding add_object_def Let_def nm same obj by (simp add: domIff)
    then show ?thesis by (rule that) (use mp in \<open>auto simp: use_slot_def split: if_split_asm\<close>)
  qed
  have obj: "obj_rel cfg ?ps (pd_cnt s m) ?n (c_new_object ?k label clearance server (get_c_obj s m ?n)) ?ao"
  proof -
    have un: "unused_obj (get_c_obj s m ?n)" by (rule setup_relD(6)[OF rel room]) simp
    have m0: "mapped_C (get_c_obj s m ?n).[unat pd] = 0" if "pd < 16" for pd :: "32 word"
      using un that unfolding unused_obj_def by (simp add: word_less_nat_alt)
    have b0: "badge_used_C (get_c_obj s m ?n).[b] = 0" if "b \<le> 255" for b
      using un that unfolding unused_obj_def by simp
    have f0: "badge_first_C (get_c_obj s m ?n) = 0" using un unfolding unused_obj_def by simp
    have buffer: "to_kind ?k = Buffer \<longleftrightarrow> ?k = AGENTIC_KIND_BUFFER"
      and san: "to_kind ?k = Sanitiser \<longleftrightarrow> ?k = AGENTIC_KIND_SANITISER"
      using vk unfolding valid_kind_word_def to_kind_def
      by (auto simp: AGENTIC_KIND_BUFFER_def AGENTIC_KIND_STORE_def AGENTIC_KIND_TOOL_def AGENTIC_KIND_SANITISER_def)
    let ?mp = "mapped_C (c_new_object ?k label clearance server (get_c_obj s m ?n))"
    have maps: "?maps = (if ?k = AGENTIC_KIND_BUFFER \<and> server \<noteq> 0xFFFFFFFF then {c_pd_name cfg server} else {})"
      using buffer by (simp add: new_object_def to_server_def)
    have srv16: "server \<noteq> 0xFFFFFFFF \<Longrightarrow> server < pd_cnt s m \<and> server < 16"
      using server lt16 unfolding known_server_def by blast
    have mapped: "?mp.[unat pd] = (if ?k = AGENTIC_KIND_BUFFER \<and> server \<noteq> 0xFFFFFFFF \<and> pd = server then 1 else 0)"
      if "pd < 16" for pd
      using m0[OF that] that srv16 by (auto simp: c_new_object_def word_less_nat_alt)
    have m1: "o_mapped ?ao \<subseteq> c_pd_name cfg ` {pd. pd < pd_cnt s m}" using maps srv16 by auto
    have m2: "c_pd_name cfg pd \<in> o_mapped ?ao \<longleftrightarrow> ?mp.[unat pd] \<noteq> 0" if "pd < pd_cnt s m" for pd
      using mapped[OF lt16[OF that]] maps srv16 names(1)[OF lt16[OF that]] by auto
    have m3: "?mp.[unat pd] = 0" if "pd_cnt s m \<le> pd" "pd < 16" for pd
      using mapped[OF that(2)] srv16 that(1) by auto
    have fields: "kind_C (c_new_object ?k label clearance server (get_c_obj s m ?n)) = ?k"
      "label_C (c_new_object ?k label clearance server (get_c_obj s m ?n)) = label"
      "clearance_C (c_new_object ?k label clearance server (get_c_obj s m ?n)) =
        (if ?k = AGENTIC_KIND_SANITISER then -1 else clearance)"
      "server_C (c_new_object ?k label clearance server (get_c_obj s m ?n)) = server"
      "badge_used_C (c_new_object ?k label clearance server (get_c_obj s m ?n)) = badge_used_C (get_c_obj s m ?n)"
      "badge_first_C (c_new_object ?k label clearance server (get_c_obj s m ?n)) = 0"
      using f0 by (simp_all add: c_new_object_def)
    have model: "o_kind ?ao = to_kind ?k" "o_label ?ao = bits_to_label (c_lbl_name cfg) label"
      "o_clearance ?ao = to_clearance (c_lbl_name cfg) (to_kind ?k) (if ?k = AGENTIC_KIND_SANITISER then -1 else clearance)"
      "o_server ?ao = to_server (c_pd_name cfg) server" "o_contents ?ao = plat_contents ?ps ?n"
      "o_queue ?ao = plat_queue ?ps ?n" "o_inflight ?ao = plat_inflight ?ps ?n" "o_badges ?ao = {}"
      "o_selected_by ?ao = {}"
      using idle room by (simp_all add: new_object_def a_store_def to_clearance_def san idle_plat_def)
    show ?thesis
      unfolding obj_rel_def fields model
      by (intro conjI vk m1 allI impI refl m2 m3) (use san server b0 in \<open>simp_all add: known_server_def\<close>)
  qed
  have "setup_rel cfg m ?t st'"
  proof (rule setup_relI[OF _ parts(2) set_up_add_object[OF setup_relD(2)[OF rel] st'(1)]])
    show "dom (m_objects st') = c_obj_name cfg ` {ob. ob < obj_cnt ?t m}"
      unfolding st'(2) c_add_object_frames set using parts(6) by auto
    show "\<exists>ao. m_objects st' (c_obj_name cfg ob) = Some ao \<and>
        obj_rel cfg (phantom_machine_state_'' ?t) (pd_cnt ?t m) ob (get_c_obj ?t m ob) ao" if "ob < obj_cnt ?t m" for ob
    proof (cases "ob = ?n")
      case True
      then show ?thesis using obj st'(2) by (simp add: c_add_object_objs[OF room room])
    next
      case False
      then have ob: "ob < ?n" using that less(1) by simp
      then show ?thesis
        using setup_rel_obj[OF rel ob] names(3)[OF lt32[OF ob] room] False st'(2)
        by (simp add: c_add_object_objs[OF room lt32[OF ob]])
    qed
    show "\<exists>ap. m_pds st' (c_pd_name cfg pd) = Some ap \<and> p_taint ap = {} \<and> p_slots ap = 0 \<and> p_running ap"
      if "pd < pd_cnt ?t m" for pd
      using that setup_rel_pd[OF rel, of pd] st'(4)[OF names(2)[OF lt16]] by simp
    show "unused_obj (get_c_obj ?t m ob)" if "ob < 32" "obj_cnt ?t m \<le> ob" for ob
    proof -
      have "?n \<le> ob \<and> ob \<noteq> ?n" using that(2) less(1)[of ob] by (auto simp: not_less[symmetric])
      then show ?thesis using setup_relD(6)[OF rel that(1)] by (simp add: c_add_object_objs[OF room that(1)])
    qed
    show "c_holder c = monitor_pd \<and> c_badge c = None" if "m_caps st' cid = Some c" for cid c
      using st'(5)[OF that] setup_relD(7)[OF rel] by blast
  qed (use parts less(2) st'(3) setup_relD(4,5)[OF rel] in simp_all)
  then show ?thesis using st'(1) by blast
qed

theorem agentic_add_object'_refines:
  assumes rel: "setup_rel cfg m s st" and room: "obj_cnt s m < 32"
    and kind: "named_kind kind" and server: "known_server m s server"
  shows "agentic_add_object' m kind label clearance server \<bullet> s \<lbrace> \<lambda>Res r s'. r = 1 \<and>
    s' = c_add_object m (word_of_int kind) label clearance server s \<and>
    (\<exists>st'. add_object (new_object cfg (phantom_machine_state_'' s) (obj_cnt s m) (word_of_int kind) label clearance server) st =
        Some st' \<and> setup_rel cfg m s' st') \<rbrace>"
  using c_add_object_rel[OF assms] room server
  by (auto intro!: runs_to_weaken[OF agentic_add_object'_does[OF setup_rel_parts(1,3)[OF rel] kind]]
      split: exception_or_result_splits)

theorem agentic_add_object'_refused:
  assumes "mon_valid s m" "pd_cnt s m \<le> 16" "named_kind kind" and "\<not> obj_cnt s m < 32 \<or> \<not> known_server m s server"
  shows "agentic_add_object' m kind label clearance server \<bullet> s \<lbrace> \<lambda>Res r s'. r = 0 \<and> s' = s \<rbrace>"
  using assms(4)
  by (auto intro!: runs_to_weaken[OF agentic_add_object'_does[OF assms(1-3)]] split: exception_or_result_splits)

lemma c_set_badges_rel:
  assumes rel: "setup_rel cfg m s st" and ok: "badges_ok m s ob lo hi"
  shows "setup_rel cfg m (c_set_badges m ob lo hi s) (select_by (c_obj_name cfg ob) (badge_range lo hi) st)"
proof -
  let ?t = "c_set_badges m ob lo hi s" and ?x = "c_obj_name cfg ob"
  let ?st = "select_by ?x (badge_range lo hi) st"
  note parts = setup_rel_parts[OF rel] and names = cfg_names[OF setup_rel_parts(2)[OF rel]]
  have ob: "ob < obj_cnt s m" and kind: "kind_C (get_c_obj s m ob) = AGENTIC_KIND_BUFFER"
    using ok unfolding badges_ok_def by simp_all
  have lt32: "x < 32" if "x < obj_cnt s m" for x using that parts(4) by simp
  note at = c_set_badges_objs[OF lt32[OF ob]]
  show ?thesis
  proof (rule setup_relI[OF _ parts(2) set_up_select_by[OF setup_relD(2)[OF rel]]])
    show "dom (m_objects ?st) = c_obj_name cfg ` {ob. ob < obj_cnt ?t m}"
    proof -
      have "?x \<in> dom (m_objects st)" using parts(6) ob by blast
      then have "dom (m_objects ?st) = dom (m_objects st)" by auto
      then show ?thesis using parts(6) by simp
    qed
    show "\<exists>ao. m_objects ?st (c_obj_name cfg y) = Some ao \<and>
        obj_rel cfg (phantom_machine_state_'' ?t) (pd_cnt ?t m) y (get_c_obj ?t m y) ao" if "y < obj_cnt ?t m" for y
    proof -
      have y: "y < obj_cnt s m" using that by simp
      obtain ao where ao: "m_objects st (c_obj_name cfg y) = Some ao"
        "obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) y (get_c_obj s m y) ao" using setup_rel_obj[OF rel y] by blast
      show ?thesis
      proof (cases "y = ob")
        case True
        have "obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) ob (get_c_obj ?t m ob)
            (ao\<lparr>o_selected_by := badge_range lo hi\<rparr>)"
          using ao(2) kind unfolding True at[OF lt32[OF ob]] obj_rel_def by simp
        then show ?thesis using ao(1) unfolding True by simp
      next
        case False
        then show ?thesis using ao names(3)[OF lt32[OF y] lt32[OF ob]] by (simp add: at[OF lt32[OF y]])
      qed
    qed
    show "\<exists>ap. m_pds ?st (c_pd_name cfg pd) = Some ap \<and> p_taint ap = {} \<and> p_slots ap = 0 \<and> p_running ap"
      if "pd < pd_cnt ?t m" for pd using that setup_rel_pd[OF rel, of pd] by simp
    show "unused_obj (get_c_obj ?t m y)" if "y < 32" "obj_cnt ?t m \<le> y" for y
      using setup_relD(6)[OF rel that(1)] that(2) ob by (auto simp: at[OF that(1)])
    show "c_holder c = monitor_pd \<and> c_badge c = None" if "m_caps ?st cid = Some c" for cid c
      using that setup_relD(7)[OF rel] by simp
  qed (use parts setup_relD(4,5)[OF rel] in simp_all)
qed

theorem agentic_set_badges'_refines:
  assumes rel: "setup_rel cfg m s st" and ok: "badges_ok m s ob lo hi"
  shows "agentic_set_badges' m ob lo hi \<bullet> s \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = c_set_badges m ob lo hi s \<and>
    setup_rel cfg m s' (select_by (c_obj_name cfg ob) (badge_range lo hi) st) \<rbrace>"
  using c_set_badges_rel[OF assms] ok
  by (auto intro!: runs_to_weaken[OF agentic_set_badges'_does[OF setup_rel_parts(1,4)[OF rel]]] split: exception_or_result_splits)

theorem agentic_set_badges'_refused:
  assumes "mon_valid s m" "obj_cnt s m \<le> 32" "\<not> badges_ok m s ob lo hi"
  shows "agentic_set_badges' m ob lo hi \<bullet> s \<lbrace> \<lambda>Res r s'. r = 0 \<and> s' = s \<rbrace>"
  using assms(3)
  by (auto intro!: runs_to_weaken[OF agentic_set_badges'_does[OF assms(1,2)]] split: exception_or_result_splits)

section \<open>Any sequence of set-up calls\<close>

text \<open>Without the generators for quickcheck, whose equations Isabelle does not prove.\<close>

datatype (plugins only: code) setup_request = Add_PD | Add_Object int "64 word" "64 word" "32 word" |
  Set_Badges "32 word" "32 word" "32 word"

primrec setup_call :: "agentic_monitor_C ptr \<Rightarrow> setup_request \<Rightarrow> (unit, 8 word, lifted_globals) spec_monad" where
  "setup_call m Add_PD = agentic_add_pd' m"
| "setup_call m (Add_Object kind label clearance server) = agentic_add_object' m kind label clearance server"
| "setup_call m (Set_Badges ob lo hi) = agentic_set_badges' m ob lo hi"

primrec setup_calls :: "agentic_monitor_C ptr \<Rightarrow> setup_request list \<Rightarrow> (unit, unit, lifted_globals) spec_monad" where
  "setup_calls m [] = return ()"
| "setup_calls m (r # rs) = do { _ \<leftarrow> setup_call m r; setup_calls m rs }"

primrec kind_ok :: "setup_request \<Rightarrow> bool" where
  "kind_ok Add_PD = True"
| "kind_ok (Add_Object kind label clearance server) = named_kind kind"
| "kind_ok (Set_Badges ob lo hi) = True"

text \<open>The state that a call leaves, whether or not the C code accepts it.\<close>

primrec c_setup_call :: "agentic_monitor_C ptr \<Rightarrow> setup_request \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_setup_call m Add_PD s = (if pd_cnt s m < 16 then c_add_pd m s else s)"
| "c_setup_call m (Add_Object kind label clearance server) s = (if obj_cnt s m < 32 \<and> known_server m s server
    then c_add_object m (word_of_int kind) label clearance server s else s)"
| "c_setup_call m (Set_Badges ob lo hi) s = (if badges_ok m s ob lo hi then c_set_badges m ob lo hi s else s)"

lemma setup_calls_rel:
  assumes "setup_rel cfg m s st" "\<forall>r \<in> set rs. kind_ok r"
  shows "\<exists>st'. setup_rel cfg m (fold (c_setup_call m) rs s) st'"
  using assms
proof (induction rs arbitrary: s st)
  case (Cons r rs)
  have "\<exists>st'. setup_rel cfg m (c_setup_call m r s) st'"
    using Cons.prems c_add_pd_rel[OF Cons.prems(1)] c_add_object_rel[OF Cons.prems(1)] c_set_badges_rel[OF Cons.prems(1)]
    by (cases r) (auto split: if_split, blast+)
  then show ?case using Cons.IH Cons.prems(2) by auto
qed auto

section \<open>The platform when the monitor starts to wait for requests\<close>

text \<open>
  The boot task is what creates the domains, starts the monitor and maps each buffer for its own
  server: seL4's capDL loader, and then start.c. Some of this happens after the set-up. So the state of the
  platform when the monitor starts to wait for its first request is not the one that the set-up
  started from. The set-up assumes nothing about the platform, and makes no platform call.
\<close>

definition put_plat :: "plat_state \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "put_plat ps s = s\<lparr>phantom_machine_state_'' := ps\<rparr>"

definition zeroed :: "c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "zeroed cfg m s \<equiv> mon_valid s m \<and> c_cfg_ok cfg \<and>
    (\<forall>pd < 16. unused_pd (get_c_pd s m pd)) \<and> (\<forall>ob < 32. unused_obj (get_c_obj s m ob))"

text \<open>
  What the boot task has to ensure before the monitor waits: no domain is suspended, no message is
  waiting, and no domain apart from a buffer's own server has the buffer mapped. It covers only the
  domains and objects that were added.
\<close>

definition ready_plat :: "agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> plat_state \<Rightarrow> bool" where
  "ready_plat m s ps \<equiv> (\<forall>pd < pd_cnt s m. plat_running ps pd) \<and>
    (\<forall>ob < obj_cnt s m. plat_queue ps ob = [] \<and> plat_inflight ps ob = [] \<and>
      (\<forall>pd < pd_cnt s m. to_kind (kind_C (get_c_obj s m ob)) = Buffer \<and> pd \<noteq> server_C (get_c_obj s m ob) \<longrightarrow>
        plat_access ps ob pd = 0))"

lemma put_plat_frames [simp]:
  "mon_valid (put_plat ps s) m = mon_valid s m"
  "heap_agentic_monitor_C (put_plat ps s) = heap_agentic_monitor_C s"
  "heap_agentic_pd_C (put_plat ps s) = heap_agentic_pd_C s"
  "heap_agentic_object_C (put_plat ps s) = heap_agentic_object_C s"
  "heap_agentic_cap_C (put_plat ps s) = heap_agentic_cap_C s"
  "phantom_machine_state_'' (put_plat ps s) = ps"
  by (simp_all add: put_plat_def mon_valid_def heap_agentic_monitor_C_def heap_agentic_pd_C_def)

lemma put_plat_same: "put_plat (phantom_machine_state_'' s) s = s"
  by (simp add: put_plat_def)

lemma put_plat_objects:
  "heap_agentic_object_C_update f (s\<lparr>phantom_machine_state_'' := ps\<rparr>) =
    (heap_agentic_object_C_update f s)\<lparr>phantom_machine_state_'' := ps\<rparr>"
  by simp

lemma c_setup_call_put_plat: "c_setup_call m r (put_plat ps s) = put_plat ps (c_setup_call m r s)"
proof -
  have "c_add_pd m (put_plat ps s) = put_plat ps (c_add_pd m s)"
    "c_add_object m k l c sv (put_plat ps s) = put_plat ps (c_add_object m k l c sv s)"
    "c_set_badges m ob lo hi (put_plat ps s) = put_plat ps (c_set_badges m ob lo hi s)" for k l c sv ob lo hi
    unfolding put_plat_def c_add_pd_def c_add_object_def c_set_badges_def put_plat_objects by simp_all
  then show ?thesis by (cases r) (auto simp: known_server_def badges_ok_def)
qed

lemma c_setup_calls_put_plat: "fold (c_setup_call m) rs (put_plat ps s) = put_plat ps (fold (c_setup_call m) rs s)"
  by (induction rs arbitrary: s) (simp_all add: c_setup_call_put_plat)

lemma c_init_put_plat: "c_init m (put_plat ps s) = put_plat ps (c_init m s)"
  by (simp add: c_init_def put_plat_def)

lemma setup_calls_does:
  assumes "mon_valid s m" "pd_cnt s m \<le> 16" "obj_cnt s m \<le> 32" "\<forall>r \<in> set rs. kind_ok r"
  shows "setup_calls m rs \<bullet> s \<lbrace> \<lambda>Res _ s'. s' = fold (c_setup_call m) rs s \<rbrace>"
  using assms
proof (induction rs arbitrary: s)
  case Nil
  then show ?case unfolding setup_calls.simps by runs_to_vcg
next
  case (Cons r rs)
  let ?t = "c_setup_call m r s"
  have call: "setup_call m r \<bullet> s \<lbrace> \<lambda>Res _ s'. s' = ?t \<rbrace>"
    using Cons.prems
    by (cases r) (auto intro!: runs_to_weaken[OF agentic_add_pd'_does] runs_to_weaken[OF agentic_add_object'_does]
        runs_to_weaken[OF agentic_set_badges'_does] split: exception_or_result_splits if_split_asm)
  have t: "mon_valid ?t m" "pd_cnt ?t m \<le> 16" "obj_cnt ?t m \<le> 32"
    using Cons.prems(1-3) less_one_more(2)[of "pd_cnt s m" 16] less_one_more(2)[of "obj_cnt s m" 32] by (cases r; simp)+
  show ?case
    unfolding setup_calls.simps
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF call])
    using Cons.IH[OF t] Cons.prems(4) apply (auto split: exception_or_result_splits)
    done
qed

text \<open>The relation reads only part of the platform's state while no domain has used a slot.\<close>

lemma state_rel_put_plat:
  assumes rel: "state_rel cfg m (put_plat old s) st"
    and slots: "\<And>pd. pd < pd_cnt s m \<Longrightarrow> slots_C (get_c_pd s m pd) = 0"
    and run: "\<And>pd. pd < pd_cnt s m \<Longrightarrow> plat_running ps pd = plat_running old pd"
    and ob: "\<And>ob. ob < obj_cnt s m \<Longrightarrow> plat_contents ps ob = plat_contents old ob \<and>
      plat_queue ps ob = plat_queue old ob \<and> plat_inflight ps ob = plat_inflight old ob"
    and access: "\<And>ob pd. ob < obj_cnt s m \<Longrightarrow> pd < pd_cnt s m \<Longrightarrow>
      to_kind (kind_C (get_c_obj s m ob)) = Buffer \<Longrightarrow> pd \<noteq> server_C (get_c_obj s m ob) \<Longrightarrow> plat_access ps ob pd = 0"
  shows "state_rel cfg m (put_plat ps s) st"
proof -
  have none: "\<not> (1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m p))" if "p < pd_cnt s m" for p sl
    unfolding slots[OF that] by (metis linorder_not_less word_gt_0 word_le_0_iff zero_neq_one)
  have kernel: "kernel_rel {} m (put_plat ps s)"
    unfolding kernel_rel_def Let_def using none access slots by (auto simp: c_memory_rights_def)
  have pd: "pd_rel cfg ps b p c ap = pd_rel cfg old b p c ap" if "p < pd_cnt s m" for b p c ap
    unfolding pd_rel_def using run[OF that] by simp
  have obj: "obj_rel cfg ps n x c ao = obj_rel cfg old n x c ao" if "x < obj_cnt s m" for n x c ao
    unfolding obj_rel_def using ob[OF that] by simp
  have op: "op_state_rel cfg m {} {} (put_plat old s) st" by (rule base_state_rel_op[OF state_rel_base[OF rel]])
  have "op_state_rel cfg m {} {} (put_plat ps s) st"
    using op none kernel unfolding op_state_rel_def put_plat_frames
    by (elim conjE, intro conjI) (assumption | simp add: pd obj)+
  then show ?thesis using rel unfolding state_rel_def base_state_rel_def by blast
qed

text \<open>The state that the calls leave, for any platform that is ready afterwards.\<close>

lemma start_state_rel:
  assumes start: "zeroed cfg m s" and kinds: "\<forall>r \<in> set rs. kind_ok r"
  defines "t \<equiv> fold (c_setup_call m) rs (c_init m s)"
  shows "phantom_machine_state_'' t = phantom_machine_state_'' s"
    and "ready_plat m t ps \<Longrightarrow> \<exists>st. set_up st \<and> state_rel cfg m (put_plat ps t) st"
proof -
  let ?t = "fold (c_setup_call m) rs (c_init m s)"
  have plat: "phantom_machine_state_'' (fold (c_setup_call m) rs t) = phantom_machine_state_'' t" for t
  proof (induction rs arbitrary: t)
    case (Cons r rs)
    then show ?case by (cases r) simp_all
  qed simp
  have pds: "unused_pd (heap_agentic_pd_C (fold (c_setup_call m) rs t) p) = unused_pd (heap_agentic_pd_C t p)" for t p
  proof (induction rs arbitrary: t)
    case (Cons r rs)
    then show ?case by (cases r) simp_all
  qed simp
  have ready: "\<exists>st. set_up st \<and> state_rel cfg m (put_plat ps ?t) st" if r: "ready_plat m ?t ps" for ps
  proof -
    define old where "old = ps\<lparr>plat_running := \<lambda>_. True, plat_queue := \<lambda>_. [], plat_inflight := \<lambda>_. [], plat_access := \<lambda>_ _. 0\<rparr>"
    have b: "before_setup cfg m (put_plat old s)"
      using start unfolding before_setup_def zeroed_def by (simp add: idle_plat_def old_def)
    obtain st where "setup_rel cfg m (put_plat old ?t) st"
      using setup_calls_rel[OF c_init_rel[OF b] kinds] by (auto simp: c_init_put_plat c_setup_calls_put_plat)
    then have st: "set_up st" "state_rel cfg m (put_plat old ?t) st" using setup_relD(1,2) by blast+
    have cnt: "pd_cnt ?t m \<le> 16"
      using op_state_relD(7)[OF base_state_rel_op[OF state_rel_base[OF st(2)]]] by simp
    have slots: "slots_C (get_c_pd ?t m pd) = 0" if "pd < pd_cnt ?t m" for pd
    proof -
      have "pd < 16" using that cnt by simp
      then have "unused_pd (get_c_pd ?t m pd)" using start unfolding zeroed_def by (simp add: pds)
      then show ?thesis by (simp add: unused_pd_def)
    qed
    have "state_rel cfg m (put_plat ps ?t) st"
      by (rule state_rel_put_plat[OF st(2) slots]) (use r in \<open>auto simp: ready_plat_def old_def\<close>)
    then show ?thesis using st(1) by blast
  qed
  show "phantom_machine_state_'' t = phantom_machine_state_'' s" unfolding t_def by (simp add: plat)
  show "\<exists>st. set_up st \<and> state_rel cfg m (put_plat ps t) st" if "ready_plat m t ps"
    using ready that unfolding t_def by blast
qed

text \<open>
  The monitor starts from zeroed memory. The caller adds domains, objects and badges in any order, and
  some of those calls may be refused. The platform can be in any state meanwhile, and afterwards in any
  state that is ready. The monitor then satisfies @{const state_rel} with an abstract state that the
  model can reach.
\<close>

theorem start_establishes_state_rel:
  assumes start: "zeroed cfg m s" and kinds: "\<forall>r \<in> set rs. kind_ok r"
  shows "(do { _ \<leftarrow> agentic_init' m; setup_calls m rs }) \<bullet> s
    \<lbrace> \<lambda>Res _ s'. s' = fold (c_setup_call m) rs (c_init m s) \<and> phantom_machine_state_'' s' = phantom_machine_state_'' s \<and>
      (\<forall>ps. ready_plat m s' ps \<longrightarrow> (\<exists>st. reachable st \<and> state_rel cfg m (put_plat ps s') st)) \<rbrace>"
proof -
  let ?t = "fold (c_setup_call m) rs (c_init m s)"
  have mv: "mon_valid s m" using start unfolding zeroed_def by blast
  have run: "(do { _ \<leftarrow> agentic_init' m; setup_calls m rs }) \<bullet> s \<lbrace> \<lambda>Res _ s'. s' = ?t \<rbrace>"
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF agentic_init'_does[OF mv]])
    using setup_calls_does[OF _ _ _ kinds, of "c_init m s"] mv apply (auto split: exception_or_result_splits)
    done
  show ?thesis
    by (rule runs_to_weaken[OF run]) (use start_state_rel[OF start kinds] set_up_reachable in \<open>fastforce split: exception_or_result_splits\<close>)
qed

section \<open>A set-up from start to finish\<close>

text \<open>
  A zeroed monitor at a fixed address. The caller adds a client and a server, then a buffer and a
  sanitiser that the server provides. The badges 1 to 8 select the buffer. The monitor can then issue
  the sanitiser to the client with badge 9. It denies badge 5, because the client does not have the
  buffer.
\<close>

definition z_plat :: plat_state where
  "z_plat \<equiv> \<lparr>plat_ok = True, plat_can_stop = True, plat_running = \<lambda>_. False, plat_contents = \<lambda>_. ''old'', plat_queue = \<lambda>_. [],
    plat_inflight = \<lambda>_. [], plat_access = \<lambda>_ _. 0, plat_caps = \<lambda>_ _. None\<rparr>"

text \<open>The boot task has filled the buffer, started the domains and mapped the buffer for its server.\<close>

definition z_ready :: plat_state where
  "z_ready \<equiv> z_plat\<lparr>plat_running := \<lambda>_. True, plat_contents := \<lambda>_. ''new'',
    plat_access := \<lambda>ob pd. if ob = 0 \<and> pd = 1 then 3 else 0\<rparr>"

definition z_c_state :: lifted_globals where
  "z_c_state \<equiv> undefined\<lparr>phantom_machine_state_'' := z_plat,
    heap_typing := ptr_force_type w_mon undefined,
    heap_agentic_cap_C := \<lambda>_. agentic_cap_C 0 0 0 0 0,
    heap_agentic_object_C := \<lambda>_. agentic_object_C 0 0 0 0 (ARRAY _. 0) (ARRAY _. 0) 0 0,
    dedicated_heap_agentic_pd_C := \<lambda>_. agentic_pd_C 0 0 0 0 (ARRAY _. undefined),
    dedicated_heap_agentic_monitor_C := \<lambda>_. agentic_monitor_C 0 0 (ARRAY _. undefined) (ARRAY _. undefined)\<rparr>"

definition z_calls :: "setup_request list" where
  "z_calls \<equiv> [Add_PD, Add_PD, Add_Object (sint AGENTIC_KIND_BUFFER) 1 (-1) 1, Add_Object (sint AGENTIC_KIND_SANITISER) 0 0 1,
    Set_Badges 0 1 8]"

lemma z_zeroed: "zeroed w_cfg w_mon z_c_state"
proof -
  have "mon_valid z_c_state w_mon" by (rule w_mon_valid[of _ undefined]) (simp add: z_c_state_def)
  then show ?thesis
    unfolding zeroed_def using w_cfg_ok
    by (simp add: z_c_state_def z_plat_def unused_pd_def unused_obj_def heap_agentic_pd_C_def)
qed

lemma z_kinds: "\<forall>r \<in> set z_calls. kind_ok r"
  by (simp add: z_calls_def named_kind_def)

lemma z_after:
  defines "t \<equiv> fold (c_setup_call w_mon) z_calls (c_init w_mon z_c_state)"
  shows "pd_cnt t w_mon = 2" "obj_cnt t w_mon = 2" "phantom_machine_state_'' t = z_plat"
    and "kind_C (get_c_obj t w_mon 1) = AGENTIC_KIND_SANITISER"
    and "badge_used_C (get_c_obj t w_mon 1).[9] = 0" "badge_used_C (get_c_obj t w_mon 1).[5] = 0"
    and "slots_C (get_c_pd t w_mon 0) = 0"
    and "c_has_buffer t w_mon 0 (server_C (get_c_obj t w_mon 1)) 9"
    and "\<not> c_has_buffer t w_mon 0 (server_C (get_c_obj t w_mon 1)) 5"
    and "ready_plat w_mon t z_ready"
proof -
  have z: "phantom_machine_state_'' z_c_state = z_plat" by (simp add: z_c_state_def)
  have "pd < 16 \<Longrightarrow> unused_pd (get_c_pd z_c_state w_mon pd)" "ob < 32 \<Longrightarrow> unused_obj (get_c_obj z_c_state w_mon ob)"
    for pd ob using z_zeroed unfolding zeroed_def by blast+
  from this(1)[of 0] this(2)[of 0] this(2)[of 1]
  have u: "unused_pd (get_c_pd z_c_state w_mon 0)" "unused_obj (get_c_obj z_c_state w_mon 0)"
    "unused_obj (get_c_obj z_c_state w_mon 1)" by simp_all
  let ?u = "c_add_object w_mon AGENTIC_KIND_BUFFER 1 (-1) 1 (c_add_pd w_mon (c_add_pd w_mon (c_init w_mon z_c_state)))"
  let ?v = "c_add_object w_mon AGENTIC_KIND_SANITISER 0 0 1 ?u"
  have v1: "get_c_obj ?v w_mon 1 = c_new_object AGENTIC_KIND_SANITISER 0 0 1 (get_c_obj z_c_state w_mon 1)"
  proof -
    have "get_c_obj ?v w_mon 1 = c_new_object AGENTIC_KIND_SANITISER 0 0 1 (get_c_obj ?u w_mon 1)"
      by (subst c_add_object_objs) simp_all
    moreover have "get_c_obj ?u w_mon 1 = get_c_obj z_c_state w_mon 1" by (subst c_add_object_objs) simp_all
    ultimately show ?thesis by (simp only:)
  qed
  have v0: "get_c_obj ?v w_mon 0 = c_new_object AGENTIC_KIND_BUFFER 1 (-1) 1 (get_c_obj z_c_state w_mon 0)"
  proof -
    have "get_c_obj ?v w_mon 0 = get_c_obj ?u w_mon 0" by (subst c_add_object_objs) simp_all
    moreover have "get_c_obj ?u w_mon 0 = c_new_object AGENTIC_KIND_BUFFER 1 (-1) 1 (get_c_obj z_c_state w_mon 0)"
      by (subst c_add_object_objs) simp_all
    ultimately show ?thesis by (simp only:)
  qed
  have ok: "badges_ok w_mon ?v 0 1 8"
    unfolding badges_ok_def v0 by (simp add: c_new_object_def)
  have t: "t = c_set_badges w_mon 0 1 8 ?v" using ok by (simp add: t_def z_calls_def known_server_def)
  show cnt: "pd_cnt t w_mon = 2" "obj_cnt t w_mon = 2" and "phantom_machine_state_'' t = z_plat"
    unfolding t by (simp_all add: z)
  have "unused_pd (get_c_pd t w_mon 0)" using u(1) unfolding t by simp
  then show "slots_C (get_c_pd t w_mon 0) = 0" by (simp add: unused_pd_def)
  have t1: "get_c_obj t w_mon 1 = c_new_object AGENTIC_KIND_SANITISER 0 0 1 (get_c_obj z_c_state w_mon 1)"
    unfolding t v1[symmetric] by (subst c_set_badges_objs) simp_all
  have t0: "get_c_obj t w_mon 0 = badge_last_C_update (\<lambda>_. 8) (badge_first_C_update (\<lambda>_. 1)
      (c_new_object AGENTIC_KIND_BUFFER 1 (-1) 1 (get_c_obj z_c_state w_mon 0)))"
    unfolding t v0[symmetric] by (subst c_set_badges_objs) simp_all
  show "kind_C (get_c_obj t w_mon 1) = AGENTIC_KIND_SANITISER"
    "badge_used_C (get_c_obj t w_mon 1).[9] = 0" "badge_used_C (get_c_obj t w_mon 1).[5] = 0"
    using u(3) unfolding t1 by (simp_all only: c_new_object_def unused_obj_def) simp_all
  have srv: "server_C (get_c_obj t w_mon 1) = 1" unfolding t1 by (simp add: c_new_object_def)
  have "badge_first_C (get_c_obj t w_mon 1) = 0" using u(3) unfolding t1 by (simp add: c_new_object_def unused_obj_def)
  then have one: "\<not> c_lacks_buffer t w_mon 0 1 b 1" for b unfolding c_lacks_buffer_def Let_def by blast
  have "mapped_C (get_c_obj z_c_state w_mon 0).[unat (0 :: 32 word)] = 0"
    using u(2) unfolding unused_obj_def by (metis unat_0 zero_less_numeral)
  then have zero: "c_lacks_buffer t w_mon 0 1 b 0 \<longleftrightarrow> 1 \<le> b \<and> b \<le> 8" for b
    unfolding c_lacks_buffer_def Let_def t0 by (simp add: c_new_object_def)
  have two: "(\<forall>i < obj_cnt t w_mon. P i) \<longleftrightarrow> P 0 \<and> P 1" for P
    unfolding cnt using word_cases by auto
  show "c_has_buffer t w_mon 0 (server_C (get_c_obj t w_mon 1)) 9"
    "\<not> c_has_buffer t w_mon 0 (server_C (get_c_obj t w_mon 1)) 5"
    unfolding srv c_has_buffer_def two using one zero by simp_all
  have "server_C (get_c_obj t w_mon 0) = 1" unfolding t0 by (simp add: c_new_object_def)
  then show "ready_plat w_mon t z_ready" unfolding ready_plat_def by (auto simp: z_ready_def z_plat_def)
qed

lemma put_plat_has_buffer [simp]: "c_has_buffer (put_plat ps s) m pd sv b = c_has_buffer s m pd sv b"
  by (simp add: c_has_buffer_def c_lacks_buffer_def)

theorem setup_witness:
  "\<exists>cfg m s ps. zeroed cfg m s \<and> (\<forall>r \<in> set z_calls. kind_ok r) \<and>
    (\<forall>pd. \<not> plat_running (phantom_machine_state_'' s) pd) \<and> plat_access ps 0 1 \<noteq> 0 \<and>
    ((do { _ \<leftarrow> agentic_init' m; setup_calls m z_calls }) \<bullet> s \<lbrace> \<lambda>Res _ t. ready_plat m t ps \<and>
      (agentic_declassify' m 0 1 9 \<bullet> (put_plat ps t)
        \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and> (\<exists>st. reachable st \<and> state_rel cfg m s' st) \<rbrace>) \<and>
      (agentic_declassify' m 0 1 5 \<bullet> (put_plat ps t)
        \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_DENIED \<and> (\<exists>st. reachable st \<and> state_rel cfg m s' st) \<rbrace>) \<rbrace>)"
proof -
  let ?t = "fold (c_setup_call w_mon) z_calls (c_init w_mon z_c_state)" and ?s = "z_c_state"
  let ?end = "\<lambda>status b. agentic_declassify' w_mon 0 1 b \<bullet> (put_plat z_ready ?t) \<lbrace> \<lambda>Res r s'. status_C r = status \<and>
      (\<exists>st. reachable st \<and> state_rel w_cfg w_mon s' st) \<rbrace>"
  have issue: "?end AGENTIC_OK 9" if st: "reachable st" "state_rel w_cfg w_mon (put_plat z_ready ?t) st" for st
    by (rule runs_to_weaken[OF agentic_declassify'_refines[OF st(2)]])
      (use reachable_exec[OF st(1)] in \<open>auto simp: z_after z_after[simplified] z_ready_def z_plat_def split: exception_or_result_splits\<close>)
  have deny: "?end AGENTIC_DENIED 5" if st: "reachable st" "state_rel w_cfg w_mon (put_plat z_ready ?t) st" for st
    by (rule runs_to_weaken[OF agentic_declassify'_no_buffer[OF st(2)]])
      (use reachable_exec[OF st(1)] in \<open>auto simp: z_after z_after[simplified] z_ready_def z_plat_def split: exception_or_result_splits\<close>)
  have run: "(do { _ \<leftarrow> agentic_init' w_mon; setup_calls w_mon z_calls }) \<bullet> z_c_state
      \<lbrace> \<lambda>Res _ t. ready_plat w_mon t z_ready \<and> t = ?t \<and> ?end AGENTIC_OK 9 \<and> ?end AGENTIC_DENIED 5 \<rbrace>"
    by (rule runs_to_weaken[OF start_establishes_state_rel[OF z_zeroed z_kinds]])
      (use z_after(10) issue deny in \<open>auto split: exception_or_result_splits\<close>)
  show ?thesis
    apply (rule exI[of _ w_cfg], rule exI[of _ w_mon], rule exI[of _ z_c_state], rule exI[of _ z_ready])
    apply (intro conjI z_zeroed z_kinds)
    subgoal by (simp add: z_c_state_def z_plat_def)
    subgoal by (simp add: z_ready_def)
    subgoal by (rule runs_to_weaken[OF run]) (auto split: exception_or_result_splits)
    done
qed

end
