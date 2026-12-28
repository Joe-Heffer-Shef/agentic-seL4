(*
 * One step of the C monitor is one step of the model (monitor_step in Agentic_Refinement.thy).
 *)

theory Agentic_C_Step
  imports Agentic_seL4.Agentic_Limits Agentic_C_Outcomes Agentic_C_Requests
begin

setup \<open>Cached_Theory_Simproc.init_thy\<close>

text \<open>Simpl has a command of this name, and the model has a right.\<close>

hide_const (open) com.Call

section \<open>The state\<close>

text \<open>
  The memory that core.c works on and the state of the platform, which the C theories keep together
  in \<open>c_mem\<close>, with what each domain has been told or has read, what each tool has acted on and
  what each tool held at the start. core.c holds none of the last three. The kernel, agents and tool servers change them.
\<close>

record c_state =
  c_mem :: lifted_globals
  c_seen :: seen
  c_recv :: "obj_id \<Rightarrow> string list"
  c_resp :: "obj_id \<Rightarrow> string"

abbreviation c_plat :: "c_state \<Rightarrow> plat_state" where "c_plat c \<equiv> phantom_machine_state_'' (c_mem c)"

text \<open>
  A request in the C code, which uses numbers, asks for this request of the model, which uses names.
  It differs from \<open>names\<close> in that it does not look at the state.
\<close>

primrec asks :: "c_cfg \<Rightarrow> request \<Rightarrow> sup_request \<Rightarrow> bool" where
  "asks cf (Grant_Req pd ob rs) q \<longleftrightarrow> pd < 16 \<and> ob < 32 \<and> valid_rights_word rs \<and>
    q = SGrant (c_pd_name cf pd) (c_obj_name cf ob) (bits_to_rights rs)"
| "asks cf (Mint_Req pd ob rs b) q \<longleftrightarrow> pd < 16 \<and> ob < 32 \<and> valid_rights_word rs \<and> b \<le> 255 \<and>
    q = SMint (c_pd_name cf pd) (c_obj_name cf ob) (bits_to_rights rs) (unat b)"
| "asks cf (Narrow_Req pd sl rs) q \<longleftrightarrow> pd < 16 \<and> valid_rights_word rs \<and>
    q = SNarrow (c_pd_name cf pd, unat sl) (bits_to_rights rs)"
| "asks cf (Revoke_Req pd sl) q \<longleftrightarrow> pd < 16 \<and> q = SRevoke (c_pd_name cf pd, unat sl)"
| "asks cf (Taint_Req pd l) q \<longleftrightarrow> pd < 16 \<and> q = STaint (c_pd_name cf pd) (bits_to_label (c_lbl_name cf) l)"
| "asks cf (Declassify_Req pd ob b) q \<longleftrightarrow> pd < 16 \<and> ob < 32 \<and> b \<le> 255 \<and>
    q = SDeclassify (c_pd_name cf pd) (c_obj_name cf ob) (unat b)"

text \<open>
  The supervisor asks for something and the C code ends in one of its outcomes. It can only ask with
  the numbers of the C code. If none of them stands for the request, it cannot send it and nothing happens.
\<close>

definition c_step :: "c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> sys_event \<Rightarrow> c_state \<Rightarrow> c_state \<Rightarrow> bool" where
  "c_step cf m e c c' \<longleftrightarrow> (\<exists>q. e = Ask q \<and>
    (if \<exists>r. asks cf r q
     then \<exists>r rep s. asks cf r q \<and> can_end (request_call m r) (c_mem c) rep s \<and> c' = c\<lparr>c_mem := s\<rparr>
     else c' = c))"

text \<open>
  The limits of the C monitor, which knows at least the first \<open>np\<close> domains and \<open>no\<close> objects. How many
  endpoint capabilities can be live at once is a limit of the platform.
\<close>

definition c_limits :: "c_cfg \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> nat \<Rightarrow> limits" where
  "c_limits cf np no pool = \<lparr>l_doms = c_pd_name cf ` {pd. pd < np}, l_reach = \<lambda>_. c_obj_name cf ` {ob. ob < no},
    l_labels = c_lbl_name cf ` {..<64}, l_slots = 64, l_badge = 255, l_pool = pool\<rparr>"

text \<open>
  The C state stands for \<open>x\<close>, a state of the model and what each domain has observed. \<open>state_rel\<close> need
  not hold for \<open>x\<close> itself. It holds for a state that looks the same to every domain. The model that has
  just booted knows only the domains that serve something, and the C monitor knows them all. Whoever can
  read memory or call a tool already carries its label (\<open>plain\<close>), so an agent's own steps never have to taint it.
\<close>

definition c_rel :: "Agentic_Flow_System.config \<Rightarrow> c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> c_state \<Rightarrow> monitored \<Rightarrow> bool" where
  "c_rel g cf m np no c x \<longleftrightarrow> linked (fst x) (snd x) \<and> cfg (fst x) = g \<and> plat_can_stop (c_plat c) \<and>
    np \<le> pd_cnt (c_mem c) m \<and> no \<le> obj_cnt (c_mem c) m \<and>
    (\<exists>st. state_rel cf m (c_mem c) st \<and> linked st (c_seen c) \<and> cfg st = g \<and> see st (c_seen c) = see_run x) \<and>
    c_recv c = y_recv (see_run x) \<and> c_resp c = y_resp (see_run x) \<and> y_taint (see_run x) monitor_pd = {} \<and>
    Agentic_Authority.plain g (see_run x)"

section \<open>The model's step\<close>

lemma rstep_after:
  assumes "sup_action st q = Some act"
  shows "rstep prog (Ask q) (st, h) = (after act st, h)"
  using assms by (simp add: attempt_def after_def split: option.splits prod.splits)

lemma rstep_none: "sup_action st q = None \<Longrightarrow> rstep prog (Ask q) (st, h) = (st, h)"
  by (simp add: attempt_def)

lemma pd_name_eq:
  assumes "c_cfg_ok cf" "p < 16" "q < 16"
  shows "c_pd_name cf p = c_pd_name cf q \<longleftrightarrow> p = q"
  using assms unfolding c_cfg_ok_def by (auto dest: inj_onD)

lemma obj_name_eq':
  assumes "c_cfg_ok cf" "p < 32" "q < 32"
  shows "c_obj_name cf p = c_obj_name cf q \<longleftrightarrow> p = q"
  using assms unfolding c_cfg_ok_def by (auto dest: inj_onD)

text \<open>The capability in a slot is the same in the C state and in the model.\<close>

lemma cap_in_at:
  assumes rel: "state_rel cf m s st" and wf: "wf_state st" and pd: "pd < 16"
  shows "cap_in cf m s st pd sl cid \<longleftrightarrow> cap_at (m_caps st) (c_pd_name cf pd, unat sl) = Some cid"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  note cok = op_state_relD(3)[OF op]
  show ?thesis
  proof
    assume "cap_in cf m s st pd sl cid"
    then obtain ac where ac: "pd < pd_cnt s m" "m_caps st cid = Some ac" "cap_matches cf st pd sl (get_c_cap s m pd sl) ac"
      unfolding cap_in_def by blast
    then show "cap_at (m_caps st) (c_pd_name cf pd, unat sl) = Some cid"
      unfolding cap_at_iff[OF wf] at_slot_def slot_of_def using pd_name_monitor[OF op ac(1)] by (simp add: cap_matches_def)
  next
    assume "cap_at (m_caps st) (c_pd_name cf pd, unat sl) = Some cid"
    then obtain ac where ac: "m_caps st cid = Some ac" "c_holder ac = c_pd_name cf pd" "c_slot ac = unat sl" "c_holder ac \<noteq> monitor_pd"
      unfolding cap_at_iff[OF wf] at_slot_def slot_of_def by auto
    obtain p k where p: "p < pd_cnt s m" "1 \<le> k" "k \<le> slots_C (get_c_pd s m p)" "live_C (get_c_cap s m p k) \<noteq> 0"
        "cap_matches cf st p k (get_c_cap s m p k) ac"
      by (rule op_state_rel_cap_slot[OF op ac(1,4)])
    have "p < 16" using p(1) op_state_relD(7)[OF op] by simp
    then have "p = pd" using p(5) ac(2) pd_name_eq[OF cok _ pd, of p] unfolding cap_matches_def by metis
    moreover have "k = sl" using p(5) ac(3) by (simp add: cap_matches_def)
    ultimately show "cap_in cf m s st pd sl cid" unfolding cap_in_def using p ac(1) by blast
  qed
qed

lemma asks_names:
  assumes rel: "state_rel cf m s st" and wf: "wf_state st"
    and np: "np \<le> pd_cnt s m" and no: "no \<le> obj_cnt s m"
    and a: "asks cf r q" and fit: "fits g (c_limits cf np no pool) prog (Ask q) (see st h)"
  shows "case sup_action st q of None \<Rightarrow> \<nexists>act. names cf m s st r act | Some act \<Rightarrow> names cf m s st r act"
    and "issues r = Some pd \<Longrightarrow> slots_C (get_c_pd s m pd) < 64"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  note cok = op_state_relD(3)[OF op]
  have np16: "np \<le> 16" using np op_state_relD(7)[OF op] by simp
  have no32: "no \<le> 32" using no op_state_relD(8)[OF op] by simp
  have dom: "pd < pd_cnt s m" if "c_pd_name cf pd \<in> l_doms (c_limits cf np no pool)" "pd < 16" for pd
  proof -
    have "c_pd_name cf pd \<in> c_pd_name cf ` {p. p < np}" using that(1) unfolding c_limits_def by simp
    then obtain p where p: "p < np" "c_pd_name cf pd = c_pd_name cf p" by blast
    have "p < 16" using p(1) np16 by simp
    then show ?thesis using p pd_name_eq[OF cok that(2)] np by simp
  qed
  have obj: "ob < obj_cnt s m" if "c_obj_name cf ob \<in> l_reach (c_limits cf np no pool) x" "ob < 32" for ob x
  proof -
    have "c_obj_name cf ob \<in> c_obj_name cf ` {p. p < no}" using that(1) unfolding c_limits_def by simp
    then obtain p where p: "p < no" "c_obj_name cf ob = c_obj_name cf p" by blast
    have "p < 32" using p(1) no32 by simp
    then show ?thesis using p obj_name_eq'[OF cok that(2)] no by simp
  qed
  have room: "slots_C (get_c_pd s m pd) < 64" if pd: "pd < pd_cnt s m" and r: "has_room (c_limits cf np no pool) (see st h) (c_pd_name cf pd) x" for pd x
  proof -
    obtain ap where ap: "m_pds st (c_pd_name cf pd) = Some ap" "p_slots ap = unat (slots_C (get_c_pd s m pd))"
      by (rule op_state_rel_pd[OF op pd]) (simp add: pd_rel_def)
    have "Suc (p_slots ap) \<le> 64" using r pd_name_monitor[OF op pd] ap(1)
      by (simp add: has_room_def c_limits_def see_def next_slot_def)
    then show ?thesis using ap(2) by (simp add: word_less_nat_alt)
  qed
  note cap = cap_in_at[OF rel wf]
  show "case sup_action st q of None \<Rightarrow> \<nexists>act. names cf m s st r act | Some act \<Rightarrow> names cf m s st r act"
  proof (cases r)
    case (Grant_Req pd ob rs)
    then show ?thesis using a fit dom[of pd] obj[of ob "c_pd_name cf pd"] by (simp add: has_room_def)
  next
    case (Mint_Req pd ob rs b)
    then show ?thesis using a fit dom[of pd] obj[of ob "c_pd_name cf pd"] by (simp add: has_room_def)
  next
    case (Declassify_Req pd ob b)
    then show ?thesis using a fit dom[of pd] obj[of ob "c_pd_name cf pd"] by (simp add: has_room_def)
  next
    case (Taint_Req pd l)
    then show ?thesis using a fit dom[of pd] by simp
  next
    case (Narrow_Req pd sl rs)
    then show ?thesis using a cap[of pd sl] by (auto split: option.splits)
  next
    case (Revoke_Req pd sl)
    then show ?thesis using a cap[of pd sl] by (auto split: option.splits)
  qed
  show "slots_C (get_c_pd s m pd) < 64" if "issues r = Some pd"
    using that a fit dom[of pd] room[of pd] by (cases r) (auto simp: has_room_def)
qed

text \<open>Every right and every label within the limits has a word that stands for it.\<close>

lemma rights_word: "\<exists>w. valid_rights_word w \<and> bits_to_rights w = R"
proof -
  let ?w = "(if Read \<in> R then 1 else 0) OR (if Write \<in> R then 2 else 0) OR (if Call \<in> R then 4 else 0) OR
    (if Grant \<in> R then 8 else 0) :: 32 word"
  have "valid_rights_word ?w" by (simp add: valid_rights_word_def)
  moreover have "r \<in> bits_to_rights ?w \<longleftrightarrow> r \<in> R" for r by (cases r) simp_all
  ultimately show ?thesis by blast
qed

lemma label_word:
  assumes "l \<subseteq> ln ` {..<64}"
  shows "\<exists>w. bits_to_label ln w = l"
proof -
  have "finite l" using assms finite_surj by blast
  then show ?thesis using assms
  proof (induction l)
    case empty
    then show ?case using bits_to_label_0 by blast
  next
    case (insert x l)
    then obtain w i where w: "bits_to_label ln w = l" and i: "i < 64" "x = ln i" by auto
    have "bits_to_label ln (w OR push_bit i 1) = insert x l"
      unfolding bits_to_label_or w using i by (auto simp: bits_to_label_def bit_simps)
    then show ?case by blast
  qed
qed

lemma unasked_none:
  assumes rel: "state_rel cf m s st" and wf: "wf_state st"
    and np: "np \<le> pd_cnt s m" and no: "no \<le> obj_cnt s m"
    and no_req: "\<nexists>r. asks cf r q" and fit: "fits g (c_limits cf np no pool) prog (Ask q) (see st h)"
  shows "sup_action st q = None"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  have np16: "p < np \<Longrightarrow> p < 16" for p using np op_state_relD(7)[OF op] by (meson less_le_trans)
  have no32: "p < no \<Longrightarrow> p < 32" for p using no op_state_relD(8)[OF op] by (meson less_le_trans)
  have badge: "\<exists>w :: 64 word. w \<le> 255 \<and> unat w = b" if "b \<le> 255" for b
    using that by (intro exI[of _ "of_nat b"]) (simp add: word_le_nat_alt unat_of_nat)
  have slot: "\<exists>pd sl. pd < 16 \<and> k = (c_pd_name cf pd, unat (sl :: 32 word))" if at: "cap_at (m_caps st) k = Some cid" for k cid
  proof -
    obtain ac where ac: "m_caps st cid = Some ac" "slot_of ac = k" "c_holder ac \<noteq> monitor_pd"
      by (rule cap_at_SomeD[OF wf at]) blast
    obtain p sl where "p < pd_cnt s m" "cap_matches cf st p sl (get_c_cap s m p sl) ac"
      by (rule op_state_rel_cap_slot[OF op ac(1,3)])
    moreover from this have "p < 16" using op_state_relD(7)[OF op] by (meson less_le_trans)
    ultimately show ?thesis using ac(2) unfolding cap_matches_def slot_of_def by blast
  qed
  show ?thesis
  proof (cases q)
    case (SGrant p x R)
    then obtain pd ob where "pd < np" "ob < no" "p = c_pd_name cf pd" "x = c_obj_name cf ob"
      using fit by (auto simp: has_room_def c_limits_def)
    moreover obtain w where "valid_rights_word w" "bits_to_rights w = R" using rights_word by blast
    ultimately have "asks cf (Grant_Req pd ob w) q" using SGrant np16 no32 by simp
    then show ?thesis using no_req by blast
  next
    case (SMint p x R b)
    then obtain pd ob where "pd < np" "ob < no" "p = c_pd_name cf pd" "x = c_obj_name cf ob" "b \<le> 255"
      using fit by (auto simp: has_room_def c_limits_def)
    moreover obtain w where "valid_rights_word w" "bits_to_rights w = R" using rights_word by blast
    moreover obtain v :: "64 word" where "v \<le> 255" "unat v = b" using badge calculation(5) by blast
    ultimately have "asks cf (Mint_Req pd ob w v) q" using SMint np16 no32 by simp
    then show ?thesis using no_req by blast
  next
    case (SDeclassify p x b)
    then obtain pd ob where "pd < np" "ob < no" "p = c_pd_name cf pd" "x = c_obj_name cf ob" "b \<le> 255"
      using fit by (auto simp: has_room_def c_limits_def)
    moreover obtain v :: "64 word" where "v \<le> 255" "unat v = b" using badge calculation(5) by blast
    ultimately have "asks cf (Declassify_Req pd ob v) q" using SDeclassify np16 no32 by simp
    then show ?thesis using no_req by blast
  next
    case (STaint p l)
    then obtain pd where "pd < np" "p = c_pd_name cf pd" "l \<subseteq> c_lbl_name cf ` {..<64}"
      using fit by (auto simp: c_limits_def)
    moreover obtain w where "bits_to_label (c_lbl_name cf) w = l" using label_word calculation(3) by blast
    ultimately have "asks cf (Taint_Req pd w) q" using STaint np16 by simp
    then show ?thesis using no_req by blast
  next
    case (SNarrow k R)
    show ?thesis
    proof (rule ccontr)
      assume "sup_action st q \<noteq> None"
      then obtain cid where "cap_at (m_caps st) k = Some cid" using SNarrow by auto
      then obtain pd sl where "pd < 16" "k = (c_pd_name cf pd, unat (sl :: 32 word))" using slot by blast
      moreover obtain w where "valid_rights_word w" "bits_to_rights w = R" using rights_word by blast
      ultimately have "asks cf (Narrow_Req pd sl w) q" using SNarrow by simp
      then show False using no_req by blast
    qed
  next
    case (SRevoke k)
    show ?thesis
    proof (rule ccontr)
      assume "sup_action st q \<noteq> None"
      then obtain cid where "cap_at (m_caps st) k = Some cid" using SRevoke by auto
      then obtain pd sl where "pd < 16" "k = (c_pd_name cf pd, unat (sl :: 32 word))" using slot by blast
      then have "asks cf (Revoke_Req pd sl) q" using SRevoke by simp
      then show False using no_req by blast
    qed
  qed
qed

section \<open>The counts of domains and objects never fall\<close>

lemma counts_kept:
  assumes rel: "state_rel cf m s st" "state_rel cf m t st'"
    and pds: "dom (m_pds st) \<subseteq> dom (m_pds st')" and objs: "dom (m_objects st) \<subseteq> dom (m_objects st')"
  shows "pd_cnt s m \<le> pd_cnt t m" "obj_cnt s m \<le> obj_cnt t m"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF rel(1)]] and op' = base_state_rel_op[OF state_rel_base[OF rel(2)]]
  note cok = op_state_relD(3)[OF op]
  show "pd_cnt s m \<le> pd_cnt t m"
  proof (rule ccontr)
    let ?p = "pd_cnt t m"
    assume "\<not> pd_cnt s m \<le> ?p"
    then have p: "?p < pd_cnt s m" by simp
    then have p16: "?p < 16" using op_state_relD(7)[OF op] by simp
    have "c_pd_name cf ?p \<in> dom (m_pds st')" using pds op_state_relD(9)[OF op] p by blast
    then obtain q where q: "q < ?p" "c_pd_name cf ?p = c_pd_name cf q"
      using op_state_relD(9)[OF op'] pd_name_monitor[OF op p] by auto
    have "q < 16" using q(1) p16 by simp
    then show False using q pd_name_eq[OF cok p16] by simp
  qed
  show "obj_cnt s m \<le> obj_cnt t m"
  proof (rule ccontr)
    let ?p = "obj_cnt t m"
    assume "\<not> obj_cnt s m \<le> ?p"
    then have p: "?p < obj_cnt s m" by simp
    then have p16: "?p < 32" using op_state_relD(8)[OF op] by simp
    have "c_obj_name cf ?p \<in> dom (m_objects st')" using objs op_state_relD(10)[OF op] p by blast
    then obtain q where q: "q < ?p" "c_obj_name cf ?p = c_obj_name cf q"
      using op_state_relD(10)[OF op'] by auto
    have "q < 32" using q(1) p16 by simp
    then show False using q obj_name_eq'[OF cok p16] by simp
  qed
qed

section \<open>A step of the monitor\<close>

lemma can_stop_kept:
  assumes "safe_inv True m s" "can_end (request_call m r) s rep t"
  shows "safe_inv True m t"
  by (rule can_endD[OF runs_to_weaken[OF request_safe[OF assms(1)]] assms(2)])
    (auto split: exception_or_result_splits)

lemma c_rel_safe: "c_rel g cf m np no c x \<Longrightarrow> safe_inv True m (c_mem c)"
  unfolding c_rel_def using state_rel_safe_inv by fastforce

lemma sup_recv: "y_recv (ystep g prog (Ask q) s) = y_recv s"
proof -
  have r: "y_recv (Agentic_Flow_System.raise g p l t) = y_recv t" for p l t by (simp add: Agentic_Flow_System.raise_def)
  have "y_recv (sup_raw g q s) = y_recv s"
    by (cases q) (simp_all add: r Let_def issue_kcap_def mint_kcap_def add_kcap_def use_kbadge_def take_back_def drop_below_def
        set_kcap_def split: option.splits)
  then show ?thesis by (simp add: sup_step_def leave_parts)
qed

lemma sup_resp: "y_resp (ystep g prog (Ask q) s) = y_resp s"
proof -
  have r: "y_resp (Agentic_Flow_System.raise g p l t) = y_resp t" for p l t by (simp add: Agentic_Flow_System.raise_def)
  have "y_resp (sup_raw g q s) = y_resp s"
    by (cases q) (simp_all add: r Let_def issue_kcap_def mint_kcap_def add_kcap_def use_kbadge_def take_back_def drop_below_def
        set_kcap_def split: option.splits)
  then show ?thesis by (simp add: sup_step_def leave_parts)
qed

lemma sup_plain:
  assumes "Agentic_Authority.plain g s" "plain_request q"
  shows "Agentic_Authority.plain g (ystep g prog (Ask q) s)"
  using plain_step[OF assms(1), of "\<lambda>_ _ _ _. DIdle" "Ask q"] assms(2) by (simp add: never_copies_def)

lemma sup_monitor: "y_taint (ystep g prog (Ask q) s) monitor_pd = y_taint s monitor_pd"
proof -
  have r: "y_taint (Agentic_Flow_System.raise g p l t) monitor_pd = y_taint t monitor_pd" for p l t
    by (simp add: Agentic_Flow_System.raise_def)
  have "y_taint (sup_raw g q s) monitor_pd = y_taint s monitor_pd"
    by (cases q) (simp_all add: r Let_def issue_kcap_def mint_kcap_def add_kcap_def use_kbadge_def take_back_def drop_below_def
        set_kcap_def split: option.splits)
  then show ?thesis by (simp add: sup_step_def leave_parts)
qed

theorem c_monitor_step:
  assumes rel: "c_rel g cf m np no c x" and fit: "fits g (c_limits cf np no pool) prog e (see_run x)"
    and step: "c_step cf m e c c'" and works: "plat_ok (c_plat c)"
  shows "c_rel g cf m np no c' (rstep prog e x)"
proof -
  obtain q where e: "e = Ask q" using step unfolding c_step_def by blast
  obtain s h where x: "x = (s, h)" by (cases x)
  have L: "linked s h" and g: "cfg s = g" and np: "np \<le> pd_cnt (c_mem c) m" and no: "no \<le> obj_cnt (c_mem c) m"
    and recv: "c_recv c = y_recv (see s h)" and resp: "c_resp c = y_resp (see s h)" and mon: "y_taint (see s h) monitor_pd = {}"
    and pl: "Agentic_Authority.plain g (see s h)"
    using rel unfolding c_rel_def x by simp_all
  obtain st where st: "state_rel cf m (c_mem c) st" "linked st (c_seen c)" "cfg st = g" "see st (c_seen c) = see s h"
    using rel unfolding c_rel_def x by auto
  let ?h = "c_seen c"
  have wf: "wf_state st" using linkedD(5)[OF st(2)] .
  note new = rstep_see[OF L, of prog e] rstep_linked[OF L, of prog e]
    and new' = rstep_see[OF st(2), of prog e] rstep_linked[OF st(2), of prog e]
  have r1: "y_recv (see_run (rstep prog e x)) = c_recv c" unfolding x new(1) recv unfolding e sup_recv ..
  have r2: "y_taint (see_run (rstep prog e x)) monitor_pd = {}" unfolding x new(1) unfolding e sup_monitor by (rule mon)
  have r3: "y_resp (see_run (rstep prog e x)) = c_resp c" unfolding x new(1) resp unfolding e sup_resp ..
  have r4: "Agentic_Authority.plain g (see_run (rstep prog e x))"
    unfolding x new(1) g unfolding e by (rule sup_plain[OF pl]) (use fit fits_plain in \<open>simp add: e x\<close>)
  have seen: "snd (rstep prog e (st, ?h)) = ?h" unfolding e by (simp split: option.splits prod.splits)
  have same: "see_run (rstep prog e (st, ?h)) = see_run (rstep prog e x)"
    unfolding x new(1) new'(1) st(3,4) g ..
  have fin: "c_rel g cf m np no c' (rstep prog e x)"
    if mem: "state_rel cf m (c_mem c') (fst (rstep prog e (st, ?h)))" and c': "c_seen c' = ?h" "c_recv c' = c_recv c" "c_resp c' = c_resp c"
      and up: "safe_inv True m (c_mem c')"
  proof -
    have grow: "dom (m_pds st) \<subseteq> dom (m_pds (fst (rstep prog e (st, ?h))))"
      using taint_monotonic[OF rstep_steps[of "(st, ?h)" prog e]] unfolding inv_taint_monotonic_def by fastforce
    have "g_kind (cfg (fst (rstep prog e (st, ?h)))) = g_kind (cfg st)" using new'(3) by simp
    then have "m_objects (fst (rstep prog e (st, ?h))) y = None \<longleftrightarrow> m_objects st y = None" for y
      by (drule_tac x = y in fun_cong) (simp add: cfg_def del: rstep.simps, metis option.map_disc_iff)
    then have "dom (m_objects (fst (rstep prog e (st, ?h)))) = dom (m_objects st)" unfolding dom_def by simp
    then have cnt: "np \<le> pd_cnt (c_mem c') m" "no \<le> obj_cnt (c_mem c') m"
      using counts_kept[OF st(1) mem grow] np no by auto
    have stop: "plat_can_stop (c_plat c')" using up unfolding safe_inv_def by (simp add: view_def Let_def)
    have ex: "\<exists>st'. state_rel cf m (c_mem c') st' \<and> linked st' (c_seen c') \<and> cfg st' = g \<and> see st' (c_seen c') = see_run (rstep prog e x)"
    proof (intro exI conjI)
      show "state_rel cf m (c_mem c') (fst (rstep prog e (st, ?h)))" by (rule mem)
      show "linked (fst (rstep prog e (st, ?h))) (c_seen c')" using new'(4) unfolding seen c'(1) .
      show "cfg (fst (rstep prog e (st, ?h))) = g" using new'(3) st(3) by simp
      show "see (fst (rstep prog e (st, ?h))) (c_seen c') = see_run (rstep prog e x)" using same unfolding seen c'(1) .
    qed
    have "linked (fst (rstep prog e x)) (snd (rstep prog e x))" "cfg (fst (rstep prog e x)) = g"
      using new(3,4) g unfolding x by simp_all
    then show ?thesis unfolding c_rel_def using cnt stop ex r1 r2 r3 r4 c'(2,3) by (intro conjI) (assumption | simp)+
  qed
  show ?thesis
  proof (cases "\<exists>r. asks cf r q")
    case False
    then have c': "c' = c" using step unfolding c_step_def e by simp
    have "fits g (c_limits cf np no pool) prog (Ask q) (see st ?h)" using fit unfolding e x st(4) by simp
    then have "sup_action st q = None" using unasked_none[OF st(1) wf np no] False by blast
    then have none: "fst (rstep prog e (st, ?h)) = st" unfolding e by (simp add: rstep_none del: rstep.simps)
    show ?thesis by (rule fin) (use st(1) none c' c_rel_safe[OF rel] in simp_all)
  next
    case True
    then obtain r rep t where r: "asks cf r q" "can_end (request_call m r) (c_mem c) rep t" "c' = c\<lparr>c_mem := t\<rparr>"
      using step unfolding c_step_def e by auto
    have fit': "fits g (c_limits cf np no pool) prog (Ask q) (see st ?h)" using fit unfolding e x st(4) by simp
    note named = asks_names[OF st(1) wf np no r(1) fit']
    have safe: "safe_inv True m t" by (rule can_stop_kept[OF c_rel_safe[OF rel] r(2)])
    show ?thesis
    proof (rule fin)
      show "state_rel cf m (c_mem c') (fst (rstep prog e (st, ?h)))"
      proof (cases "sup_action st q")
        case None
        then have "\<nexists>act. names cf m (c_mem c) st r act" using named(1) by simp
        then have "t = c_mem c"
          using can_endD[OF runs_to_weaken[OF request_unnamed[OF st(1)]] r(2), of "\<lambda>_ t. t = c_mem c"] by auto
        then show ?thesis using st(1) None unfolding e r(3) by (simp add: rstep_none del: rstep.simps)
      next
        case (Some act)
        then have n: "names cf m (c_mem c) st r act" using named(1) by simp
        have "state_rel cf m t (after act st)"
          by (rule can_endD[OF runs_to_weaken[OF request_matches[OF st(1) works n named(2)]] r(2), of "\<lambda>_ t. state_rel cf m t (after act st)"])
            (auto split: exception_or_result_splits)
        then show ?thesis unfolding e r(3) by (simp add: rstep_after[OF Some] del: rstep.simps)
      qed
    qed (use r(3) safe in simp_all)
  qed
qed

text \<open>
  This connects the step with \<open>agentic_dispatch\<close>, the function that receives the message. If the message
  stands for a request of the model, every outcome of the function is a step.
\<close>

theorem message_is_step:
  assumes "readable (c_mem c) a op count" "decode op (args_at (c_mem c) a (unat count)) = Some r" "asks cf r q"
    and "can_end (agentic_dispatch' m op a count) (c_mem c) rep t"
  shows "c_step cf m (Ask q) c (c\<lparr>c_mem := t\<rparr>)"
proof -
  have "can_end (request_call m r) (c_mem c) rep t"
    using assms(4) unfolding can_end_def dispatch_runs[OF assms(1)] assms(2) option.case .
  moreover have "\<exists>r. asks cf r q" using assms(3) by (rule exI)
  ultimately show ?thesis unfolding c_step_def using assms(3)
    by (intro exI[of _ q] conjI refl, simp only: if_True, intro exI[of _ r] exI[of _ rep] exI[of _ t] conjI) simp_all
qed

end
