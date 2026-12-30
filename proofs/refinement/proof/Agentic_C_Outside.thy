(*
 * What agents and tool servers do between requests, stated about the state that the C monitor
 * and seL4 share, and a proof that the model takes the same step (outside_step in
 * Agentic_Refinement.thy). The definitions are assumptions about the kernel. The theorems only
 * show that they are the ones that the model needs.
 *)

theory Agentic_C_Outside
  imports Agentic_C_Observe
begin

setup \<open>Cached_Theory_Simproc.init_thy\<close>

hide_const (open) com.Call

section \<open>What a domain or a tool server can see\<close>

text \<open>The number of an object, given its name.\<close>

definition c_ob :: "c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> c_state \<Rightarrow> obj_id \<Rightarrow> 32 word option" where
  "c_ob cf m c x = (if \<exists>ob < obj_cnt (c_mem c) m. c_obj_name cf ob = x
    then Some (THE ob. ob < obj_cnt (c_mem c) m \<and> c_obj_name cf ob = x) else None)"

text \<open>
  The object, rights and badge that the kernel holds for a slot that the monitor has filled. A
  domain has no other capability with which it could reach an object. For a buffer, the right
  stands for a mapping, and \<open>kernel_rel\<close> says that the page tables give a client no more than its slots do.
\<close>

definition c_slot :: "c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> c_state \<Rightarrow> pd_id \<Rightarrow> nat \<Rightarrow> plat_cap option" where
  "c_slot cf m c p k = (case c_pd cf m c p of None \<Rightarrow> None
    | Some pd \<Rightarrow> if 1 \<le> k \<and> k \<le> unat (slots_C (get_c_pd (c_mem c) m pd)) then plat_caps (c_plat c) pd (of_nat k) else None)"

text \<open>
  All that a domain could know about its capabilities. This is more than seL4 tells it, so an
  agent that knows less is covered. None is derived from another, since no domain can copy one.
\<close>

definition c_caps :: "c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> c_state \<Rightarrow> pd_id \<Rightarrow> nat \<Rightarrow> kcap option" where
  "c_caps cf m c p k = (case c_pd cf m c p of None \<Rightarrow> None
    | Some pd \<Rightarrow> map_option (\<lambda>(ob, r, b). \<lparr>k_obj = c_obj_name cf ob, k_rights = bits_to_rights r,
        k_issued = bits_to_rights (issued_C (get_c_cap (c_mem c) m pd (of_nat k))),
        k_badge = (if b = 0 then None else Some (unat b)), k_line = []\<rparr>) (c_slot cf m c p k))"

text \<open>What a tool server reads before it acts: everything within the label of its tool.\<close>

definition c_view :: "Agentic_Flow_System.config \<Rightarrow> c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> c_state \<Rightarrow> label \<Rightarrow> obj_id \<Rightarrow>
    (string \<times> string list \<times> string \<times> message list \<times> message list) option" where
  "c_view g cf m c L x = (if g_label g x \<subseteq> L then Some (case c_ob cf m c x of
      None \<Rightarrow> ('''', c_recv c x, c_resp c x, [], [])
    | Some ob \<Rightarrow> (plat_contents (c_plat c) ob, c_recv c x, c_resp c x, plat_queue (c_plat c) ob, plat_inflight (c_plat c) ob))
    else None)"

section \<open>What they can do\<close>

definition tells :: "pd_id set \<Rightarrow> obs \<Rightarrow> c_state \<Rightarrow> c_state" where
  "tells P a c = c\<lparr>c_seen := log P a (c_seen c)\<rparr>"

definition on_plat :: "(plat_state \<Rightarrow> plat_state) \<Rightarrow> c_state \<Rightarrow> c_state" where
  "on_plat f c = c\<lparr>c_mem := put_plat (f (c_plat c)) (c_mem c)\<rparr>"

definition acts_on :: "obj_id \<Rightarrow> string list \<Rightarrow> c_state \<Rightarrow> c_state" where
  "acts_on x ds c = c\<lparr>c_recv := (c_recv c)(x := c_recv c x @ ds)\<rparr>"

definition set_contents :: "32 word \<Rightarrow> string \<Rightarrow> plat_state \<Rightarrow> plat_state" where
  "set_contents ob d ps = ps\<lparr>plat_contents := (plat_contents ps)(ob := d)\<rparr>"

definition set_queue :: "32 word \<Rightarrow> message list \<Rightarrow> plat_state \<Rightarrow> plat_state" where
  "set_queue ob q ps = ps\<lparr>plat_queue := (plat_queue ps)(ob := q)\<rparr>"

definition set_inflight :: "32 word \<Rightarrow> message list \<Rightarrow> plat_state \<Rightarrow> plat_state" where
  "set_inflight ob q ps = ps\<lparr>plat_inflight := (plat_inflight ps)(ob := q)\<rparr>"

text \<open>
  A domain uses one of its slots, and the kernel checks the right. It delivers a message with the badge
  in the capability. Memory is read and written in one step. seL4 has no way for a
  domain to copy one of these capabilities, or to pass one on without the grant right, which the
  monitor never issues.
\<close>

fun dom_does :: "Agentic_Flow_System.config \<Rightarrow> c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> pd_id \<Rightarrow> dom_action \<Rightarrow> c_state \<Rightarrow> c_state" where
  "dom_does g cf m p (DRead k) c = (case c_slot cf m c p k of
     Some (ob, r, _) \<Rightarrow> if Read \<in> bits_to_rights r \<and> is_mem g (c_obj_name cf ob)
       then tells {p} (Data [plat_contents (c_plat c) ob]) c else tells {p} Refused c
   | None \<Rightarrow> tells {p} Refused c)"
| "dom_does g cf m p (DWrite k d) c = (case c_slot cf m c p k of
     Some (ob, r, b) \<Rightarrow>
       if Write \<notin> bits_to_rights r then tells {p} Refused c
       else if is_mem g (c_obj_name cf ob) then tells {p} Done (on_plat (set_contents ob d) c)
       else if g_kind g (c_obj_name cf ob) = Some Tool \<and> b \<noteq> 0
       then tells {p} Done (on_plat (set_queue ob (plat_queue (c_plat c) ob @ [(unat b, p, d)])) c)
       else tells {p} Refused c
   | None \<Rightarrow> tells {p} Refused c)"
| "dom_does g cf m p (DCall k d hold) c = (case c_slot cf m c p k of
     Some (ob, r, b) \<Rightarrow> let x = c_obj_name cf ob in
       if Call \<notin> bits_to_rights r then tells {p} Refused c
       else if g_kind g x = Some Sanitiser then (case g_san g x of
           Some (snk, ok) \<Rightarrow> if ok d then tells {p} (Data [''delivered'']) (acts_on snk [d] c) else tells {p} Refused c
         | None \<Rightarrow> tells {p} Refused c)
       else if g_kind g x = Some Tool \<and> b \<noteq> 0 then
         (if hold then tells {p} Done (on_plat (set_inflight ob (plat_inflight (c_plat c) ob @ [(unat b, p, d)])) c)
          else tells {p} (Data (g_answer g x (c_resp c x) (c_recv c x @ [d]))) (acts_on x [d] c))
       else tells {p} Refused c
   | None \<Rightarrow> tells {p} Refused c)"
| "dom_does g cf m p (DCopy k R) c = tells {p} Refused c"
| "dom_does g cf m p (DGive k via q) c = tells {p} Refused c"
| "dom_does g cf m p DIdle c = c"

text \<open>A tool server handles its messages, or writes to one of its own buffers.\<close>

fun srv_does :: "Agentic_Flow_System.config \<Rightarrow> c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> obj_id \<Rightarrow> srv_action \<Rightarrow> c_state \<Rightarrow> c_state" where
  "srv_does g cf m x VTake c = (case c_ob cf m c x of None \<Rightarrow> c
   | Some ob \<Rightarrow> on_plat (set_queue ob []) (acts_on x (map (snd \<circ> snd) (plat_queue (c_plat c) ob)) c))"
| "srv_does g cf m x VReply c = (case c_ob cf m c x of None \<Rightarrow> c
   | Some ob \<Rightarrow> let w = plat_inflight (c_plat c) ob; ds = map (snd \<circ> snd) w in
       tells ((fst \<circ> snd) ` set w) (Data (g_answer g x (c_resp c x) (c_recv c x @ ds)))
         (on_plat (set_inflight ob []) (acts_on x ds c)))"
| "srv_does g cf m x (VAnswer b) c = (case c_ob cf m c x of None \<Rightarrow> c
   | Some ob \<Rightarrow> (case find (\<lambda>(b', _, _). b' = b) (plat_inflight (c_plat c) ob) of None \<Rightarrow> c
     | Some w \<Rightarrow> tells {fst (snd w)} (Data (g_answer g x (c_resp c x) (c_recv c x @ [snd (snd w)])))
         (on_plat (set_inflight ob (remove1 w (plat_inflight (c_plat c) ob))) (acts_on x [snd (snd w)] c))))"
| "srv_does g cf m x (VAccept b) c = (case c_ob cf m c x of None \<Rightarrow> c
   | Some ob \<Rightarrow> (case find (\<lambda>(b', _, _). b' = b) (plat_queue (c_plat c) ob) of
       Some w \<Rightarrow> on_plat (set_queue ob (remove1 w (plat_queue (c_plat c) ob))) (acts_on x [snd (snd w)] c)
     | None \<Rightarrow> (case find (\<lambda>(b', _, _). b' = b) (plat_inflight (c_plat c) ob) of
         Some w \<Rightarrow> on_plat (set_inflight ob (remove1 w (plat_inflight (c_plat c) ob))) (acts_on x [snd (snd w)] c)
       | None \<Rightarrow> c)))"
| "srv_does g cf m x (VFill y d) c = (case c_ob cf m c y of None \<Rightarrow> c
   | Some ob \<Rightarrow> if g_kind g x = Some Tool \<and> g_kind g y = Some Buffer \<and> g_server g x \<noteq> None \<and> g_server g y = g_server g x
       then on_plat (set_contents ob d) c else c)"
| "srv_does g cf m x VRest c = c"

text \<open>A stopped domain does nothing, and a name that stands for no domain is refused everything.\<close>

definition c_outside :: "Agentic_Flow_System.config \<Rightarrow> c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow>
    sys_event \<Rightarrow> c_state \<Rightarrow> c_state \<Rightarrow> bool" where
  "c_outside g cf m prog e c c' \<longleftrightarrow> (case e of
     Ask q \<Rightarrow> False
   | Go p \<Rightarrow> c' = (if c_pd cf m c p \<noteq> None \<and> \<not> c_runs cf m c p then c
       else dom_does g cf m p (prog p (c_seen c p) (c_taint cf m c p) (c_caps cf m c p)) c)
   | Serve x server \<Rightarrow> c' = srv_does g cf m x (server (c_view g cf m c (g_label g x))) c)"

lemma c_outside_some: "\<not> by_monitor e \<Longrightarrow> \<exists>c'. c_outside g cf m prog e c c'"
  by (cases e) (simp_all add: c_outside_def by_monitor_def)

section \<open>Reading and writing part of a buffer\<close>

text \<open>
  \<open>dom_does\<close> reads or writes a whole buffer at once, but a program reads and writes a few bytes at a time.
  One processor runs one of these small accesses after another, so each is a step of its own, and
  other parties may come in between. Each small access is already covered. A small read is \<open>DRead\<close> by a
  program that uses only part of the answer. A small write is \<open>DRead\<close> and then \<open>DWrite\<close> of the same
  contents with that part changed, which is what \<open>f\<close> does below. The program can choose this
  \<open>DWrite\<close>, since it may depend on all that the domain has seen. It needs both rights, and the
  monitor's kernel calls refuse a buffer with write and without read. A tool server sees its
  buffers before it acts, so it does the same with one \<open>VFill\<close>.
\<close>

theorem small_write:
  assumes slot: "c_slot cf m c p k = Some (ob, r, b)" "Read \<in> bits_to_rights r" "Write \<in> bits_to_rights r" "is_mem g (c_obj_name cf ob)"
  defines "old \<equiv> plat_contents (c_plat c) ob"
  shows "dom_does g cf m p (DWrite k (f old)) (dom_does g cf m p (DRead k) c)
    = tells {p} Done (on_plat (set_contents ob (f old)) (tells {p} (Data [old]) c))"
proof -
  let ?c = "tells {p} (Data [old]) c"
  have "dom_does g cf m p (DRead k) c = ?c" using slot by (simp add: old_def)
  moreover have same: "c_mem ?c = c_mem c" "c_plat ?c = c_plat c" by (simp_all add: tells_def)
  then have "c_pd cf m ?c p = c_pd cf m c p" by (simp only: c_pd_def)
  then have "c_slot cf m ?c p k = c_slot cf m c p k" by (simp only: c_slot_def same)
  ultimately show ?thesis using slot by simp
qed

section \<open>What they see is what the model shows them\<close>

lemma c_ob_cases:
  assumes "c_cfg_ok cf" "obj_cnt (c_mem c) m \<le> 32"
  obtains "c_ob cf m c x = None" "\<And>ob. ob < obj_cnt (c_mem c) m \<Longrightarrow> c_obj_name cf ob \<noteq> x"
  | ob where "ob < obj_cnt (c_mem c) m" "x = c_obj_name cf ob" "c_ob cf m c x = Some ob"
proof (cases "\<exists>ob < obj_cnt (c_mem c) m. c_obj_name cf ob = x")
  case True
  then obtain ob where ob: "ob < obj_cnt (c_mem c) m" "x = c_obj_name cf ob" by blast
  have the: "(THE y. y < obj_cnt (c_mem c) m \<and> c_obj_name cf y = x) = ob"
    by (rule the_equality) (use ob assms obj_name_eq'[OF assms(1)] in \<open>auto dest: order.strict_trans2\<close>)
  have "c_ob cf m c x = Some ob" unfolding c_ob_def the using True by (rule if_P)
  then show ?thesis by (rule that(2)[OF ob])
next
  case False
  then show ?thesis using that(1) by (simp add: c_ob_def)
qed

lemma c_slot_held: "c_held cf m c p k = map_option (\<lambda>(ob, r, _). (c_obj_name cf ob, bits_to_rights r)) (c_slot cf m c p k)"
  by (simp add: c_held_def c_slot_def split: option.split)

lemma c_slot_none:
  assumes rel: "c_rel g cf m np no c x" and st: "see st (c_seen c) = see_run x" and none: "c_slot cf m c p k = None"
  shows "cap_at (m_caps st) (p, k) = None"
proof -
  have "y_caps (see_run x) p k = None" using c_rel_held[OF rel, of p k] none by (simp add: c_slot_held)
  then have "see_caps (m_caps st) p k = None" unfolding st[symmetric] by (simp add: see_def)
  then show ?thesis by (simp add: see_caps_def)
qed

lemma c_slot_some:
  assumes st: "state_rel cf m (c_mem c) st" "wf_state st" and some: "c_slot cf m c p k = Some (ob, r, b)"
  obtains pd cid ac where "c_pd cf m c p = Some pd" "cap_at (m_caps st) (p, k) = Some cid" "m_caps st cid = Some ac"
    "c_holder ac = p" "p \<noteq> monitor_pd" "c_obj ac = c_obj_name cf ob" "c_rights ac = bits_to_rights r"
    "c_issued ac = bits_to_rights (issued_C (get_c_cap (c_mem c) m pd (of_nat k)))"
    "c_badge ac = (if b = 0 then None else Some (unat b))" "c_parent ac = m_originals st (c_obj ac)" "ob < obj_cnt (c_mem c) m"
proof -
  note op = base_state_rel_op[OF state_rel_base[OF st(1)]]
  let ?s = "c_mem c"
  obtain pd where pd: "c_pd cf m c p = Some pd" using some unfolding c_slot_def by (cases "c_pd cf m c p") simp_all
  then have p: "pd < pd_cnt ?s m" "p = c_pd_name cf pd"
    by (cases rule: c_pd_cases[OF op_state_relD(3,7)[OF op], of p]; simp)+
  let ?n = "slots_C (get_c_pd ?s m pd)" and ?k = "of_nat k :: 32 word"
  have k: "1 \<le> k" "k \<le> unat ?n" and cap: "plat_caps (c_plat c) pd ?k = Some (ob, r, b)"
    using some pd unfolding c_slot_def by (auto split: if_split_asm)
  have uk: "unat ?k = k" and sl: "1 \<le> ?k" "?k \<le> ?n"
    using k unat_lt2p[of ?n] by (simp_all add: word_le_nat_alt unat_of_nat)
  let ?cc = "get_c_cap ?s m pd ?k"
  have "plat_caps (c_plat c) pd ?k = (if live_C ?cc \<noteq> 0 then Some (object_C ?cc, rights_C ?cc, badge_C ?cc) else None)"
    using op_state_relD(2)[OF op] p(1) sl unfolding kernel_rel_def Let_def by blast
  then have cc: "live_C ?cc \<noteq> 0" "object_C ?cc = ob" "rights_C ?cc = r" "badge_C ?cc = b" using cap by (simp_all split: if_split_asm)
  obtain cid ac where ac: "m_caps st cid = Some ac" "cap_matches cf st pd ?k ?cc ac" and ob: "object_C ?cc < obj_cnt ?s m"
    using op p(1) sl cc(1) unfolding op_state_rel_def Let_def by blast
  have p16: "pd < 16" using p(1) op_state_relD(7)[OF op] by simp
  have "cap_in cf m ?s st pd ?k cid" unfolding cap_in_def using p(1) sl cc(1) ac by blast
  then have at: "cap_at (m_caps st) (p, k) = Some cid" using cap_in_at[OF st p16, of ?k cid] unfolding uk p(2) by simp
  show ?thesis
    by (rule that[OF pd at ac(1)]) (use ac(2) ob pd_name_monitor[OF op p(1)] p(2) in \<open>simp_all add: cap_matches_def cc\<close>)
qed

lemma original_line:
  assumes wf: "wf_state st" and ac: "m_caps st cid = Some ac" and orig: "c_parent ac = m_originals st (c_obj ac)"
  shows "line_of (m_caps st) cid = []"
proof (cases "c_parent ac")
  case None
  then show ?thesis using ac by (simp add: line_of.simps[of _ cid])
next
  case (Some pid)
  obtain ob where "m_objects st (c_obj ac) = Some ob" using wf_capD[OF wf ac] unfolding wf_cap_def by blast
  then obtain oc where oc: "m_caps st pid = Some oc" "is_original (c_obj ac) oc"
    using wf_objD[OF wf] Some orig unfolding wf_obj_def by fastforce
  then have "c_holder oc = monitor_pd" by (simp add: is_original_def)
  then show ?thesis using ac Some oc(1) by (simp add: line_of.simps[of _ cid])
qed

lemma c_caps_see:
  assumes rel: "c_rel g cf m np no c x"
  shows "c_caps cf m c p = y_caps (see_run x) p"
proof
  fix k
  obtain st where st: "state_rel cf m (c_mem c) st" "see st (c_seen c) = see_run x" "wf_state st" by (rule c_relD[OF rel])
  have y: "y_caps (see_run x) p k = map_option (\<lambda>cid. kcap_of (m_caps st) cid (the (m_caps st cid))) (cap_at (m_caps st) (p, k))"
    unfolding st(2)[symmetric] by (simp add: see_def see_caps_def)
  show "c_caps cf m c p k = y_caps (see_run x) p k"
  proof (cases "c_slot cf m c p k")
    case None
    then show ?thesis unfolding y c_slot_none[OF rel st(2) None] by (simp add: c_caps_def split: option.split)
  next
    case (Some a)
    obtain ob r b where a: "a = (ob, r, b)" by (cases a)
    obtain pd cid ac where c: "c_pd cf m c p = Some pd" "cap_at (m_caps st) (p, k) = Some cid" "m_caps st cid = Some ac"
        "c_obj ac = c_obj_name cf ob" "c_rights ac = bits_to_rights r"
        "c_issued ac = bits_to_rights (issued_C (get_c_cap (c_mem c) m pd (of_nat k)))"
        "c_badge ac = (if b = 0 then None else Some (unat b))" "c_parent ac = m_originals st (c_obj ac)"
      using c_slot_some[OF st(1,3) Some[unfolded a]] by metis
    show ?thesis unfolding y c(2) c_caps_def c(1) Some a
      using c(3-7) original_line[OF st(3) c(3,8)] by (simp add: kcap_of_def)
  qed
qed

text \<open>What the model has for an object, in the C state.\<close>

lemma c_obj_at:
  assumes st: "state_rel cf m (c_mem c) st" and ob: "ob < obj_cnt (c_mem c) m"
  obtains ao where "m_objects st (c_obj_name cf ob) = Some ao" "o_contents ao = plat_contents (c_plat c) ob"
    "o_queue ao = plat_queue (c_plat c) ob" "o_inflight ao = plat_inflight (c_plat c) ob"
proof -
  obtain ao where "m_objects st (c_obj_name cf ob) = Some ao" "obj_rel cf (c_plat c) (pd_cnt (c_mem c) m) ob (get_c_obj (c_mem c) m ob) ao"
    by (rule op_state_rel_obj[OF base_state_rel_op[OF state_rel_base[OF st]] ob])
  then show ?thesis using that unfolding obj_rel_def by blast
qed

lemma c_view_see:
  assumes rel: "c_rel g cf m np no c x"
  shows "c_view g cf m c L = yobj_view g L (see_run x)"
proof
  fix y
  obtain st where st: "state_rel cf m (c_mem c) st" "see st (c_seen c) = see_run x" "op_state_rel cf m {} {} (c_mem c) st" "c_cfg_ok cf"
    by (rule c_relD[OF rel])
  have r: "c_recv c = y_recv (see_run x)" "c_resp c = y_resp (see_run x)" using rel unfolding c_rel_def by simp_all
  have see: "y_mem (see_run x) y = obj_field st '''' o_contents y" "y_queue (see_run x) y = obj_field st [] o_queue y"
    "y_calls (see_run x) y = obj_field st [] o_inflight y" unfolding st(2)[symmetric] by (simp_all add: see_def)
  show "c_view g cf m c L y = yobj_view g L (see_run x) y"
  proof (cases rule: c_ob_cases[OF st(4) op_state_relD(8)[OF st(3)], of y])
    case 1
    then have "y \<notin> dom (m_objects st)" unfolding op_state_relD(10)[OF st(3)] by blast
    then show ?thesis using 1(1) unfolding c_view_def yobj_view_def see r by (simp add: obj_field_def domIff)
  next
    case (2 ob)
    obtain ao where "m_objects st (c_obj_name cf ob) = Some ao" "o_contents ao = plat_contents (c_plat c) ob"
      "o_queue ao = plat_queue (c_plat c) ob" "o_inflight ao = plat_inflight (c_plat c) ob"
      by (rule c_obj_at[OF st(1) 2(1)])
    then show ?thesis unfolding c_view_def yobj_view_def see r 2(3) unfolding 2(2) by (simp add: obj_field_def)
  qed
qed

section \<open>The model takes the same step\<close>

lemma do_taint_idle: "m_pds s p = Some pd \<Longrightarrow> l \<subseteq> p_taint pd \<Longrightarrow> do_taint p l s = s"
  by (simp add: do_taint_def ensure_pd_def)

lemma outside_plain:
  assumes "Agentic_Authority.plain g s" "\<not> by_monitor e" "fits g lim prog e s"
  shows "Agentic_Authority.plain g (ystep g prog e s)"
proof (cases e)
  case (Go p)
  let ?a = "prog p (y_seen s p) (y_taint s p) (y_caps s p)"
  have "never_copies (\<lambda>_ _ _ _. ?a)" using assms(3) unfolding Go never_copies_def by simp
  from plain_step[OF assms(1) this, of "Go p"] show ?thesis unfolding Go by simp
next
  case (Serve x server)
  have "never_copies (\<lambda>_ _ _ _. DIdle)" by (simp add: never_copies_def)
  from plain_step[OF assms(1) this, of "Serve x server"] show ?thesis unfolding Serve by simp
qed (use assms(2) in \<open>simp add: by_monitor_def\<close>)

text \<open>A state that differs only in what the memory objects and the queues of messages hold.\<close>

definition same_but_data :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "same_but_data st st' \<equiv> m_caps st' = m_caps st \<and> m_pds st' = m_pds st \<and> m_originals st' = m_originals st \<and>
    m_next_id st' = m_next_id st \<and> (\<forall>x. rel_option (\<lambda>ob ob'. \<exists>a q i r. ob' = ob\<lparr>o_contents := a, o_queue := q, o_inflight := i, o_received := r\<rparr>)
      (m_objects st x) (m_objects st' x))"

lemma linked_queue:
  assumes "linked st h"
  shows "queue_has_write st"
  unfolding queue_has_write_def
proof (intro allI impI, elim conjE)
  fix x ob b p d assume ob: "m_objects st x = Some ob" "(b, p, d) \<in> set (o_queue ob)"
  then have "(b, p, d) \<in> set (y_queue (see st h) x)" by (simp add: see_def obj_field_def)
  then have "\<exists>q. Agentic_Flow_System.holds (see st h) q x b Write" using linkedD(6)[OF assms] unfolding messages_ok_def by blast
  then show "has_badge_right st x b Write" using holds_see[OF linkedD(5,2)[OF assms]] by blast
qed

lemma state_rel_data:
  assumes rel: "state_rel cf m s st" and L: "linked st' h" and same: "same_but_data st st'"
    and data: "\<And>ob ao. ob < obj_cnt s m \<Longrightarrow> m_objects st' (c_obj_name cf ob) = Some ao \<Longrightarrow>
      o_contents ao = a ob \<and> o_queue ao = q ob \<and> o_inflight ao = i ob"
  shows "state_rel cf m (put_plat ((phantom_machine_state_'' s)\<lparr>plat_contents := a, plat_queue := q, plat_inflight := i\<rparr>) s) st'"
proof -
  let ?ps = "(phantom_machine_state_'' s)\<lparr>plat_contents := a, plat_queue := q, plat_inflight := i\<rparr>"
  have op: "op_state_rel cf m {} {} s st" by (rule base_state_rel_op[OF state_rel_base[OF rel]])
  note f = same[unfolded same_but_data_def]
  have dom: "dom (m_objects st') = dom (m_objects st)"
  proof -
    have "m_objects st' x = None \<longleftrightarrow> m_objects st x = None" for x
    proof -
      have "rel_option (\<lambda>ob ob'. \<exists>a q i r. ob' = ob\<lparr>o_contents := a, o_queue := q, o_inflight := i, o_received := r\<rparr>)
        (m_objects st x) (m_objects st' x)" using f by blast
      then show ?thesis by (cases rule: option.rel_cases) simp_all
    qed
    then show ?thesis unfolding dom_def by simp
  qed
  have obj: "\<exists>ao. m_objects st' (c_obj_name cf ob) = Some ao \<and> obj_rel cf ?ps (pd_cnt s m) ob (get_c_obj s m ob) ao"
    if ob: "ob < obj_cnt s m" for ob
  proof -
    obtain ao where ao: "m_objects st (c_obj_name cf ob) = Some ao"
      "obj_rel cf (phantom_machine_state_'' s) (pd_cnt s m) ob (get_c_obj s m ob) ao" by (rule op_state_rel_obj[OF op ob])
    have "rel_option (\<lambda>ob ob'. \<exists>a q i r. ob' = ob\<lparr>o_contents := a, o_queue := q, o_inflight := i, o_received := r\<rparr>)
      (m_objects st (c_obj_name cf ob)) (m_objects st' (c_obj_name cf ob))" using f by blast
    then obtain a' q' i' r' where ao': "m_objects st' (c_obj_name cf ob) =
        Some (ao\<lparr>o_contents := a', o_queue := q', o_inflight := i', o_received := r'\<rparr>)"
      unfolding ao(1) by (auto simp: option_rel_Some1)
    have "obj_rel cf ?ps (pd_cnt s m) ob (get_c_obj s m ob) (ao\<lparr>o_contents := a', o_queue := q', o_inflight := i', o_received := r'\<rparr>)"
      using ao(2) data[OF ob ao'] by (simp add: obj_rel_def)
    then show ?thesis using ao' by blast
  qed
  have named: "caps_named st' = caps_named st" "badge_owner st' = badge_owner st" "slot_order st' = slot_order st"
    using f by (simp_all only: caps_named_def badge_owner_def slot_order_def)
  have match: "cap_matches cf st' pd sl cc ac = cap_matches cf st pd sl cc ac" for pd sl cc ac
    using f by (simp only: cap_matches_def)
  have upto: "c_memory_rights_upto (put_plat ?ps s) m pd ob n = c_memory_rights_upto s m pd ob n" for pd ob n
    by (induction n) (simp_all only: c_memory_rights_upto.simps put_plat_frames)
  have kernel: "kernel_rel {} m (put_plat ?ps s)"
    using op_state_relD(2)[OF op] unfolding kernel_rel_def Let_def c_memory_rights_def upto put_plat_frames by simp
  have pd: "pd_rel cf ?ps b p c ap = pd_rel cf (phantom_machine_state_'' s) b p c ap" for b p c ap by (simp add: pd_rel_def)
  have eq: "m_caps st' = m_caps st" "m_pds st' = m_pds st" using f by blast+
  have "op_state_rel cf m {} {} (put_plat ?ps s) st'"
    using op kernel unfolding op_state_rel_def named match dom eq put_plat_frames pd
    by (elim conjE, intro conjI) (assumption | use obj in blast)+
  then show ?thesis using linkedD(1)[OF L] linked_queue[OF L] unfolding state_rel_def base_state_rel_def core_inv_def by blast
qed

text \<open>To match a step, it is enough to compare the data and what the domains are told.\<close>

lemma outside_match:
  assumes rel: "c_rel g cf m np no c x" and e: "\<not> by_monitor e" and fit: "fits g lim prog e (see_run x)"
    and st: "state_rel cf m (c_mem c) st" "linked st (c_seen c)" "cfg st = g" "see st (c_seen c) = see_run x"
    and step: "rstep prog e (st, c_seen c) = (st', c_seen c')" and same: "same_but_data st st'"
    and mem: "c_mem c' = put_plat ((c_plat c)\<lparr>plat_contents := a, plat_queue := q, plat_inflight := i\<rparr>) (c_mem c)"
    and data: "\<And>ob ao. ob < obj_cnt (c_mem c) m \<Longrightarrow> m_objects st' (c_obj_name cf ob) = Some ao \<Longrightarrow>
      o_contents ao = a ob \<and> o_queue ao = q ob \<and> o_inflight ao = i ob"
    and recv: "\<And>y. c_recv c' y = obj_field st' [] o_received y" and resp: "c_resp c' = c_resp c"
  shows "c_rel g cf m np no c' (rstep prog e x)"
proof -
  obtain s h where x: "x = (s, h)" by (cases x)
  have L: "linked s h" and g: "cfg s = g" and cnt: "np \<le> pd_cnt (c_mem c) m" "no \<le> obj_cnt (c_mem c) m" "plat_can_stop (c_plat c)"
    and old: "c_resp c = y_resp (see s h)" "y_taint (see s h) monitor_pd = {}" "Agentic_Authority.plain g (see s h)"
    using rel unfolding c_rel_def x by simp_all
  note new = rstep_see[OF L, of prog e] rstep_linked[OF L, of prog e]
    and new' = rstep_see[OF st(2), of prog e] rstep_linked[OF st(2), of prog e]
  have L': "linked st' (c_seen c')" and g': "cfg st' = g" using new'(3,4) st(3) unfolding step by simp_all
  have see: "see st' (c_seen c') = see_run (rstep prog e x)"
    using new(1) new'(1) unfolding step x st(3,4)[unfolded x] g by simp
  have mem': "state_rel cf m (c_mem c') st'" unfolding mem by (rule state_rel_data[OF st(1) L' same data])
  note f = same[unfolded same_but_data_def]
  have "obj_field st' '''' o_response y = obj_field st '''' o_response y" for y
  proof -
    have "rel_option (\<lambda>ob ob'. \<exists>a q i r. ob' = ob\<lparr>o_contents := a, o_queue := q, o_inflight := i, o_received := r\<rparr>)
      (m_objects st y) (m_objects st' y)" using f by blast
    then show ?thesis by (cases rule: option.rel_cases) (auto simp: obj_field_def)
  qed
  then have "y_resp (see st' (c_seen c')) = y_resp (see st (c_seen c))" by (simp add: see_def fun_eq_iff)
  then have resp': "c_resp c' = y_resp (see_run (rstep prog e x))" using resp old(1) st(4) unfolding see x by simp
  have recv': "c_recv c' = y_recv (see_run (rstep prog e x))" unfolding see[symmetric] using recv by (simp add: see_def fun_eq_iff)
  have "taint_of st' = taint_of st" using f by (simp add: taint_of_def fun_eq_iff)
  then have "y_taint (see st' (c_seen c')) = y_taint (see st (c_seen c))" by (simp add: see_def)
  then have mon: "y_taint (see_run (rstep prog e x)) monitor_pd = {}" using old(2) st(4) unfolding see x by simp
  have pl: "Agentic_Authority.plain g (see_run (rstep prog e x))"
    unfolding x new(1) g by (rule outside_plain[OF old(3) e]) (use fit in \<open>simp add: x\<close>)
  have "linked (fst (rstep prog e x)) (snd (rstep prog e x))" "cfg (fst (rstep prog e x)) = g"
    using new(3,4) g unfolding x by simp_all
  moreover have "\<exists>st'. state_rel cf m (c_mem c') st' \<and> linked st' (c_seen c') \<and> cfg st' = g \<and> see st' (c_seen c') = see_run (rstep prog e x)"
    using mem' L' g' see by blast
  ultimately show ?thesis unfolding c_rel_def using cnt resp' recv' mon pl by (simp add: mem)
qed

section \<open>A step of a domain\<close>

text \<open>Nothing changes except what the domain is told.\<close>

lemma same_but_data_refl [simp]: "same_but_data st st"
proof -
  have "\<exists>a q i r. ob = ob\<lparr>o_contents := a, o_queue := q, o_inflight := i, o_received := r\<rparr>" for ob :: obj_state
    by (rule exI[of _ "o_contents ob"], rule exI[of _ "o_queue ob"], rule exI[of _ "o_inflight ob"], rule exI[of _ "o_received ob"]) simp
  then show ?thesis unfolding same_but_data_def by (auto intro!: option.rel_refl)
qed

lemma same_but_data_upd:
  assumes "m_objects st y = Some ob"
  shows "same_but_data st (st\<lparr>m_objects := (m_objects st)(y \<mapsto> ob\<lparr>o_contents := a, o_queue := q, o_inflight := i, o_received := r\<rparr>)\<rparr>)"
  using assms same_but_data_refl[of st] unfolding same_but_data_def by (auto simp: rel_option_iff)

lemma plat_same: "ps\<lparr>plat_contents := plat_contents ps, plat_queue := plat_queue ps, plat_inflight := plat_inflight ps\<rparr> = ps"
  by simp

text \<open>
  The three ways in which a step from outside ends: nothing changes, or one object changes, in the
  model and in the C state alike.
\<close>

context
  fixes g cf m np no c x prog e lim st
  assumes rel: "c_rel g cf m np no c x" and e: "\<not> by_monitor e" and fit: "fits g lim prog e (see_run x)"
    and st: "state_rel cf m (c_mem c) st" "linked st (c_seen c)" "cfg st = g" "see st (c_seen c) = see_run x"
begin

lemma recv_now: "c_recv c y = obj_field st [] o_received y"
proof -
  have "c_recv c = y_recv (see st (c_seen c))" using rel st(4) unfolding c_rel_def by simp
  then show ?thesis by (simp add: see_def)
qed

lemma resp_now: "c_resp c y = obj_field st '''' o_response y"
proof -
  have "c_resp c = y_resp (see st (c_seen c))" using rel st(4) unfolding c_rel_def by simp
  then show ?thesis by (simp add: see_def)
qed

lemma data_now:
  assumes "ob < obj_cnt (c_mem c) m" "m_objects st (c_obj_name cf ob) = Some ao"
  shows "o_contents ao = plat_contents (c_plat c) ob \<and> o_queue ao = plat_queue (c_plat c) ob \<and> o_inflight ao = plat_inflight (c_plat c) ob"
  using c_obj_at[OF st(1) assms(1)] assms(2) by (metis option.inject)

lemma outside_told:
  assumes "rstep prog e (st, c_seen c) = (st, h)"
  shows "c_rel g cf m np no (c\<lparr>c_seen := h\<rparr>) (rstep prog e x)"
  by (rule outside_match[OF rel e fit st, where st' = st and a = "plat_contents (c_plat c)" and q = "plat_queue (c_plat c)" and i = "plat_inflight (c_plat c)"])
    (use assms data_now recv_now in \<open>simp_all add: put_plat_same\<close>)

lemma outside_one:
  assumes ob: "ob < obj_cnt (c_mem c) m" and ao: "m_objects st (c_obj_name cf ob) = Some ao"
    and step: "rstep prog e (st, c_seen c) = (st\<lparr>m_objects := (m_objects st)(c_obj_name cf ob \<mapsto>
      ao\<lparr>o_contents := a, o_queue := q, o_inflight := i, o_received := r\<rparr>)\<rparr>, h)"
  shows "c_rel g cf m np no (c\<lparr>c_mem := put_plat ((c_plat c)\<lparr>plat_contents := (plat_contents (c_plat c))(ob := a),
      plat_queue := (plat_queue (c_plat c))(ob := q), plat_inflight := (plat_inflight (c_plat c))(ob := i)\<rparr>) (c_mem c),
    c_seen := h, c_recv := (c_recv c)(c_obj_name cf ob := r)\<rparr>) (rstep prog e x)"
proof (rule outside_match[OF rel e fit st, where a = "(plat_contents (c_plat c))(ob := a)" and
      q = "(plat_queue (c_plat c))(ob := q)" and i = "(plat_inflight (c_plat c))(ob := i)"])
  note op = base_state_rel_op[OF state_rel_base[OF st(1)]]
  let ?st = "st\<lparr>m_objects := (m_objects st)(c_obj_name cf ob \<mapsto> ao\<lparr>o_contents := a, o_queue := q, o_inflight := i, o_received := r\<rparr>)\<rparr>"
  show "same_but_data st ?st" by (rule same_but_data_upd[OF ao])
  show "o_contents ao' = ((plat_contents (c_plat c))(ob := a)) y \<and> o_queue ao' = ((plat_queue (c_plat c))(ob := q)) y \<and>
      o_inflight ao' = ((plat_inflight (c_plat c))(ob := i)) y"
    if y: "y < obj_cnt (c_mem c) m" and ao': "m_objects ?st (c_obj_name cf y) = Some ao'" for y ao'
  proof (cases "y = ob")
    case True
    then show ?thesis using ao' by auto
  next
    case False
    have "y < 32" "ob < 32" using y ob op_state_relD(8)[OF op] by simp_all
    then have "c_obj_name cf y \<noteq> c_obj_name cf ob" using False obj_name_eq'[OF op_state_relD(3)[OF op]] by blast
    then show ?thesis using ao' False data_now[OF y, of ao'] by simp
  qed
  show "rstep prog e (st, c_seen c) = (?st, c_seen (c\<lparr>c_mem := put_plat ((c_plat c)\<lparr>plat_contents := (plat_contents (c_plat c))(ob := a),
      plat_queue := (plat_queue (c_plat c))(ob := q), plat_inflight := (plat_inflight (c_plat c))(ob := i)\<rparr>) (c_mem c),
    c_seen := h, c_recv := (c_recv c)(c_obj_name cf ob := r)\<rparr>))" using step by simp
qed (use recv_now in \<open>auto simp: obj_field_def\<close>)

end

lemma upd_order:
  "ao\<lparr>o_received := r, o_queue := q\<rparr> = ao\<lparr>o_queue := q, o_received := r\<rparr>"
  "ao\<lparr>o_received := r, o_inflight := q\<rparr> = ao\<lparr>o_inflight := q, o_received := r\<rparr>"
  "ao\<lparr>o_queue := q, o_received := o_received ao\<rparr> = ao\<lparr>o_queue := q\<rparr>"
  "ao\<lparr>o_inflight := q, o_received := o_received ao\<rparr> = ao\<lparr>o_inflight := q\<rparr>" for ao :: obj_state
  by (rule obj_state.equality; simp)+

lemma attempt_quiet:
  assumes "exec_raw a s = Some (v, t)" "m_caps t = m_caps s" "m_next_id t = m_next_id s"
  shows "attempt s (Some a) = Some (v, t)"
  using assms leave_same_caps[OF assms(2,3)] by (simp add: attempt_def exec_action_def)

lemma attempt_not: "exec_raw a s = None \<Longrightarrow> attempt s (Some a) = None"
  by (simp add: attempt_def exec_action_def)

context
  fixes g cf m np no c x prog e lim st
  assumes rel: "c_rel g cf m np no c x" and e: "\<not> by_monitor e" and fit: "fits g lim prog e (see_run x)"
    and st: "state_rel cf m (c_mem c) st" "linked st (c_seen c)" "cfg st = g" "see st (c_seen c) = see_run x"
begin

lemma one_contents:
  assumes "ob < obj_cnt (c_mem c) m" "m_objects st (c_obj_name cf ob) = Some ao"
    and "rstep prog e (st, c_seen c) = (st\<lparr>m_objects := (m_objects st)(c_obj_name cf ob \<mapsto> ao\<lparr>o_contents := a\<rparr>)\<rparr>, h)"
  shows "c_rel g cf m np no ((on_plat (set_contents ob a) c)\<lparr>c_seen := h\<rparr>) (rstep prog e x)"
proof -
  have ao: "ao\<lparr>o_contents := a, o_queue := o_queue ao, o_inflight := o_inflight ao, o_received := o_received ao\<rparr> = ao\<lparr>o_contents := a\<rparr>" by simp
  have r: "c_recv c (c_obj_name cf ob) = o_received ao" using recv_now[OF rel e fit st] assms(2) by (simp add: obj_field_def)
  have "(on_plat (set_contents ob a) c)\<lparr>c_seen := h\<rparr> = c\<lparr>c_mem := put_plat ((c_plat c)\<lparr>plat_contents := (plat_contents (c_plat c))(ob := a),
      plat_queue := (plat_queue (c_plat c))(ob := o_queue ao), plat_inflight := (plat_inflight (c_plat c))(ob := o_inflight ao)\<rparr>) (c_mem c),
    c_seen := h, c_recv := (c_recv c)(c_obj_name cf ob := o_received ao)\<rparr>"
    using data_now[OF rel e fit st assms(1,2)] r[symmetric] by (simp add: on_plat_def set_contents_def)
  then show ?thesis using outside_one[OF rel e fit st assms(1,2), where a = a and q = "o_queue ao" and i = "o_inflight ao" and r = "o_received ao" and h = h] assms(3) unfolding ao by simp
qed

lemma one_queue:
  assumes "ob < obj_cnt (c_mem c) m" "m_objects st (c_obj_name cf ob) = Some ao"
    and "rstep prog e (st, c_seen c) = (st\<lparr>m_objects := (m_objects st)(c_obj_name cf ob \<mapsto> ao\<lparr>o_queue := q, o_received := o_received ao @ ds\<rparr>)\<rparr>, h)"
  shows "c_rel g cf m np no ((on_plat (set_queue ob q) (acts_on (c_obj_name cf ob) ds c))\<lparr>c_seen := h\<rparr>) (rstep prog e x)"
proof -
  have ao: "ao\<lparr>o_contents := o_contents ao, o_queue := q, o_inflight := o_inflight ao, o_received := r\<rparr> = ao\<lparr>o_queue := q, o_received := r\<rparr>" for r by simp
  have r: "c_recv c (c_obj_name cf ob) = o_received ao" using recv_now[OF rel e fit st] assms(2) by (simp add: obj_field_def)
  have "(on_plat (set_queue ob q) (acts_on (c_obj_name cf ob) ds c))\<lparr>c_seen := h\<rparr> = c\<lparr>c_mem := put_plat ((c_plat c)\<lparr>plat_contents := (plat_contents (c_plat c))(ob := o_contents ao),
      plat_queue := (plat_queue (c_plat c))(ob := q), plat_inflight := (plat_inflight (c_plat c))(ob := o_inflight ao)\<rparr>) (c_mem c),
    c_seen := h, c_recv := (c_recv c)(c_obj_name cf ob := o_received ao @ ds)\<rparr>"
    using data_now[OF rel e fit st assms(1,2)] r[symmetric] by (simp add: on_plat_def set_queue_def acts_on_def)
  then show ?thesis using outside_one[OF rel e fit st assms(1,2), where a = "o_contents ao" and q = q and i = "o_inflight ao" and r = "o_received ao @ ds" and h = h] assms(3) unfolding ao by simp
qed

lemma one_inflight:
  assumes "ob < obj_cnt (c_mem c) m" "m_objects st (c_obj_name cf ob) = Some ao"
    and "rstep prog e (st, c_seen c) = (st\<lparr>m_objects := (m_objects st)(c_obj_name cf ob \<mapsto> ao\<lparr>o_inflight := q, o_received := o_received ao @ ds\<rparr>)\<rparr>, h)"
  shows "c_rel g cf m np no ((on_plat (set_inflight ob q) (acts_on (c_obj_name cf ob) ds c))\<lparr>c_seen := h\<rparr>) (rstep prog e x)"
proof -
  have ao: "ao\<lparr>o_contents := o_contents ao, o_queue := o_queue ao, o_inflight := q, o_received := r\<rparr> = ao\<lparr>o_inflight := q, o_received := r\<rparr>" for r by simp
  have r: "c_recv c (c_obj_name cf ob) = o_received ao" using recv_now[OF rel e fit st] assms(2) by (simp add: obj_field_def)
  have "(on_plat (set_inflight ob q) (acts_on (c_obj_name cf ob) ds c))\<lparr>c_seen := h\<rparr> = c\<lparr>c_mem := put_plat ((c_plat c)\<lparr>plat_contents := (plat_contents (c_plat c))(ob := o_contents ao),
      plat_queue := (plat_queue (c_plat c))(ob := o_queue ao), plat_inflight := (plat_inflight (c_plat c))(ob := q)\<rparr>) (c_mem c),
    c_seen := h, c_recv := (c_recv c)(c_obj_name cf ob := o_received ao @ ds)\<rparr>"
    using data_now[OF rel e fit st assms(1,2)] r[symmetric] by (simp add: on_plat_def set_inflight_def acts_on_def)
  then show ?thesis using outside_one[OF rel e fit st assms(1,2), where a = "o_contents ao" and q = "o_queue ao" and i = q and r = "o_received ao @ ds" and h = h] assms(3) unfolding ao by simp
qed

lemma one_received:
  assumes "ob < obj_cnt (c_mem c) m" "m_objects st (c_obj_name cf ob) = Some ao"
    and "rstep prog e (st, c_seen c) = (st\<lparr>m_objects := (m_objects st)(c_obj_name cf ob \<mapsto> ao\<lparr>o_received := o_received ao @ ds\<rparr>)\<rparr>, h)"
  shows "c_rel g cf m np no ((acts_on (c_obj_name cf ob) ds c)\<lparr>c_seen := h\<rparr>) (rstep prog e x)"
proof -
  have "ao\<lparr>o_queue := o_queue ao, o_received := r\<rparr> = ao\<lparr>o_received := r\<rparr>" for r by simp
  moreover have "on_plat (set_queue ob (o_queue ao)) (acts_on (c_obj_name cf ob) ds c) = acts_on (c_obj_name cf ob) ds c"
    using data_now[OF rel e fit st assms(1,2)] by (simp add: on_plat_def set_queue_def acts_on_def put_plat_def)
  ultimately show ?thesis using one_queue[OF assms(1,2), where q = "o_queue ao" and ds = ds and h = h] assms(3) by simp
qed

end

text \<open>What a filled slot means in the model.\<close>

lemma slot_facts:
  assumes rel: "c_rel g cf m np no c x"
    and st: "state_rel cf m (c_mem c) st" "linked st (c_seen c)" "cfg st = g" "see st (c_seen c) = see_run x"
    and some: "c_slot cf m c p k = Some (ob, r, b)"
  obtains cid ac ao ap where "cap_at (m_caps st) (p, k) = Some cid" "m_caps st cid = Some ac"
    "c_holder ac = p" "p \<noteq> monitor_pd" "c_obj ac = c_obj_name cf ob" "c_rights ac = bits_to_rights r"
    "c_badge ac = (if b = 0 then None else Some (unat b))" "ob < obj_cnt (c_mem c) m"
    "m_objects st (c_obj_name cf ob) = Some ao" "m_pds st p = Some ap" "g_kind g (c_obj_name cf ob) = Some (o_kind ao)"
    "Write \<in> bits_to_rights r \<or> Call \<in> bits_to_rights r \<Longrightarrow> admits ao (p_taint ap)"
    "Read \<in> bits_to_rights r \<Longrightarrow> is_mem g (c_obj_name cf ob) \<Longrightarrow> o_label ao \<subseteq> p_taint ap"
    "Call \<in> bits_to_rights r \<Longrightarrow> o_kind ao = Tool \<Longrightarrow> o_label ao \<subseteq> p_taint ap"
    "Grant \<notin> bits_to_rights r"
proof -
  note wf = linkedD(5)[OF st(2)]
  obtain cid ac where c: "cap_at (m_caps st) (p, k) = Some cid" "m_caps st cid = Some ac"
    "c_holder ac = p" "p \<noteq> monitor_pd" "c_obj ac = c_obj_name cf ob" "c_rights ac = bits_to_rights r"
    "c_badge ac = (if b = 0 then None else Some (unat b))" "ob < obj_cnt (c_mem c) m"
    using c_slot_some[OF st(1) wf some] by metis
  obtain ao ap where o: "m_objects st (c_obj_name cf ob) = Some ao" "m_pds st p = Some ap"
    using wf_capD[OF wf c(2)] c(3,5) unfolding wf_cap_def by auto
  have pl: "Agentic_Authority.plain g (see st (c_seen c))" using rel unfolding c_rel_def st(4) by simp
  have y: "y_caps (see st (c_seen c)) p k = Some (kcap_of (m_caps st) cid ac)"
    using c(1,2) by (simp add: see_def see_caps_def)
  have t: "y_taint (see st (c_seen c)) p = p_taint ap" using o(2) by (simp add: see_def taint_of_def)
  have l: "g_label g (c_obj_name cf ob) = o_label ao" "g_kind g (c_obj_name cf ob) = Some (o_kind ao)"
    using cfg_some(1,2)[OF o(1)] st(3) by simp_all
  note k = kcap_of_def[of "m_caps st" cid ac]
  have adm: "admits ao (p_taint ap)" if "Write \<in> bits_to_rights r \<or> Call \<in> bits_to_rights r"
    using core_flow[OF linkedD(1)[OF st(2)]] c o that unfolding inv_flow_admissible_def by metis
  have lab: "labelled g (see st (c_seen c))" using pl unfolding Agentic_Authority.plain_def by blast
  have rd: "o_label ao \<subseteq> p_taint ap" if "Read \<in> bits_to_rights r" "is_mem g (c_obj_name cf ob)"
    using labelledD(2)[OF lab y] that c(5,6) l(1) t by (simp add: k)
  have cl: "o_label ao \<subseteq> p_taint ap" if "Call \<in> bits_to_rights r" "o_kind ao = Tool"
    using plain_call[OF pl y] that c(5,6) l t by (simp add: k)
  have gr: "Grant \<notin> bits_to_rights r" using labelledD(1)[OF lab y] c(6) by (simp add: k)
  show ?thesis by (rule that[OF c o l(2) adm rd cl gr]) assumption+
qed

lemma dom_step_matches:
  assumes rel: "c_rel g cf m np no c x" and fit: "fits g lim prog (Go p) (see_run x)"
    and st: "state_rel cf m (c_mem c) st" "linked st (c_seen c)" "cfg st = g" "see st (c_seen c) = see_run x"
    and a: "a = prog p (c_seen c p) (taint_of st p) (see_caps (m_caps st) p)"
  shows "c_rel g cf m np no (dom_does g cf m p a c) (rstep prog (Go p) x)"
proof -
  have e: "\<not> by_monitor (Go p)" by (simp add: by_monitor_def)
  note told = outside_told[OF rel e fit st]
  have go: "rstep prog (Go p) (st, c_seen c) = (if a = DIdle then (st, c_seen c)
      else case attempt st (dom_act st p a) of None \<Rightarrow> (st, log {p} Refused (c_seen c)) | Some (v, s') \<Rightarrow> (s', log {p} (told v) (c_seen c)))"
    unfolding a by (simp add: Let_def)
  have refused: "c_rel g cf m np no (tells {p} Refused c) (rstep prog (Go p) x)"
    if "a \<noteq> DIdle" "attempt st (dom_act st p a) = None"
    unfolding tells_def by (rule told) (use that go in simp)
  have did: "rstep prog (Go p) (st, c_seen c) = (s', log {p} (told v) (c_seen c))"
    if "a \<noteq> DIdle" "dom_act st p a = Some act" "exec_raw act st = Some (v, s')" "m_caps s' = m_caps st" "m_next_id s' = m_next_id st" for act v s'
    using go that(1,2) attempt_quiet[OF that(3-5)] by simp
  have no: "c_rel g cf m np no (tells {p} Refused c) (rstep prog (Go p) x)"
    if "exec_raw act st = None" "dom_act st p a = Some act" "a \<noteq> DIdle" for act
    using refused[OF that(3)] attempt_not[OF that(1)] that(2) by simp
  have empty: "attempt st None = None" by (simp add: attempt_def)
  note none = c_slot_none[OF rel st(4)]
  show ?thesis
  proof (cases a)
    case (DRead k)
    show ?thesis
    proof (cases "c_slot cf m c p k")
      case None
      then show ?thesis using refused none[OF None] empty unfolding DRead by simp
    next
      case (Some s)
      obtain ob r b where s: "s = (ob, r, b)" by (cases s)
      obtain cid ac ao ap where f: "cap_at (m_caps st) (p, k) = Some cid" "m_caps st cid = Some ac" "c_holder ac = p" "p \<noteq> monitor_pd"
          "c_obj ac = c_obj_name cf ob" "c_rights ac = bits_to_rights r" "ob < obj_cnt (c_mem c) m"
          "m_objects st (c_obj_name cf ob) = Some ao" "m_pds st p = Some ap" "g_kind g (c_obj_name cf ob) = Some (o_kind ao)"
          "Read \<in> bits_to_rights r \<Longrightarrow> is_mem g (c_obj_name cf ob) \<Longrightarrow> o_label ao \<subseteq> p_taint ap"
        by (rule slot_facts[OF rel st Some[unfolded s]], rule that; (assumption | blast))
      have act: "dom_act st p a = Some (ActRead p cid)" unfolding DRead using f(1) by simp
      have mem: "is_mem g (c_obj_name cf ob) \<longleftrightarrow> o_kind ao = Buffer \<or> o_kind ao = Store" using f(10) by (simp add: is_mem_def)
      show ?thesis
      proof (cases "Read \<in> bits_to_rights r \<and> is_mem g (c_obj_name cf ob)")
        case True
        have ex: "exec_raw (ActRead p cid) st = Some (RetStr (o_contents ao), st)"
          using f(2,3,5,6,8) True mem do_taint_idle[OF f(9) f(11)] by (simp add: exec_raw_def)
        have "c_rel g cf m np no (c\<lparr>c_seen := log {p} (told (RetStr (o_contents ao))) (c_seen c)\<rparr>) (rstep prog (Go p) x)"
          by (rule told, rule did[OF _ act ex]) (simp_all add: DRead)
        then show ?thesis using True data_now[OF rel e fit st f(7,8)] unfolding DRead dom_does.simps Some s
          by (simp add: tells_def told_def)
      next
        case False
        have "exec_raw (ActRead p cid) st = None" using f(2,3,5,6,8) False mem by (auto simp: exec_raw_def)
        then have "c_rel g cf m np no (tells {p} Refused c) (rstep prog (Go p) x)" using no[OF _ act] DRead by simp
        then show ?thesis unfolding DRead dom_does.simps Some s option.case prod.case if_not_P[OF False] .
      qed
    qed
  next
    case (DWrite k d)
    show ?thesis
    proof (cases "c_slot cf m c p k")
      case None
      then show ?thesis using refused none[OF None] empty unfolding DWrite by simp
    next
      case (Some s)
      obtain ob r b where s: "s = (ob, r, b)" by (cases s)
      obtain cid ac ao ap where f: "cap_at (m_caps st) (p, k) = Some cid" "m_caps st cid = Some ac" "c_holder ac = p" "p \<noteq> monitor_pd"
          "c_obj ac = c_obj_name cf ob" "c_rights ac = bits_to_rights r" "c_badge ac = (if b = 0 then None else Some (unat b))"
          "ob < obj_cnt (c_mem c) m" "m_objects st (c_obj_name cf ob) = Some ao" "m_pds st p = Some ap" "g_kind g (c_obj_name cf ob) = Some (o_kind ao)"
          "Write \<in> bits_to_rights r \<or> Call \<in> bits_to_rights r \<Longrightarrow> admits ao (p_taint ap)"
        by (rule slot_facts[OF rel st Some[unfolded s]], rule that; (assumption | blast))
      let ?mem = "o_kind ao = Buffer \<or> o_kind ao = Store"
      have mem: "is_mem g (c_obj_name cf ob) \<longleftrightarrow> ?mem" using f(11) by (simp add: is_mem_def)
      have act: "dom_act st p a = Some (if ?mem then ActWrite p cid d else ActSend p cid d)"
        unfolding DWrite using f(1,2,5,9) by (auto simp: is_memory_def)
      consider "Write \<notin> bits_to_rights r" | "Write \<in> bits_to_rights r" ?mem | "Write \<in> bits_to_rights r" "\<not> ?mem" "o_kind ao = Tool" "b \<noteq> 0"
        | "Write \<in> bits_to_rights r" "\<not> ?mem" "\<not> (o_kind ao = Tool \<and> b \<noteq> 0)" by blast
      then show ?thesis
      proof cases
        case 1
        have "exec_raw (if ?mem then ActWrite p cid d else ActSend p cid d) st = None" using f(2,3,5,6,9) 1 by (simp add: exec_raw_def)
        then have "c_rel g cf m np no (tells {p} Refused c) (rstep prog (Go p) x)" by (rule no[OF _ act]) (simp add: DWrite)
        then show ?thesis unfolding DWrite dom_does.simps Some s option.case prod.case using 1 by simp
      next
        case 2
        have ex: "exec_raw (ActWrite p cid d) st = Some (RetUnit, st\<lparr>m_objects := (m_objects st)(c_obj_name cf ob \<mapsto> ao\<lparr>o_contents := d\<rparr>)\<rparr>)"
          using f 2 by (auto simp: exec_raw_def)
        have "c_rel g cf m np no ((on_plat (set_contents ob d) c)\<lparr>c_seen := log {p} (told RetUnit) (c_seen c)\<rparr>) (rstep prog (Go p) x)"
          by (rule one_contents[OF rel e fit st f(8,9)], rule did[OF _ _ ex]) (use act 2 in \<open>simp_all add: DWrite\<close>)
        then show ?thesis using 2 mem unfolding DWrite dom_does.simps Some s by (simp add: tells_def told_def on_plat_def)
      next
        case 3
        have ex: "exec_raw (ActSend p cid d) st = Some (RetUnit, st\<lparr>m_objects := (m_objects st)(c_obj_name cf ob \<mapsto>
            ao\<lparr>o_queue := o_queue ao @ [(unat b, p, d)], o_received := o_received ao @ []\<rparr>)\<rparr>)"
          using f 3 by (simp add: exec_raw_def Let_def upd_order)
        have "c_rel g cf m np no ((on_plat (set_queue ob (o_queue ao @ [(unat b, p, d)])) (acts_on (c_obj_name cf ob) [] c))\<lparr>c_seen := log {p} (told RetUnit) (c_seen c)\<rparr>) (rstep prog (Go p) x)"
          by (rule one_queue[OF rel e fit st f(8,9)], rule did[OF _ _ ex]) (use act 3 in \<open>simp_all add: DWrite\<close>)
        then show ?thesis using 3 mem f(11) data_now[OF rel e fit st f(8,9)] unfolding DWrite dom_does.simps Some s
          by (simp add: tells_def told_def on_plat_def acts_on_def)
      next
        case 4
        have "exec_raw (ActSend p cid d) st = None" using f(2,3,5,6,7,9,10) 4 by (auto simp: exec_raw_def)
        then have "c_rel g cf m np no (tells {p} Refused c) (rstep prog (Go p) x)" by (rule no[OF _ act[unfolded if_not_P[OF 4(2)]]]) (simp add: DWrite)
        then show ?thesis unfolding DWrite dom_does.simps Some s option.case prod.case using 4 mem f(11) by auto
      qed
    qed
  next
    case (DCall k d hold)
    show ?thesis
    proof (cases "c_slot cf m c p k")
      case None
      then show ?thesis using refused none[OF None] empty unfolding DCall by simp
    next
      case (Some s)
      obtain ob r b where s: "s = (ob, r, b)" by (cases s)
      obtain cid ac ao ap where f: "cap_at (m_caps st) (p, k) = Some cid" "m_caps st cid = Some ac" "c_holder ac = p" "p \<noteq> monitor_pd"
          "c_obj ac = c_obj_name cf ob" "c_rights ac = bits_to_rights r" "c_badge ac = (if b = 0 then None else Some (unat b))"
          "ob < obj_cnt (c_mem c) m" "m_objects st (c_obj_name cf ob) = Some ao" "m_pds st p = Some ap" "g_kind g (c_obj_name cf ob) = Some (o_kind ao)"
          "Write \<in> bits_to_rights r \<or> Call \<in> bits_to_rights r \<Longrightarrow> admits ao (p_taint ap)"
          "Call \<in> bits_to_rights r \<Longrightarrow> o_kind ao = Tool \<Longrightarrow> o_label ao \<subseteq> p_taint ap"
        by (rule slot_facts[OF rel st Some[unfolded s]], rule that; (assumption | blast))
      have act: "dom_act st p a = Some (ActCall p cid d hold)" unfolding DCall using f(1) by simp
      have san: "g_san g (c_obj_name cf ob) = sink_of st ao" and ans: "g_answer g (c_obj_name cf ob) u w = [o_answer ao u w]" for u w
        using cfg_some(5,6)[OF f(9)] st(3) by simp_all
      consider "Call \<notin> bits_to_rights r" | "Call \<in> bits_to_rights r" "o_kind ao = Sanitiser"
        | "Call \<in> bits_to_rights r" "o_kind ao = Tool" "b \<noteq> 0" hold | "Call \<in> bits_to_rights r" "o_kind ao = Tool" "b \<noteq> 0" "\<not> hold"
        | "Call \<in> bits_to_rights r" "o_kind ao \<noteq> Sanitiser" "\<not> (o_kind ao = Tool \<and> b \<noteq> 0)" by blast
      then show ?thesis
      proof cases
        case 1
        have "exec_raw (ActCall p cid d hold) st = None" using f(2,3,5,6,9) 1 by (simp add: exec_raw_def)
        then have "c_rel g cf m np no (tells {p} Refused c) (rstep prog (Go p) x)" by (rule no[OF _ act]) (simp add: DCall)
        then show ?thesis unfolding DCall dom_does.simps Some s option.case prod.case using 1 by (simp add: Let_def)
      next
        case 2
        show ?thesis
        proof (cases "\<exists>snk so. o_sink ao = Some snk \<and> m_objects st snk = Some so \<and> o_filter ao d")
          case True
          then obtain snk so where k: "o_sink ao = Some snk" "m_objects st snk = Some so" "o_filter ao d" by blast
          have g: "g_san g (c_obj_name cf ob) = Some (snk, o_filter ao)" using k 2 by (simp add: san sink_of_def)
          note op = base_state_rel_op[OF state_rel_base[OF st(1)]]
          obtain o2 where o2: "o2 < obj_cnt (c_mem c) m" "snk = c_obj_name cf o2" using op_state_relD(10)[OF op] k(2) by blast
          have ex: "exec_raw (ActCall p cid d hold) st = Some (RetStrOpt (Some ''delivered''), st\<lparr>m_objects := (m_objects st)(snk \<mapsto> so\<lparr>o_received := o_received so @ [d]\<rparr>)\<rparr>)"
            using f(2,3,5,6,9) k 2 by (simp add: exec_raw_def Let_def)
          have "c_rel g cf m np no ((acts_on snk [d] c)\<lparr>c_seen := log {p} (told (RetStrOpt (Some ''delivered''))) (c_seen c)\<rparr>) (rstep prog (Go p) x)"
            unfolding o2(2) by (rule one_received[OF rel e fit st o2(1) k(2)[unfolded o2(2)]], rule did[OF _ act ex[unfolded o2(2)]]) (simp_all add: DCall)
          then show ?thesis using 2 f(11) g k(3) unfolding DCall dom_does.simps Some s by (simp add: tells_def told_def acts_on_def Let_def)
        next
          case False
          have "exec_raw (ActCall p cid d hold) st = None" using f(2,3,5,6,9) 2 False by (auto simp: exec_raw_def split: option.split)
          then have "c_rel g cf m np no (tells {p} Refused c) (rstep prog (Go p) x)" using no[OF _ act] DCall by simp
          moreover have "case g_san g (c_obj_name cf ob) of Some (snk, ok) \<Rightarrow> \<not> ok d | None \<Rightarrow> True"
            using False unfolding san sink_of_def by (auto split: option.split)
          ultimately show ?thesis using 2 f(11) unfolding DCall dom_does.simps Some s by (auto simp: Let_def split: option.split)
        qed
      next
        case 3
        have ex: "exec_raw (ActCall p cid d hold) st = Some (RetStrOpt None, st\<lparr>m_objects := (m_objects st)(c_obj_name cf ob \<mapsto>
            ao\<lparr>o_inflight := o_inflight ao @ [(unat b, p, d)], o_received := o_received ao @ []\<rparr>)\<rparr>)"
          using f 3 by (simp add: exec_raw_def Let_def upd_order)
        have "c_rel g cf m np no ((on_plat (set_inflight ob (o_inflight ao @ [(unat b, p, d)])) (acts_on (c_obj_name cf ob) [] c))\<lparr>c_seen := log {p} (told (RetStrOpt None)) (c_seen c)\<rparr>) (rstep prog (Go p) x)"
          by (rule one_inflight[OF rel e fit st f(8,9)], rule did[OF _ act ex]) (simp_all add: DCall)
        then show ?thesis using 3 f(11) data_now[OF rel e fit st f(8,9)] unfolding DCall dom_does.simps Some s
          by (simp add: tells_def told_def on_plat_def acts_on_def Let_def)
      next
        case 4
        let ?v = "RetStrOpt (Some (o_answer ao (o_response ao) (o_received ao @ [d])))"
        have idle: "do_taint p (o_label ao) (st\<lparr>m_objects := M\<rparr>) = st\<lparr>m_objects := M\<rparr>" for M
          by (rule do_taint_idle[of _ _ ap]) (use f(10,13) 4 in simp_all)
        have ex: "exec_raw (ActCall p cid d hold) st = Some (?v, st\<lparr>m_objects := (m_objects st)(c_obj_name cf ob \<mapsto> ao\<lparr>o_received := o_received ao @ [d]\<rparr>)\<rparr>)"
          using f 4 idle by (simp add: exec_raw_def Let_def)
        have "c_rel g cf m np no ((acts_on (c_obj_name cf ob) [d] c)\<lparr>c_seen := log {p} (told ?v) (c_seen c)\<rparr>) (rstep prog (Go p) x)"
          by (rule one_received[OF rel e fit st f(8,9)], rule did[OF _ act ex]) (simp_all add: DCall)
        then show ?thesis using 4 f(9,11) recv_now[OF rel e fit st, of "c_obj_name cf ob"] resp_now[OF rel e fit st, of "c_obj_name cf ob"]
          unfolding DCall dom_does.simps Some s by (simp add: tells_def told_def acts_on_def Let_def ans obj_field_def)
      next
        case 5
        have "exec_raw (ActCall p cid d hold) st = None" using f(2,3,5,6,7,9,10) 5 by (auto simp: exec_raw_def)
        then have "c_rel g cf m np no (tells {p} Refused c) (rstep prog (Go p) x)" by (rule no[OF _ act]) (simp add: DCall)
        then show ?thesis unfolding DCall dom_does.simps Some s option.case prod.case using 5 f(11) by (auto simp: Let_def)
      qed
    qed
  next
    case (DCopy k R)
    have "y_seen (see_run x) p = c_seen c p" "y_taint (see_run x) p = taint_of st p" "y_caps (see_run x) p = see_caps (m_caps st) p"
      unfolding st(4)[symmetric] by (simp_all add: see_def)
    then have "\<forall>k R. a = DCopy k R \<longrightarrow> R = {}" using fit unfolding a by simp
    then have "R = {}" using DCopy by blast
    then have "attempt st (dom_act st p a) = None" unfolding DCopy
      by (auto simp: attempt_def exec_action_def exec_raw_def split: option.split)
    then show ?thesis using refused DCopy by simp
  next
    case (DGive k via q)
    have "attempt st (dom_act st p a) = None"
    proof (cases "cap_at (m_caps st) (p, k)")
      case None
      then show ?thesis unfolding DGive by (simp add: attempt_def)
    next
      case (Some cid)
      show ?thesis
      proof (cases "cap_at (m_caps st) (p, via)")
        case None
        then show ?thesis unfolding DGive by (simp add: attempt_def split: option.split)
      next
        case v: (Some vid)
        then obtain vc where vc: "m_caps st vid = Some vc" unfolding cap_at_iff[OF linkedD(5)[OF st(2)]] at_slot_def by blast
        have "y_caps (see_run x) p via = Some (kcap_of (m_caps st) vid vc)"
          unfolding st(4)[symmetric] using v vc by (simp add: see_def see_caps_def)
        moreover have "labelled g (see_run x)" using rel unfolding c_rel_def Agentic_Authority.plain_def by blast
        ultimately have "Grant \<notin> c_rights vc" using labelledD(1) by (fastforce simp: kcap_of_def)
        then have "exec_raw (ActTransfer p cid vid q) st = None" using vc by (simp add: exec_raw_def split: option.split)
        then show ?thesis using Some v unfolding DGive by (simp add: attempt_not)
      qed
    qed
    then show ?thesis using refused DGive by simp
  next
    case DIdle
    then show ?thesis using told[of "c_seen c"] go by simp
  qed
qed

section \<open>A step of a tool server\<close>

lemma reply_taints_idle:
  assumes "\<And>b p d. (b, p, d) \<in> set calls \<Longrightarrow> l \<subseteq> taint_of s p"
  shows "reply_taints l calls s = s"
  using assms
proof (induction calls)
  case Nil
  then show ?case by (simp add: reply_taints_def)
next
  case (Cons a calls)
  obtain b p d where a: "a = (b, p, d)" by (cases a)
  have "(if m_pds s p \<noteq> None then do_taint p l s else s) = s"
  proof (cases "m_pds s p")
    case (Some pd)
    then have "l \<subseteq> p_taint pd" using Cons.prems[of b p d] by (simp add: a taint_of_def)
    then show ?thesis using do_taint_idle[OF Some] by simp
  qed simp
  moreover have "reply_taints l calls s = s" using Cons by (metis list.set_intros(2))
  ultimately show ?case by (simp add: reply_taints_def a)
qed

lemma map_text: "map (\<lambda>(_, _, d). d) ms = map (snd \<circ> snd) ms"
  by (induction ms) auto

lemma find_in: "find P ms = Some w \<Longrightarrow> w \<in> set ms"
  by (metis find_Some_iff nth_mem)

lemma srv_step_matches:
  assumes rel: "c_rel g cf m np no c x" and fit: "fits g lim prog (Serve y server) (see_run x)"
    and st: "state_rel cf m (c_mem c) st" "linked st (c_seen c)" "cfg st = g" "see st (c_seen c) = see_run x"
    and a: "a = server (yobj_view g (g_label g y) (see st (c_seen c)))"
  shows "c_rel g cf m np no (srv_does g cf m y a c) (rstep prog (Serve y server) x)"
proof -
  let ?e = "Serve y server"
  have e: "\<not> by_monitor ?e" by (simp add: by_monitor_def)
  note told = outside_told[OF rel e fit st]
  note op = base_state_rel_op[OF state_rel_base[OF st(1)]]
  have go: "rstep prog ?e (st, c_seen c) = (case attempt st (srv_act y a) of None \<Rightarrow> (st, c_seen c)
      | Some (_, s') \<Rightarrow> (s', answered st y a (c_seen c)))"
    unfolding a st(3)[symmetric] by (simp add: Let_def)
  have quiet: "c_rel g cf m np no c (rstep prog ?e x)" if "attempt st (srv_act y a) = None"
    using told[of "c_seen c"] go that by simp
  have did: "rstep prog ?e (st, c_seen c) = (s', answered st y a (c_seen c))"
    if "srv_act y a = Some act" "exec_raw act st = Some (v, s')" "m_caps s' = m_caps st" "m_next_id s' = m_next_id st" for act v s'
    using go that(1) attempt_quiet[OF that(2-4)] by simp
  have pl: "Agentic_Authority.plain g (see st (c_seen c))" using rel unfolding c_rel_def st(4) by simp
  have wait: "o_label ao \<subseteq> taint_of st p" if "m_objects st z = Some ao" "(b, p, d) \<in> set (o_inflight ao)" for z ao b p d
  proof -
    have "(b, p, d) \<in> set (y_calls (see st (c_seen c)) z)" using that by (simp add: see_def obj_field_def)
    from plain_wait[OF pl this] show ?thesis using cfg_some(2)[OF that(1)] st(3) by (simp add: see_def)
  qed
  have none: "m_objects st z = None" if "\<And>ob. ob < obj_cnt (c_mem c) m \<Longrightarrow> c_obj_name cf ob \<noteq> z" for z
  proof -
    have "z \<notin> c_obj_name cf ` {ob. ob < obj_cnt (c_mem c) m}" using that by (auto simp del: not_less)
    then show ?thesis unfolding op_state_relD(10)[OF op, symmetric] by (simp add: domIff)
  qed
  show ?thesis
  proof (cases rule: c_ob_cases[OF op_state_relD(3,8)[OF op], of y])
    case 1
    note n = none[OF 1(2)]
    show ?thesis
    proof (cases a)
      case (VFill z d)
      have "g_kind g y = None" using n st(3) by auto
      then have "srv_does g cf m y a c = c" unfolding VFill by (simp split: option.split)
      moreover have "attempt st (srv_act y a) = None" unfolding VFill using n by (simp add: attempt_not exec_raw_def)
      ultimately show ?thesis using quiet by simp
    next
      case VRest
      then show ?thesis using quiet by (simp add: attempt_def)
    qed (use quiet n 1(1) in \<open>simp_all add: attempt_not exec_raw_def\<close>)
  next
    case (2 ob)
    obtain ao where ao: "m_objects st (c_obj_name cf ob) = Some ao" by (rule c_obj_at[OF st(1) 2(1)])
    note d = data_now[OF rel e fit st 2(1) ao]
    have ans: "g_answer g (c_obj_name cf ob) u w = [o_answer ao u w]" for u w using cfg_some(6)[OF ao] st(3) by simp
    have now: "c_recv c (c_obj_name cf ob) = o_received ao" "c_resp c (c_obj_name cf ob) = o_response ao"
      using recv_now[OF rel e fit st] resp_now[OF rel e fit st] ao by (simp_all add: obj_field_def)
    show ?thesis
    proof (cases a)
      case VTake
      have ex: "exec_raw (SrvProcess y) st = Some (RetNat (length (o_queue ao)), st\<lparr>m_objects := (m_objects st)(c_obj_name cf ob \<mapsto>
          ao\<lparr>o_queue := [], o_received := o_received ao @ map (snd \<circ> snd) (o_queue ao)\<rparr>)\<rparr>)"
        using ao unfolding 2(2) by (simp add: exec_raw_def Let_def map_text upd_order)
      have "c_rel g cf m np no ((on_plat (set_queue ob []) (acts_on (c_obj_name cf ob) (map (snd \<circ> snd) (o_queue ao)) c))\<lparr>c_seen := c_seen c\<rparr>) (rstep prog ?e x)"
        by (rule one_queue[OF rel e fit st 2(1) ao]) (use did[OF _ ex] in \<open>simp add: VTake answered_def\<close>)
      then show ?thesis unfolding VTake srv_does.simps 2(3) using d by (simp add: 2(2) on_plat_def acts_on_def)
    next
      case VReply
      let ?ds = "map (snd \<circ> snd) (o_inflight ao)" and ?P = "(fst \<circ> snd) ` set (o_inflight ao)"
      let ?t = "st\<lparr>m_objects := (m_objects st)(c_obj_name cf ob \<mapsto> ao\<lparr>o_inflight := [], o_received := o_received ao @ ?ds\<rparr>)\<rparr>"
      have "reply_taints (o_label ao) (o_inflight ao) ?t = ?t"
        by (rule reply_taints_idle) (use wait[OF ao] in \<open>simp add: taint_of_def\<close>)
      then have ex: "exec_raw (SrvReply y) st = Some (RetNat (length (o_inflight ao)), ?t)"
        using ao unfolding 2(2) by (simp add: exec_raw_def Let_def map_text reply_taints_def upd_order)
      let ?r = "Data (g_answer g y (c_resp c y) (c_recv c y @ ?ds))"
      have an: "answered st y a (c_seen c) = log ?P ?r (c_seen c)"
        using ao now unfolding VReply 2(2) by (simp add: answered_def obj_field_def reply_of_def ans)
      have "c_rel g cf m np no ((on_plat (set_inflight ob []) (acts_on (c_obj_name cf ob) ?ds c))\<lparr>c_seen := log ?P ?r (c_seen c)\<rparr>) (rstep prog ?e x)"
        by (rule one_inflight[OF rel e fit st 2(1) ao]) (use did[OF _ ex] an in \<open>simp add: VReply\<close>)
      then show ?thesis unfolding VReply srv_does.simps 2(3) using d by (simp add: 2(2) on_plat_def acts_on_def tells_def Let_def)
    next
      case (VAnswer b)
      show ?thesis
      proof (cases "find (\<lambda>(b', _, _). b' = b) (o_inflight ao)")
        case None
        then have "exec_raw (SrvAnswer y b) st = None" using ao unfolding 2(2) by (simp add: exec_raw_def)
        then have "c_rel g cf m np no c (rstep prog ?e x)" using quiet by (simp add: VAnswer attempt_not)
        then show ?thesis unfolding VAnswer srv_does.simps 2(3) using d None by simp
      next
        case (Some w)
        obtain b1 p t where w: "w = (b1, p, t)" by (cases w)
        have win: "(b1, p, t) \<in> set (o_inflight ao)" using find_in[OF Some] w by simp
        let ?t = "st\<lparr>m_objects := (m_objects st)(c_obj_name cf ob \<mapsto> ao\<lparr>o_inflight := remove1 w (o_inflight ao), o_received := o_received ao @ [t]\<rparr>)\<rparr>"
        have "reply_taints (o_label ao) [w] ?t = ?t"
          by (rule reply_taints_idle) (use wait[OF ao win] in \<open>simp add: w taint_of_def\<close>)
        then have ex: "exec_raw (SrvAnswer y b) st = Some (RetStr (o_answer ao (o_response ao) (o_received ao @ [t])), ?t)"
          using ao Some unfolding 2(2) by (simp add: exec_raw_def Let_def reply_taints_def w upd_order)
        let ?r = "Data (g_answer g y (c_resp c y) (c_recv c y @ [t]))"
        have an: "answered st y a (c_seen c) = log {p} ?r (c_seen c)"
          using ao now Some unfolding VAnswer 2(2) by (simp add: answered_def call_with_def ans w)
        have "c_rel g cf m np no ((on_plat (set_inflight ob (remove1 w (o_inflight ao))) (acts_on (c_obj_name cf ob) [t] c))\<lparr>c_seen := log {p} ?r (c_seen c)\<rparr>) (rstep prog ?e x)"
          by (rule one_inflight[OF rel e fit st 2(1) ao]) (use did[OF _ ex] an in \<open>simp add: VAnswer\<close>)
        then show ?thesis unfolding VAnswer srv_does.simps 2(3) using d Some by (simp add: 2(2) on_plat_def acts_on_def tells_def w)
      qed
    next
      case (VAccept b)
      let ?find = "find (\<lambda>(b', _, _). b' = b)"
      have none_told: "answered st y a (c_seen c) = c_seen c" by (simp add: VAccept answered_def)
      consider (queue) w where "?find (o_queue ao) = Some w"
        | (call) w where "?find (o_queue ao) = None" "?find (o_inflight ao) = Some w"
        | (none) "?find (o_queue ao) = None" "?find (o_inflight ao) = None" by fastforce
      then show ?thesis
      proof cases
        case queue
        have ex: "exec_raw (SrvAccept y b) st = Some (RetUnit, st\<lparr>m_objects := (m_objects st)(c_obj_name cf ob \<mapsto>
            ao\<lparr>o_queue := remove1 w (o_queue ao), o_received := o_received ao @ [snd (snd w)]\<rparr>)\<rparr>)"
          using ao queue unfolding 2(2) by (simp add: exec_raw_def upd_order)
        have "c_rel g cf m np no ((on_plat (set_queue ob (remove1 w (o_queue ao))) (acts_on (c_obj_name cf ob) [snd (snd w)] c))\<lparr>c_seen := c_seen c\<rparr>) (rstep prog ?e x)"
          by (rule one_queue[OF rel e fit st 2(1) ao]) (use did[OF _ ex] none_told in \<open>simp add: VAccept\<close>)
        then show ?thesis unfolding VAccept srv_does.simps 2(3) using d queue by (simp add: 2(2) on_plat_def acts_on_def)
      next
        case call
        have ex: "exec_raw (SrvAccept y b) st = Some (RetUnit, st\<lparr>m_objects := (m_objects st)(c_obj_name cf ob \<mapsto>
            ao\<lparr>o_inflight := remove1 w (o_inflight ao), o_received := o_received ao @ [snd (snd w)]\<rparr>)\<rparr>)"
          using ao call unfolding 2(2) by (simp add: exec_raw_def upd_order)
        have "c_rel g cf m np no ((on_plat (set_inflight ob (remove1 w (o_inflight ao))) (acts_on (c_obj_name cf ob) [snd (snd w)] c))\<lparr>c_seen := c_seen c\<rparr>) (rstep prog ?e x)"
          by (rule one_inflight[OF rel e fit st 2(1) ao]) (use did[OF _ ex] none_told in \<open>simp add: VAccept\<close>)
        then show ?thesis unfolding VAccept srv_does.simps 2(3) using d call by (simp add: 2(2) on_plat_def acts_on_def)
      next
        case none
        then have "exec_raw (SrvAccept y b) st = None" using ao unfolding 2(2) by (simp add: exec_raw_def)
        then have "c_rel g cf m np no c (rstep prog ?e x)" using quiet by (simp add: VAccept attempt_not)
        then show ?thesis unfolding VAccept srv_does.simps 2(3) using d none by simp
      qed
    next
      case (VFill z d')
      let ?go = "g_kind g y = Some Tool \<and> g_kind g z = Some Buffer \<and> g_server g y \<noteq> None \<and> g_server g z = g_server g y"
      show ?thesis
      proof (cases ?go)
        case False
        have "exec_raw (SrvFill y z d') st = None"
          using False ao st(3) unfolding 2(2) by (auto simp: exec_raw_def cfg_some split: option.split)
        then have "c_rel g cf m np no c (rstep prog ?e x)" using quiet by (simp add: VFill attempt_not)
        moreover have "srv_does g cf m y a c = c" unfolding VFill using False by (auto split: option.split)
        ultimately show ?thesis by simp
      next
        case True
        have "m_objects st z \<noteq> None" using True st(3) by (metis cfg_none option.distinct(1))
        then obtain oz where oz: "oz < obj_cnt (c_mem c) m" "z = c_obj_name cf oz" "c_ob cf m c z = Some oz"
          using none[of z] by (cases rule: c_ob_cases[OF op_state_relD(3,8)[OF op], of z]) auto
        obtain bo where bo: "m_objects st (c_obj_name cf oz) = Some bo" by (rule c_obj_at[OF st(1) oz(1)])
        have ex: "exec_raw (SrvFill y z d') st = Some (RetUnit, st\<lparr>m_objects := (m_objects st)(c_obj_name cf oz \<mapsto> bo\<lparr>o_contents := d'\<rparr>)\<rparr>)"
          using True ao bo st(3) unfolding 2(2) oz(2) by (auto simp: exec_raw_def cfg_some)
        have "c_rel g cf m np no ((on_plat (set_contents oz d') c)\<lparr>c_seen := c_seen c\<rparr>) (rstep prog ?e x)"
          by (rule one_contents[OF rel e fit st oz(1) bo]) (use did[OF _ ex] in \<open>simp add: VFill answered_def\<close>)
        then show ?thesis unfolding VFill srv_does.simps oz(3) using True by (simp add: on_plat_def)
      qed
    next
      case VRest
      then show ?thesis using quiet by (simp add: attempt_def)
    qed
  qed
qed

section \<open>Every step from outside\<close>

lemma c_rel_runs:
  assumes rel: "c_rel g cf m np no c x" and p: "c_pd cf m c p \<noteq> None"
  shows "c_runs cf m c p"
proof -
  obtain st where op: "op_state_rel cf m {} {} (c_mem c) st" by (rule c_relD[OF rel])
  obtain pd where pd: "c_pd cf m c p = Some pd" using p by blast
  then have lt: "pd < pd_cnt (c_mem c) m"
    by (cases rule: c_pd_cases[OF op_state_relD(3,7)[OF op], of p]; simp)
  obtain ap where "pd_rel cf (c_plat c) (pd \<in> {}) pd (get_c_pd (c_mem c) m pd) ap"
    using op lt unfolding op_state_rel_def by blast
  then show ?thesis using pd by (simp add: c_runs_def pd_rel_def)
qed

theorem c_outside_step:
  assumes rel: "c_rel g cf m np no c x" and e: "\<not> by_monitor e" and fit: "fits g lim prog e (see_run x)"
    and out: "c_outside g cf m prog e c c'"
  shows "c_rel g cf m np no c' (rstep prog e x)"
proof -
  obtain st where st: "state_rel cf m (c_mem c) st" "linked st (c_seen c)" "cfg st = g" "see st (c_seen c) = see_run x"
    using rel unfolding c_rel_def by blast
  show ?thesis
  proof (cases e)
    case (Go p)
    have "c_taint cf m c p = taint_of st p" using c_rel_taint[OF rel, of p] st(4)[symmetric] by (simp add: see_def)
    moreover have "c_caps cf m c p = see_caps (m_caps st) p" using c_caps_see[OF rel, of p] st(4)[symmetric] by (simp add: see_def)
    moreover have on: "\<not> (c_pd cf m c p \<noteq> None \<and> \<not> c_runs cf m c p)" using c_rel_runs[OF rel, of p] by blast
    ultimately have "c' = dom_does g cf m p (prog p (c_seen c p) (taint_of st p) (see_caps (m_caps st) p)) c"
      using out unfolding Go c_outside_def sys_event.case if_not_P[OF on] by simp
    then show ?thesis unfolding Go using dom_step_matches[OF rel fit[unfolded Go] st refl] by simp
  next
    case (Serve y server)
    have "c' = srv_does g cf m y (server (yobj_view g (g_label g y) (see st (c_seen c)))) c"
      using out unfolding Serve c_outside_def c_view_see[OF rel] st(4) by simp
    then show ?thesis unfolding Serve using srv_step_matches[OF rel fit[unfolded Serve] st refl] by simp
  qed (use e in \<open>simp add: by_monitor_def\<close>)
qed

text \<open>None of these steps touches what \<open>c_safe\<close> is about, even after a failure.\<close>

lemma c_safe_data:
  assumes "c_safe g cf m c" "c_mem c' = put_plat ((c_plat c)\<lparr>plat_contents := a, plat_queue := q, plat_inflight := i\<rparr>) (c_mem c)"
  shows "c_safe g cf m c'"
proof -
  have "view m (c_mem c') = view m (c_mem c)" unfolding assms(2) view_def Let_def put_plat_frames by simp
  then show ?thesis using assms(1) unfolding c_safe_def safe_inv_def by (simp add: assms(2))
qed

definition data_only :: "c_state \<Rightarrow> c_state \<Rightarrow> bool" where
  "data_only c c' \<longleftrightarrow> (\<exists>a q i. c_mem c' = put_plat ((c_plat c)\<lparr>plat_contents := a, plat_queue := q, plat_inflight := i\<rparr>) (c_mem c))"

lemma data_only_steps [simp]:
  "data_only c c"
  "data_only c (tells P t c') = data_only c c'"
  "data_only c (acts_on y ds c') = data_only c c'"
  "data_only c (on_plat (set_contents ob d) c)" "data_only c (on_plat (set_contents ob d) (acts_on y ds c))"
  "data_only c (on_plat (set_queue ob ms) c)" "data_only c (on_plat (set_queue ob ms) (acts_on y ds c))"
  "data_only c (on_plat (set_inflight ob ms) c)" "data_only c (on_plat (set_inflight ob ms) (acts_on y ds c))"
proof -
  show "data_only c c" unfolding data_only_def
    by (rule exI[of _ "plat_contents (c_plat c)"], rule exI[of _ "plat_queue (c_plat c)"], rule exI[of _ "plat_inflight (c_plat c)"])
      (simp add: put_plat_def)
  have c: "data_only c (on_plat (set_contents ob d) c'')" and q: "data_only c (on_plat (set_queue ob ms) c'')"
    and i: "data_only c (on_plat (set_inflight ob ms) c'')" if "c_mem c'' = c_mem c" for c''
    unfolding data_only_def on_plat_def set_contents_def set_queue_def set_inflight_def that
    by (rule exI[of _ "(plat_contents (c_plat c))(ob := d)"], rule exI[of _ "plat_queue (c_plat c)"], rule exI[of _ "plat_inflight (c_plat c)"], simp add: that)
      (rule exI[of _ "plat_contents (c_plat c)"], rule exI[of _ "(plat_queue (c_plat c))(ob := ms)"], rule exI[of _ "plat_inflight (c_plat c)"], simp add: that,
       rule exI[of _ "plat_contents (c_plat c)"], rule exI[of _ "plat_queue (c_plat c)"], rule exI[of _ "(plat_inflight (c_plat c))(ob := ms)"], simp add: that)
  show "data_only c (on_plat (set_contents ob d) c)" "data_only c (on_plat (set_contents ob d) (acts_on y ds c))"
    "data_only c (on_plat (set_queue ob ms) c)" "data_only c (on_plat (set_queue ob ms) (acts_on y ds c))"
    "data_only c (on_plat (set_inflight ob ms) c)" "data_only c (on_plat (set_inflight ob ms) (acts_on y ds c))"
    by (rule c q i, simp add: acts_on_def)+
qed (simp_all add: data_only_def tells_def acts_on_def)

lemma c_outside_data:
  assumes "c_outside g cf m prog e c c'"
  shows "data_only c c'"
proof -
  have "data_only c (dom_does g cf m p a c)" for p a by (cases a) (auto simp: Let_def split: option.split)
  moreover have "data_only c (srv_does g cf m y a c)" for y a by (cases a) (auto simp: Let_def split: option.split)
  ultimately show ?thesis using assms unfolding c_outside_def by (auto split: sys_event.split_asm)
qed

theorem c_outside_safe:
  assumes safe: "c_safe g cf m c" and out: "c_outside g cf m prog e c c'"
  shows "c_safe g cf m c'"
  using c_safe_data[OF safe] c_outside_data[OF out] unfolding data_only_def by blast

section \<open>Steps that the model does not have\<close>

text \<open>
  Changes of thread, and the parts of a system call that come before its effect, change nothing
  that is recorded here. Other memory may change as well, such as a stack or the message registers. The
  monitor's own tables may not, which assumes that seL4 keeps every other domain out of them.
\<close>

definition c_silent :: "agentic_monitor_C ptr \<Rightarrow> c_state \<Rightarrow> c_state \<Rightarrow> bool" where
  "c_silent m c c' \<longleftrightarrow> (\<exists>s. c' = c\<lparr>c_mem := s\<rparr> \<and> mon_valid s m = mon_valid (c_mem c) m \<and>
    phantom_machine_state_'' s = c_plat c \<and> heap_agentic_monitor_C s = heap_agentic_monitor_C (c_mem c) \<and>
    heap_agentic_pd_C s = heap_agentic_pd_C (c_mem c) \<and> heap_agentic_object_C s = heap_agentic_object_C (c_mem c) \<and>
    heap_agentic_cap_C s = heap_agentic_cap_C (c_mem c))"

theorem c_silent_step:
  assumes "c_rel g cf m np no c x" "c_silent m c c'"
  shows "c_rel g cf m np no c' x"
proof -
  obtain s where s: "c' = c\<lparr>c_mem := s\<rparr>" "mon_valid s m = mon_valid (c_mem c) m" "phantom_machine_state_'' s = c_plat c"
    "heap_agentic_monitor_C s = heap_agentic_monitor_C (c_mem c)" "heap_agentic_pd_C s = heap_agentic_pd_C (c_mem c)"
    "heap_agentic_object_C s = heap_agentic_object_C (c_mem c)" "heap_agentic_cap_C s = heap_agentic_cap_C (c_mem c)"
    using assms(2) unfolding c_silent_def by blast
  have "c_memory_rights_upto s m pd ob n = c_memory_rights_upto (c_mem c) m pd ob n" for pd ob n
    by (induction n) (simp_all only: c_memory_rights_upto.simps s(4-7))
  then have "state_rel cf m s st = state_rel cf m (c_mem c) st" for st
    unfolding state_rel_def base_state_rel_def op_state_rel_def kernel_rel_def c_memory_rights_def s(2-7) by simp
  then show ?thesis using assms(1) unfolding c_rel_def s(1) by (simp add: s(3,4))
qed

theorem c_silent_safe:
  assumes "c_safe g cf m c" "c_silent m c c'"
  shows "c_safe g cf m c'"
proof -
  obtain s where s: "c' = c\<lparr>c_mem := s\<rparr>" "mon_valid s m = mon_valid (c_mem c) m" "phantom_machine_state_'' s = c_plat c"
    "heap_agentic_monitor_C s = heap_agentic_monitor_C (c_mem c)" "heap_agentic_pd_C s = heap_agentic_pd_C (c_mem c)"
    "heap_agentic_object_C s = heap_agentic_object_C (c_mem c)" "heap_agentic_cap_C s = heap_agentic_cap_C (c_mem c)"
    using assms(2) unfolding c_silent_def by blast
  have "view m s = view m (c_mem c)" unfolding view_def s(3-7) ..
  then show ?thesis using assms(1) unfolding c_safe_def safe_inv_def by (simp add: s)
qed

end
