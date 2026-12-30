(*
 * The monitor's slots hold what start-up planned, at every call of a run. For issue 90.
 *)

theory Agentic_Monitor_Plan
  imports Agentic_Monitor_Calls
begin

text \<open>
  \<open>listed_run_keeps_rules\<close> assumes that the monitor's slots fit the plan at each of its calls.
  This theory proves that they do, over any run in which untrusted parties and the monitor take
  turns, if they fit it at the start (\<open>planned_run_keeps_plan\<close>). The monitor's calls change its
  spare slots and the slots for grants. They could also delete a slot that the plan needs, if that
  slot were derived from a spare one. So the proof carries along where each such slot came from.
\<close>

section \<open>What a kernel entry can do to the slots\<close>

text \<open>
  \<open>view\<close> is the part of the state that matters here: every capability, which was derived from
  which, and which objects are threads. Most of what the kernel does leaves all of it alone.
  \<open>links s slot\<close> has the slot that this one was derived from, and whether the kernel counts it as
  an original. Only from an original can others be derived.
\<close>

type_synonym links = "cslot_ptr \<Rightarrow> cslot_ptr option \<times> bool"
type_synonym slots_view = "(cslot_ptr \<Rightarrow> cap option) \<times> links \<times> (obj_ref \<Rightarrow> bool)"

definition links :: "det_state \<Rightarrow> links" where
  "links s = (\<lambda>p. (cdt s p, is_original_cap s p))"

definition parents :: "links \<Rightarrow> cdt" where
  "parents m = (\<lambda>p. fst (m p))"

lemma parents_links [simp]: "parents (links s) = cdt s"
  by (simp add: parents_def links_def)

lemma parents_upd [simp]: "parents (m(p := b)) = (parents m)(p := fst b)"
  by (auto simp: parents_def)

definition view :: "det_state \<Rightarrow> slots_view" where
  "view s = (caps_of_state s, links s, \<lambda>p. tcb_at p s)"

lemma view_lift:
  fixes f :: "(det_state, 'r) nondet_monad"
  assumes "\<And>P. f \<lbrace>\<lambda>s. P (caps_of_state s)\<rbrace>" "\<And>P. f \<lbrace>\<lambda>s. P (cdt s)\<rbrace>"
    "\<And>P. f \<lbrace>\<lambda>s. P (is_original_cap s)\<rbrace>" "\<And>P T p. f \<lbrace>\<lambda>s. P (typ_at T p s)\<rbrace>"
  shows "f \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
proof (rule validI)
  fix s r s' assume q: "Q (view s)" and step: "(r, s') \<in> fst (f s)"
  have "caps_of_state s' = caps_of_state s" by (rule use_valid[OF step assms(1) refl])
  moreover have "cdt s' = cdt s" by (rule use_valid[OF step assms(2) refl])
  moreover have "is_original_cap s' = is_original_cap s" by (rule use_valid[OF step assms(3) refl])
  moreover have "typ_at T p s' = typ_at T p s" for T p by (rule use_valid[OF step assms(4) refl])
  ultimately show "Q (view s')" using q by (simp add: view_def links_def tcb_at_typ)
qed

lemma view_same:
  "kheap s' = kheap s \<Longrightarrow> cdt s' = cdt s \<Longrightarrow> is_original_cap s' = is_original_cap s \<Longrightarrow> view s' = view s" for s :: det_state
  by (simp add: view_def links_def caps_of_state_cte_wp_at cte_wp_at_cases tcb_at_def get_tcb_def cong: if_cong)

lemma view_simps [simp]:
  "view (exst_update f s) = view s" "view (work_units_completed_update w s) = view s" "view (machine_state_update h s) = view s"
    "view (cdt_list_update g' s) = view s" "view (domain_time_update d s) = view s"
    "view (scheduler_action_update a s) = view s" "view (ready_queues_update q s) = view s"
    "view (cur_thread_update t s) = view s" "view (arch_state_update r s) = view s"
  by (rule view_same; simp)+

lemma set_cap_view:
  "\<lbrace>\<lambda>s. Q ((caps_of_state s)(p \<mapsto> c), links s, \<lambda>p. tcb_at p s)\<rbrace> set_cap c p \<lbrace>\<lambda>_ s. Q (view s)\<rbrace>"
proof (rule validI)
  fix s s' :: det_state and r assume q: "Q ((caps_of_state s)(p \<mapsto> c), links s, \<lambda>p. tcb_at p s)"
    and step: "(r, s') \<in> fst (set_cap c p s)"
  have "caps_of_state s' = (caps_of_state s)(p \<mapsto> c)" by (rule use_valid[OF step set_cap_caps_of_state]) simp
  moreover have "cdt s' = cdt s" by (rule use_valid[OF step set_cap_rvk_cdt_ct_ms(4) refl])
  moreover have "is_original_cap s' = is_original_cap s" by (rule use_valid[OF step set_cap_rvk_cdt_ct_ms(1) refl])
  moreover have "typ_at T p s' = typ_at T p s" for T p by (rule use_valid[OF step set_cap_typ_at refl])
  ultimately show "Q (view s')" using q by (simp add: view_def links_def tcb_at_typ)
qed

lemma extended_view [wp]: "do_extended_op x \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
  unfolding do_extended_op_def by wpsimp

lemma insert_ext_view [wp]: "cap_insert_ext a b c d e \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
  unfolding cap_insert_ext_def update_cdt_list_def set_cdt_list_def by wpsimp

lemma set_original_view:
  "\<lbrace>\<lambda>s. Q (caps_of_state s, (links s)(p := (cdt s p, b)), \<lambda>p. tcb_at p s)\<rbrace> set_original p b \<lbrace>\<lambda>_ s. Q (view s)\<rbrace>"
  apply (wp set_original_wp)
  apply (erule rsubst[where P=Q])
  apply (auto simp: view_def links_def)
  done

lemma machine_view [wp]: "do_machine_op f \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
  unfolding do_machine_op_def by wpsimp

definition emptied :: "cslot_ptr \<Rightarrow> links \<Rightarrow> links" where
  "emptied slot m = (\<lambda>p. (if fst (m p) = Some slot then fst (m slot) else fst (m p), snd (m p)))(slot := (None, False))"

lemma set_cdt_view:
  "\<lbrace>\<lambda>s. Q (caps_of_state s, \<lambda>p. (m p, is_original_cap s p), \<lambda>p. tcb_at p s)\<rbrace> set_cdt m \<lbrace>\<lambda>_ s. Q (view s)\<rbrace>"
  unfolding set_cdt_def by (wpsimp simp: view_def links_def)

lemma empty_slot_view:
  "\<lbrace>\<lambda>s. Q (view s) \<and> Q ((caps_of_state s)(slot \<mapsto> NullCap), emptied slot (links s), \<lambda>p. tcb_at p s)\<rbrace>
   empty_slot slot NullCap \<lbrace>\<lambda>_ s. Q (view s)\<rbrace>"
proof -
  let ?R = "\<lambda>(c, m, t). Q (c(slot \<mapsto> NullCap), m, t)"
  let ?R' = "\<lambda>(c, m, t). ?R (c, m(slot := (fst (m slot), False)), t)"
  have set: "\<lbrace>\<lambda>s. ?R (view s)\<rbrace> set_cap NullCap slot \<lbrace>\<lambda>_ s. Q (view s)\<rbrace>"
    by (rule hoare_weaken_pre[OF set_cap_view]) (simp add: view_def)
  have original: "\<lbrace>\<lambda>s. ?R' (view s)\<rbrace> set_original slot False \<lbrace>\<lambda>_ s. ?R (view s)\<rbrace>"
    by (rule hoare_weaken_pre[OF set_original_view]) (simp add: view_def links_def del: fun_upd_apply)
  have cdt: "\<lbrace>\<lambda>s. ?R' (caps_of_state s, \<lambda>p. (m p, is_original_cap s p), \<lambda>p. tcb_at p s)\<rbrace> set_cdt m \<lbrace>\<lambda>_ s. ?R' (view s)\<rbrace>" for m
    by (rule set_cdt_view)
  have same: "(\<lambda>p. ((if cdt s p = Some slot then cdt s slot else cdt s p), is_original_cap s p))(slot := (None, False))
      = emptied slot (links s)" for s
    by (auto simp: emptied_def links_def)
  have joined: "(\<lambda>p. (((\<lambda>p. if cdt s p = Some slot then cdt s slot else cdt s p)(slot := None)) p, is_original_cap s p))(slot := (None, False))
      = emptied slot (links s)" for s
    by (auto simp: emptied_def links_def)
  show ?thesis
    unfolding empty_slot_def post_cap_deletion_def
    apply (wpsimp wp: set original cdt extended_view[where Q="?R'"] get_cap_wp simp_del: fun_upd_apply)
    apply (simp only: fun_upd_same joined)
    done
qed

crunch set_thread_state, as_user, set_simple_ko, possible_switch_to, tcb_sched_action, reschedule_required,
    set_bound_notification
  for its_cdt[wp]: "\<lambda>s :: det_state. P (cdt s)"
  and its_original[wp]: "\<lambda>s :: det_state. P (is_original_cap s)"
  (wp: crunch_wps simp: crunch_simps)

lemma steady [wp]:
  "set_thread_state t x \<lbrace>\<lambda>s. Q (view s)\<rbrace>" "as_user t g \<lbrace>\<lambda>s. Q (view s)\<rbrace>" "set_simple_ko C p v \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
  "possible_switch_to t \<lbrace>\<lambda>s. Q (view s)\<rbrace>" "tcb_sched_action a t \<lbrace>\<lambda>s. Q (view s)\<rbrace>" "reschedule_required \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
  by (rule view_lift; wp)+

lemma view_threads: "(\<And>Q. f \<lbrace>\<lambda>s. Q (view s)\<rbrace>) \<Longrightarrow> f \<lbrace>\<lambda>s. tcb_at t s\<rbrace>"
  by (drule meta_spec[where x="\<lambda>(_, _, T). T t"]) (simp add: view_def)

lemmas steady_threads [wp] = steady[THEN view_threads]

lemma thread_set_view:
  assumes "\<And>tcb. \<forall>(getF, v) \<in> ran tcb_cap_cases. getF (f tcb) = getF tcb"
  shows "thread_set f t \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
proof (rule view_lift)
  show "thread_set f t \<lbrace>\<lambda>s. P (cdt s)\<rbrace>" for P unfolding thread_set_def by (wpsimp wp: set_object_wp)
  show "thread_set f t \<lbrace>\<lambda>s. P (is_original_cap s)\<rbrace>" for P unfolding thread_set_def by (wpsimp wp: set_object_wp)
  show "thread_set f t \<lbrace>\<lambda>s. P (typ_at T p s)\<rbrace>" for P T p by wp
qed (rule thread_set_caps_of_state_trivial[OF assms])

lemma fault_view [wp]: "thread_set (tcb_fault_update g) t \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
  by (rule thread_set_view) (simp add: ran_tcb_cap_cases)

lemma bound_view [wp]: "set_bound_notification t n \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
  by (rule view_lift; wp)

lemma store_view [wp]: "store_word_offs p i v \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
  unfolding store_word_offs_def by wpsimp

crunch cancel_all_ipc, cancel_all_signals, unbind_maybe_notification, blocked_cancel_ipc, cancel_signal,
    set_message_info, update_waiting_ntfn, do_nbrecv_failed_transfer
  for view[wp]: "\<lambda>s. Q (view s)"
  (wp: crunch_wps mapM_x_wp' simp: crunch_simps)

lemma mrs_view [wp]:
  "set_mrs t buf m \<lbrace>\<lambda>s. Q (view s)\<rbrace>" "copy_mrs q sbuf r buf n \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
proof -
  show "set_mrs t buf m \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
    by (rule view_lift; wp)
  show "copy_mrs q sbuf r buf n \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
    unfolding copy_mrs_def by (wp mapM_wp' | wpc | simp del: upt.simps)+
qed

lemma transfer_view:
  "do_ipc_transfer q ep b False r \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
  unfolding do_ipc_transfer_def do_normal_transfer_def do_fault_transfer_def transfer_caps_def
    if_False return_bind transfer_caps_loop.simps
  by (wp thread_get_wp' | wpc | simp)+

lemma fault_reply_view [wp]: "handle_fault_reply f t l m \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
  by (cases f; wpsimp simp: AARCH64_A.handle_arch_fault_reply_def)+

section \<open>The slots that the plan needs\<close>

text \<open>
  \<open>apart N S m\<close> says that no slot in \<open>N\<close> is in \<open>S\<close> or was derived from one in \<open>S\<close>. Here \<open>N\<close> are
  the monitor's slots with an endpoint or a notification that it needs, and \<open>S\<close> are its spare
  slots and all slots of threads and untrusted parties. So a revocation of what a spare slot holds
  never deletes something that the monitor needs.
\<close>

definition apart :: "cslot_ptr set \<Rightarrow> cslot_ptr set \<Rightarrow> cdt \<Rightarrow> bool" where
  "apart N S m \<longleftrightarrow> (\<forall>y \<in> N. \<forall>x \<in> S. (x, y) \<notin> (cdt_parent_rel m)\<^sup>*)"

lemma parent_step: "(p, c) \<in> cdt_parent_rel m \<longleftrightarrow> m c = Some p"
  by (simp add: cdt_parent_rel_def is_cdt_parent_def)

lemma apart_changed:
  assumes "apart N S m" and "\<And>z. m' z \<noteq> m z \<Longrightarrow> \<exists>x \<in> S. (x, z) \<in> (cdt_parent_rel m)\<^sup>*"
  shows "apart N S m'"
  unfolding apart_def
proof (intro ballI notI)
  fix y x assume y: "y \<in> N" and x: "x \<in> S" and path: "(x, y) \<in> (cdt_parent_rel m')\<^sup>*"
  from path have "(x, y) \<in> (cdt_parent_rel m)\<^sup>*"
  proof (induct rule: converse_rtrancl_induct)
    case (step p c)
    have "m' c = m c"
    proof (rule ccontr)
      assume "m' c \<noteq> m c"
      from assms(2)[OF this] obtain x' where "x' \<in> S" "(x', c) \<in> (cdt_parent_rel m)\<^sup>*" by blast
      then show False using step(3) assms(1) y unfolding apart_def by (meson rtrancl_trans)
    qed
    then have "(p, c) \<in> cdt_parent_rel m" using step(1) by (simp add: parent_step)
    then show ?case using step(3) by (rule converse_rtrancl_into_rtrancl)
  qed simp
  then show False using assms(1) x y unfolding apart_def by blast
qed

lemma apart_insert: "apart N S m \<Longrightarrow> dest \<in> S \<Longrightarrow> apart N S (m(dest := v))"
  by (erule apart_changed) (auto split: if_splits)

text \<open>
  Deleting a slot in \<open>S\<close>, or one that was derived from there, does not change what \<open>N\<close> was derived
  from.
\<close>

definition below :: "cslot_ptr set \<Rightarrow> cslot_ptr \<Rightarrow> cdt \<Rightarrow> bool" where
  "below S slot m \<longleftrightarrow> (\<exists>x \<in> S. (x, slot) \<in> (cdt_parent_rel m)\<^sup>*)"

lemma below_self: "slot \<in> S \<Longrightarrow> below S slot m"
  unfolding below_def by blast

lemma apart_empty:
  assumes "apart N S (parents m)" shows "apart N S (parents (emptied slot m))"
proof -
  have p: "parents (emptied slot m) c = (if c = slot then None else if parents m c = Some slot then parents m slot else parents m c)" for c
    by (simp add: emptied_def parents_def)
  have one: "(p, c) \<in> (cdt_parent_rel (parents m))\<^sup>*" if "(p, c) \<in> cdt_parent_rel (parents (emptied slot m))" for p c
  proof (cases "parents m c = Some slot")
    case True
    then have "parents m slot = Some p" "(slot, c) \<in> cdt_parent_rel (parents m)"
      using that by (auto simp: parent_step p split: if_splits)
    then show ?thesis by (meson parent_step r_into_rtrancl rtrancl.rtrancl_into_rtrancl)
  next
    case False
    then show ?thesis using that by (auto simp: parent_step p split: if_splits)
  qed
  have "(cdt_parent_rel (parents (emptied slot m)))\<^sup>* \<subseteq> (cdt_parent_rel (parents m))\<^sup>*"
    by (rule rtrancl_subset_rtrancl, rule subrelI, rule one)
  then show ?thesis using assms unfolding apart_def by blast
qed

lemma links_empty:
  assumes "apart N S (parents m)" "below S slot (parents m)" "y \<in> N"
  shows "emptied slot m y = m y"
proof -
  obtain x where x: "x \<in> S" "(x, slot) \<in> (cdt_parent_rel (parents m))\<^sup>*" using assms(2) unfolding below_def by blast
  have "y \<noteq> slot" using x assms(1,3) unfolding apart_def by blast
  moreover have "parents m y \<noteq> Some slot"
  proof
    assume "parents m y = Some slot"
    then have "(x, y) \<in> (cdt_parent_rel (parents m))\<^sup>*" using x(2) by (meson parent_step rtrancl.rtrancl_into_rtrancl)
    then show False using x(1) assms(1,3) unfolding apart_def by blast
  qed
  ultimately show ?thesis by (simp add: emptied_def parents_def)
qed

text \<open>What a kernel entry may do to a slot: nothing, or one of three changes.\<close>

fun plain_cap :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> cap \<Rightarrow> bool" where
  "plain_cap aag chans NullCap = True"
| "plain_cap aag chans (EndpointCap ep _ R) = (AllowGrant \<notin> R \<and> pasObjectAbs aag ep \<in> chans)"
| "plain_cap aag chans (NotificationCap _ _ _) = True"
| "plain_cap aag chans _ = False"

definition reply_cap :: "cap \<Rightarrow> bool" where "reply_cap c \<longleftrightarrow> (\<exists>t R. c = ReplyCap t False R)"

definition frame_cap :: "cap \<Rightarrow> bool" where
  "frame_cap c \<longleftrightarrow> (\<exists>p R sz dev m. c = ArchObjectCap (AARCH64_A.FrameCap p R sz dev m))"

definition same_frame :: "cap \<Rightarrow> cap \<Rightarrow> bool" where
  "same_frame c c' \<longleftrightarrow> (\<exists>p R sz dev m m'. c = ArchObjectCap (AARCH64_A.FrameCap p R sz dev m)
     \<and> c' = ArchObjectCap (AARCH64_A.FrameCap p R sz dev m'))"

context Arch begin

lemma frame_trans: "same_frame a b \<Longrightarrow> same_frame b c \<Longrightarrow> same_frame a c"
  by (auto simp: same_frame_def)

lemma frame_kinds: "same_frame a b \<Longrightarrow> frame_cap a \<and> frame_cap b"
  by (auto simp: same_frame_def frame_cap_def)

end

lemmas frame_trans = Arch.frame_trans and frame_kinds = Arch.frame_kinds

definition may_become :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> cslot_ptr set \<Rightarrow> cslot_ptr set \<Rightarrow> cslot_ptr
    \<Rightarrow> cap option \<Rightarrow> cap option \<Rightarrow> bool" where
  "may_become aag C M N slot old new \<longleftrightarrow> new = old
     \<or> (\<exists>c c'. old = Some c \<and> new = Some c' \<and>
          (c' = NullCap \<and> (reply_cap c \<or> channel_cap c \<and> slot \<notin> N)
         \<or> slot \<in> M \<and> given_cap aag C c'
         \<or> same_frame c c'))"

text \<open>The slots of a thread are not watched, except for the one with its CSpace.\<close>

definition watched :: "(obj_ref \<Rightarrow> bool) \<Rightarrow> cslot_ptr \<Rightarrow> bool" where
  "watched T slot \<longleftrightarrow> \<not> T (fst slot) \<or> snd slot = tcb_cnode_index 0"

definition kept_view :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> cslot_ptr set \<Rightarrow> cslot_ptr set \<Rightarrow> cslot_ptr set
    \<Rightarrow> slots_view \<Rightarrow> slots_view \<Rightarrow> bool" where
  "kept_view aag C M N S = (\<lambda>(caps, m, T) (caps', m', T'). T' = T
     \<and> (\<forall>slot. watched T slot \<longrightarrow> may_become aag C M N slot (caps slot) (caps' slot))
     \<and> (\<forall>slot \<in> N. m' slot = m slot) \<and> apart N S (parents m') \<and> M \<subseteq> S \<and> (\<forall>t i. T t \<longrightarrow> (t, i) \<in> S))"

abbreviation kept :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> cslot_ptr set \<Rightarrow> cslot_ptr set \<Rightarrow> cslot_ptr set
    \<Rightarrow> det_state \<Rightarrow> det_state \<Rightarrow> bool" where
  "kept aag C M N S st s \<equiv> kept_view aag C M N S (view st) (view s)"

definition may_clear :: "cslot_ptr set \<Rightarrow> cslot_ptr set \<Rightarrow> cslot_ptr \<Rightarrow> slots_view \<Rightarrow> bool" where
  "may_clear N S slot = (\<lambda>(caps, m, T). \<exists>c. caps slot = Some c \<and> below S slot (parents m)
     \<and> (watched T slot \<longrightarrow> c = NullCap \<or> reply_cap c \<or> channel_cap c \<and> slot \<notin> N))"

lemma below_descendant: "p \<in> descendants_of slot m \<Longrightarrow> below S slot m \<Longrightarrow> below S p m"
  unfolding below_def descendants_of_def by (blast intro: rtrancl_trans trancl_into_rtrancl)

lemma become_empty:
  assumes "may_become aag C M N slot old (Some c)"
    and "c = NullCap \<or> reply_cap c \<or> channel_cap c \<and> slot \<notin> N"
  shows "may_become aag C M N slot old (Some NullCap)"
  using assms unfolding may_become_def by (auto simp: reply_cap_def same_frame_def)

lemma kept_cleared:
  assumes "kept_view aag C M N S v (caps, m, T)" "may_clear N S slot (caps, m, T)"
  shows "kept_view aag C M N S v (caps(slot \<mapsto> NullCap), emptied slot m, T)"
proof -
  obtain caps0 m0 T0 where v: "v = (caps0, m0, T0)" by (cases v)
  note k = assms(1)[unfolded kept_view_def v prod.case]
  obtain c where c: "caps slot = Some c" "below S slot (parents m)"
      "watched T slot \<Longrightarrow> c = NullCap \<or> reply_cap c \<or> channel_cap c \<and> slot \<notin> N"
    using assms(2) unfolding may_clear_def by auto
  have "may_become aag C M N slot (caps0 slot) (Some NullCap)" if "watched T0 slot"
  proof (rule become_empty[where c=c])
    show "may_become aag C M N slot (caps0 slot) (Some c)" using k that c(1) by metis
    show "c = NullCap \<or> reply_cap c \<or> channel_cap c \<and> slot \<notin> N" using c(3) k that by blast
  qed
  moreover have "\<forall>y \<in> N. emptied slot m y = m0 y" using links_empty[OF _ c(2)] k by metis
  moreover have "apart N S (parents (emptied slot m))" using apart_empty k by blast
  ultimately show ?thesis using k unfolding kept_view_def v prod.case by simp
qed

lemma kept_filled:
  assumes "kept_view aag C M N S v (caps, m, T)" "caps dest = Some NullCap"
    and "\<not> watched T dest \<and> T (fst dest) \<or> dest \<in> M \<and> given_cap aag C c"
  shows "kept_view aag C M N S v (caps(dest \<mapsto> c), m(dest := b), T)"
proof -
  obtain caps0 m0 T0 where v: "v = (caps0, m0, T0)" by (cases v)
  note k = assms(1)[unfolded kept_view_def v prod.case]
  have "dest \<in> S" using assms(3) k by (cases dest) auto
  moreover have a: "apart N S (parents m)" using k by blast
  ultimately have "apart N S (parents (m(dest := b)))" "dest \<notin> N"
    using apart_insert[OF a] by simp (use a \<open>dest \<in> S\<close> in \<open>unfold apart_def, blast\<close>)
  moreover have "may_become aag C M N dest (caps0 dest) (Some c)" if "watched T dest"
  proof -
    have "dest \<in> M \<and> given_cap aag C c" using assms(3) that by blast
    moreover have "may_become aag C M N dest (caps0 dest) (Some NullCap)" using k that assms(2) by metis
    ultimately show ?thesis unfolding may_become_def by auto
  qed
  ultimately show ?thesis unfolding kept_view_def v prod.case using k by auto
qed

section \<open>What single operations do to the slots\<close>

context
  fixes aag :: "'a PAS" and C :: "'a set" and M N S :: "cslot_ptr set" and st :: det_state
begin

private abbreviation (input) "good \<equiv> kept aag C M N S st"

lemma good_parts:
  assumes "good s"
  shows "tcb_at t s = tcb_at t st" "apart N S (cdt s)" "tcb_at t s \<Longrightarrow> (t, i) \<in> S"
proof -
  note k = assms[unfolded kept_view_def view_def prod.case]
  show t: "tcb_at t s = tcb_at t st" by (rule fun_cong[OF conjunct1[OF k]])
  show "apart N S (cdt s)" using k by simp
  show "(t, i) \<in> S" if "tcb_at t s" using k that[unfolded t] by blast
qed

lemma thread_slots: "good s \<Longrightarrow> tcb_at t s \<Longrightarrow> below S (t, i) (cdt s)"
  by (rule below_self[OF good_parts(3)])

lemma set_original_kept: "\<lbrace>\<lambda>s. good s \<and> tcb_at t s\<rbrace> set_original (t, i) b \<lbrace>\<lambda>_. good\<rbrace>"
proof (rule hoare_weaken_pre[OF set_original_view], elim conjE)
  fix s assume s: "good s" "tcb_at t s"
  have "(t, i) \<notin> N" using good_parts(2)[OF s(1)] good_parts(3)[OF s] unfolding apart_def by blast
  then have same: "((links s)((t, i) := v)) slot = links s slot" if "slot \<in> N" for v slot using that by auto
  have p: "parents ((links s)((t, i) := (cdt s (t, i), b))) = cdt s" by simp
  note k = s(1)[unfolded kept_view_def view_def prod.case]
  note k2 = conjunct2[OF k] and k3 = conjunct2[OF conjunct2[OF k]] and k4 = conjunct2[OF conjunct2[OF conjunct2[OF k]]]
  show "kept_view aag C M N S (view st) (caps_of_state s, (links s)((t, i) := (cdt s (t, i), b)), \<lambda>p. tcb_at p s)"
    unfolding kept_view_def view_def prod.case p
  proof (intro conjI)
    show "\<forall>slot \<in> N. ((links s)((t, i) := (cdt s (t, i), b))) slot = links st slot" using conjunct1[OF k3] same by simp
    show "apart N S (cdt s)" by (rule good_parts(2)[OF s(1)])
  qed (fact conjunct1[OF k] conjunct1[OF k2] conjunct1[OF conjunct2[OF k4]] conjunct2[OF conjunct2[OF k4]])+
qed

lemma steady_kept: "(\<And>Q. f \<lbrace>\<lambda>s. Q (view s)\<rbrace>) \<Longrightarrow> f \<lbrace>good\<rbrace>"
  .

lemma empty_kept:
  "\<lbrace>\<lambda>s. good s \<and> may_clear N S slot (view s)\<rbrace> empty_slot slot NullCap \<lbrace>\<lambda>_. good\<rbrace>"
  by (rule hoare_weaken_pre[OF empty_slot_view]) (simp add: view_def kept_cleared)

lemma delete_one_kept:
  "\<lbrace>\<lambda>s. good s \<and> (\<forall>c. caps_of_state s slot = Some c \<longrightarrow> may_clear N S slot (view s))\<rbrace>
   cap_delete_one slot \<lbrace>\<lambda>_. good\<rbrace>"
proof -
  have fast: "fast_finalise cap final \<lbrace>\<lambda>s. Q (view s)\<rbrace>" for cap final Q
    by (cases cap; wpsimp)
  have clear: "\<lbrace>\<lambda>s. good s \<and> may_clear N S slot (view s)\<rbrace> fast_finalise cap final \<lbrace>\<lambda>_ s. good s \<and> may_clear N S slot (view s)\<rbrace>"
    for cap final by (rule fast)
  show ?thesis unfolding cap_delete_one_def
    apply (wp empty_kept clear get_cap_wp | simp add: is_final_cap_def)+
    apply (clarsimp simp: cte_wp_at_caps_of_state)
    done
qed

lemma unwatched: "tcb_at t s \<Longrightarrow> i \<in> {2, 3} \<Longrightarrow> \<not> watched (\<lambda>p. tcb_at p s) (t, tcb_cnode_index i)"
  by (auto simp: watched_def tcb_cnode_index_def)

lemma delete_thread_slot_kept:
  "i \<in> {2, 3} \<Longrightarrow> \<lbrace>\<lambda>s. good s \<and> tcb_at t s\<rbrace> cap_delete_one (t, tcb_cnode_index i) \<lbrace>\<lambda>_. good\<rbrace>"
proof (rule hoare_weaken_pre[OF delete_one_kept])
  fix s assume i: "i \<in> {2, 3}" and s: "good s \<and> tcb_at t s"
  then have "below S (t, tcb_cnode_index i) (cdt s)" "\<not> watched (\<lambda>p. tcb_at p s) (t, tcb_cnode_index i)"
    using thread_slots unwatched by blast+
  then show "good s \<and> (\<forall>c. caps_of_state s (t, tcb_cnode_index i) = Some c \<longrightarrow> may_clear N S (t, tcb_cnode_index i) (view s))"
    using s by (simp add: may_clear_def view_def[of s])
qed

lemma insert_kept:
  "\<lbrace>\<lambda>s. good s \<and> \<not> is_untyped_cap c
      \<and> (\<not> watched (\<lambda>p. tcb_at p s) dest \<and> tcb_at (fst dest) s \<or> dest \<in> M \<and> given_cap aag C c)\<rbrace>
   cap_insert c src dest \<lbrace>\<lambda>_. good\<rbrace>"
proof (rule hoare_gen_asm_spec)
  show "\<And>s. good s \<and> \<not> is_untyped_cap c
      \<and> (\<not> watched (\<lambda>p. tcb_at p s) dest \<and> tcb_at (fst dest) s \<or> dest \<in> M \<and> given_cap aag C c) \<Longrightarrow> \<not> is_untyped_cap c" by simp
  assume c: "\<not> is_untyped_cap c"
  let ?R = "\<lambda>(caps, m, T). \<forall>b. kept_view aag C M N S (view st) (caps, m(dest := b), T)"
  have original: "\<lbrace>\<lambda>s. ?R (view s)\<rbrace> set_original dest b \<lbrace>\<lambda>_ s. kept_view aag C M N S (view st) (view s)\<rbrace>" for b
    by (rule hoare_weaken_pre[OF set_original_view]) (auto simp: view_def)
  have cdt: "\<lbrace>\<lambda>s. ?R (view s)\<rbrace> update_cdt (\<lambda>m. m(dest := f m)) \<lbrace>\<lambda>_ s. ?R (view s)\<rbrace>" for f
  proof -
    have "(\<lambda>p. ((m(dest := v)) p, g p))(dest := b) = (\<lambda>p. (m p, g p))(dest := b)" for m :: cdt and g :: "cslot_ptr \<Rightarrow> bool" and v b
      by auto
    note same = this
    show ?thesis unfolding update_cdt_def
      by (wpsimp wp: set_cdt_view[where Q="?R"] simp_del: fun_upd_apply) (simp add: view_def links_def same del: fun_upd_apply)
  qed
  have set: "\<lbrace>\<lambda>s. ?R ((caps_of_state s)(dest \<mapsto> c), links s, \<lambda>p. tcb_at p s)\<rbrace> set_cap c dest \<lbrace>\<lambda>_ s. ?R (view s)\<rbrace>"
    by (rule set_cap_view)
  show "\<lbrace>\<lambda>s. good s \<and> \<not> is_untyped_cap c
      \<and> (\<not> watched (\<lambda>p. tcb_at p s) dest \<and> tcb_at (fst dest) s \<or> dest \<in> M \<and> given_cap aag C c)\<rbrace>
   cap_insert c src dest \<lbrace>\<lambda>_. good\<rbrace>"
    unfolding cap_insert_def set_untyped_cap_as_full_def
    using c apply simp
    apply (wpsimp wp: original cdt extended_view[where Q="?R"] set get_cap_wp)
    apply (simp add: view_def cte_wp_at_caps_of_state)
    apply (intro allI kept_filled; simp)
    done
qed

lemma caller_kept:
  "\<lbrace>\<lambda>s. good s \<and> tcb_at r s\<rbrace> setup_caller_cap q r g \<lbrace>\<lambda>_. good\<rbrace>"
  unfolding setup_caller_cap_def
  apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. good s \<and> tcb_at r s"], wp)
  apply (simp only: K_bind_def)
  apply (rule hoare_weaken_pre, rule insert_kept)
  apply (simp add: unwatched)
  done

lemma cancel_kept: "\<lbrace>good and invs and tcb_at t\<rbrace> cancel_ipc t \<lbrace>\<lambda>_. good\<rbrace>"
proof -
  have reply: "\<lbrace>good and invs and tcb_at t\<rbrace> reply_cancel_ipc t \<lbrace>\<lambda>_. good\<rbrace>"
    unfolding reply_cancel_ipc_def
    apply (wp delete_one_kept)
     apply (rule hoare_strengthen_post[where Q'="\<lambda>_. good and invs and tcb_at t"])
      apply (wp thread_set_tcb_fault_reset_invs)
     apply clarsimp
     apply (frule (1) reply_cap_descends_from_master0)
     apply (frule (1) thread_slots[where i="tcb_cnode_index 2"])
     apply (clarsimp simp: may_clear_def view_def[of s for s])
     apply (rule conjI)
      apply (rule below_descendant[rotated], assumption, simp)
     apply (fastforce simp: reply_cap_def)
    apply simp
    done
  show ?thesis unfolding cancel_ipc_def
    by (wpsimp wp: reply gts_wp)
qed

lemma signal_kept: "\<lbrace>good and invs\<rbrace> send_signal n b \<lbrace>\<lambda>_. good\<rbrace>"
  unfolding send_signal_def
  apply (wpsimp wp: cancel_kept gts_wp get_simple_ko_wp)
  apply (auto simp: pred_tcb_at_def obj_at_def is_tcb)
  done

lemma receive_signal_kept: "receive_signal t cap b \<lbrace>good\<rbrace>"
  unfolding receive_signal_def by (wpsimp wp: get_simple_ko_wp)

lemma complete_signal_kept: "complete_signal n t \<lbrace>good\<rbrace>"
  unfolding complete_signal_def by (wpsimp wp: get_simple_ko_wp)

lemma state_known: "\<lbrace>good\<rbrace> get_thread_state t \<lbrace>\<lambda>_ s. good s \<and> tcb_at t s\<rbrace>"
  by (wpsimp wp: gts_wp) (auto simp: pred_tcb_at_def obj_at_def is_tcb)

lemma send_kept: "\<lbrace>good\<rbrace> send_ipc block call b False gr t ep \<lbrace>\<lambda>_. good\<rbrace>"
  unfolding send_ipc_def
  by ((cases call; cases gr); wpsimp wp: caller_kept transfer_view hoare_strengthen_post[OF state_known] get_simple_ko_wp)

lemma receive_kept:
  "\<lbrace>good and invs and pas_refined (limits aag U C V u) and tcb_at t and K (pasObjectAbs aag ep \<in> C)\<rbrace>
   receive_ipc t (EndpointCap ep b R) blocking \<lbrace>\<lambda>_. good\<rbrace>"
proof (rule hoare_gen_asm)
  assume ep: "pasObjectAbs aag ep \<in> C"
  let ?P = "good and invs and pas_refined (limits aag U C V u) and tcb_at t"
  have sender: "\<lbrace>?P and ko_at (kernel_object.Endpoint (SendEP q)) ep and K (q \<noteq> [])\<rbrace>
      set_endpoint ep v \<lbrace>\<lambda>_ s. good s \<and> tcb_at t s
        \<and> (\<forall>r data. st_tcb_at ((=) (BlockedOnSend r data)) (hd q) s \<longrightarrow> \<not> sender_can_grant data)\<rbrace>" for q v
    apply (wpsimp wp: hoare_vcg_all_lift hoare_vcg_imp_lift)
    apply (blast dest: channel_no_grant[OF _ _ _ hd_in_set _ ep])
    done
  show "\<lbrace>?P\<rbrace> receive_ipc t (EndpointCap ep b R) blocking \<lbrace>\<lambda>_. good\<rbrace>"
    unfolding receive_ipc_def
    apply simp
    apply (rule bind_wp[OF _ get_simple_ko_sp])
    apply (rule bind_wp[OF _ gbn_sp])
    apply (rename_tac e ntfnptr)
    apply (rule_tac Q'="\<lambda>_. good and invs and pas_refined (limits aag U C V u) and tcb_at t
        and ko_at (kernel_object.Endpoint e) ep" in bind_wp_fwd)
     apply (wpsimp wp: get_simple_ko_wp)
    apply (rename_tac ntfn)
    apply (rule hoare_if)
     apply (wpsimp wp: complete_signal_kept)
    apply (case_tac e; simp)
      apply (wpsimp wp:)
     apply (rule bind_wp[OF _ assert_sp])
     apply (rule bind_wp_fwd, rule hoare_weaken_pre, rule sender, simp, elim conjE, rule conjI, assumption, assumption)
     apply (rule bind_wp[OF _ gts_sp])
     apply (rename_tac x, case_tac x; simp split del: if_split)
     apply (rename_tac r data)
     apply (rule_tac S="\<not> sender_can_grant data" in hoare_gen_asm_spec)
      apply (auto simp: pred_tcb_at_def obj_at_def)[1]
     apply (case_tac "sender_is_call data"; case_tac "sender_can_grant_reply data"; simp;
        wpsimp wp: caller_kept transfer_view)
    apply wpsimp
    done
qed

lemma reply_kept:
  "\<lbrace>\<lambda>s. good s \<and> tcb_at t s\<rbrace> do_reply_transfer t r (t, tcb_cnode_index 3) False \<lbrace>\<lambda>_. good\<rbrace>"
  unfolding do_reply_transfer_def
  by (wpsimp wp: delete_thread_slot_kept transfer_view thread_get_wp' gts_wp split_del: if_split)

lemma answer_kept: "\<lbrace>\<lambda>s. good s \<and> tcb_at (cur_thread s) s \<and> may_answer s\<rbrace> handle_reply \<lbrace>\<lambda>_. good\<rbrace>"
  unfolding handle_reply_def
  apply (rule bind_wp[OF _ gets_sp])
  apply (rule bind_wp[OF _ get_cap_sp])
  apply (case_tac caller_cap; simp; (solves wpsimp)?)
  apply (rename_tac caller master R)
  apply (case_tac master; simp)
  apply (rule_tac S="AllowGrant \<notin> R" in hoare_gen_asm_spec)
   apply (auto simp: may_answer_def cte_wp_at_caps_of_state)[1]
  apply (simp, rule hoare_weaken_pre, rule reply_kept, simp)
  done

lemma forget_kept: "\<lbrace>\<lambda>s. good s \<and> tcb_at t s\<rbrace> delete_caller_cap t \<lbrace>\<lambda>_. good\<rbrace>"
  unfolding delete_caller_cap_def by (rule delete_thread_slot_kept) simp

end

section \<open>A thread that holds only channels\<close>

text \<open>
  A domain that gets grants has nothing in its CNode but capabilities to channels. So whatever its
  thread asks of the kernel is a message, a signal or a wait, and none of those changes a CNode.
\<close>

definition plain_thread :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> obj_ref \<Rightarrow> slots_view \<Rightarrow> bool" where
  "plain_thread aag C t = (\<lambda>(caps, m, T). \<forall>q b g i c. caps (t, tcb_cnode_index 0) = Some (CNodeCap q b g)
     \<and> caps (q, i) = Some c \<longrightarrow> plain_cap aag C c)"

lemma pointwise: "(\<And>s0. P s0 \<Longrightarrow> \<lbrace>\<lambda>s. s = s0\<rbrace> f \<lbrace>Q\<rbrace>) \<Longrightarrow> \<lbrace>P\<rbrace> f \<lbrace>Q\<rbrace>"
  unfolding valid_def by blast

lemma plain_not_cnode: "plain_cap aag C c \<Longrightarrow> \<not> is_cnode_cap c"
  by (cases c) auto

lemma plain_resolve:
  assumes "\<And>q b g i c. root = CNodeCap q b g \<Longrightarrow> caps_of_state st (q, i) = Some c \<Longrightarrow> plain_cap aag C c"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> resolve_address_bits (root, cref)
    \<lbrace>\<lambda>r s. s = st \<and> (\<forall>c. caps_of_state st (fst r) = Some c \<longrightarrow> plain_cap aag C c)\<rbrace>, \<lbrace>\<lambda>_ s. s = st\<rbrace>"
proof (cases "is_cnode_cap root")
  case False
  then show ?thesis
    unfolding resolve_address_bits_def by (subst resolve_address_bits'.simps) (cases root; wpsimp)
next
  case True
  then obtain q b g where root: "root = CNodeCap q b g" by (auto simp: is_cap_simps)
  note plain = assms[OF root]
  show ?thesis
    unfolding resolve_address_bits_def root
    apply (subst resolve_address_bits'.simps)
    apply (simp only: cap.case)
    apply (rule hoare_pre)
     apply (wp get_cap_wp | simp add: Let_def split del: if_split)+
        apply (rule hoare_FalseE)
       apply wpsimp
      apply (wpsimp wp: get_cap_wp)+
    apply (fastforce simp: cte_wp_at_caps_of_state dest: plain plain_not_cnode)
    done
qed

lemma plain_slot_lookup:
  assumes "plain_thread aag C t (view st)"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> lookup_slot_for_thread t ref
    \<lbrace>\<lambda>r s. s = st \<and> (\<forall>c. caps_of_state st (fst r) = Some c \<longrightarrow> plain_cap aag C c)\<rbrace>, \<lbrace>\<lambda>_ s. s = st\<rbrace>"
  unfolding lookup_slot_for_thread_def
  apply (rule bindE_wp_fwd[where Q'="\<lambda>tcb s. s = st \<and> get_tcb t st = Some tcb"])
   apply wpsimp
  apply (rule known(2))
  apply (rule plain_resolve)
  using assms
  apply (fastforce simp: plain_thread_def view_def caps_of_state_tcb_index_trans tcb_cnode_map_def)
  done

lemma plain_lookup:
  assumes "plain_thread aag C t (view st)"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> lookup_cap t ref \<lbrace>\<lambda>c s. s = st \<and> plain_cap aag C c\<rbrace>, \<lbrace>\<lambda>_ s. s = st\<rbrace>"
    and "\<lbrace>\<lambda>s. s = st\<rbrace> lookup_cap_and_slot t ref \<lbrace>\<lambda>c s. s = st \<and> plain_cap aag C (fst c)\<rbrace>, \<lbrace>\<lambda>_ s. s = st\<rbrace>"
  unfolding lookup_cap_def lookup_cap_and_slot_def
  by (rule bindE_wp_fwd[OF plain_slot_lookup[OF assms]];
      wpsimp wp: get_cap_wp simp: cte_wp_at_caps_of_state)+

context Arch begin

crunch vgic_update_lr, vcpu_update, arch_prepare_next_domain, arch_switch_to_thread, arch_switch_to_idle_thread,
    arch_activate_idle_thread
  for its_cdt[wp]: "\<lambda>s :: det_state. P (cdt s)"
  and its_original[wp]: "\<lambda>s :: det_state. P (is_original_cap s)"
  (wp: crunch_wps set_object_wp simp: crunch_simps)

crunch arch_prepare_next_domain, arch_switch_to_thread, arch_switch_to_idle_thread, arch_activate_idle_thread
  for its_caps[wp]: "\<lambda>s :: det_state. P (caps_of_state s)"
  and its_types[wp]: "\<lambda>s :: det_state. P (typ_at T p s)"
  (wp: crunch_wps simp: crunch_simps)

lemma processor_view:
  "vgic_update_lr v i x \<lbrace>\<lambda>s. Q (view s)\<rbrace>" "vcpu_update v y \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
  by (rule view_lift; wp)+

end

lemmas [wp] = Arch.arch_prepare_next_domain_its_cdt Arch.arch_switch_to_thread_its_cdt
  Arch.arch_switch_to_idle_thread_its_cdt Arch.arch_activate_idle_thread_its_cdt
  Arch.arch_prepare_next_domain_its_original Arch.arch_switch_to_thread_its_original
  Arch.arch_switch_to_idle_thread_its_original Arch.arch_activate_idle_thread_its_original
  Arch.arch_prepare_next_domain_its_caps Arch.arch_switch_to_thread_its_caps
  Arch.arch_switch_to_idle_thread_its_caps Arch.arch_activate_idle_thread_its_caps
  Arch.arch_prepare_next_domain_its_types Arch.arch_switch_to_thread_its_types
  Arch.arch_switch_to_idle_thread_its_types Arch.arch_activate_idle_thread_its_types

crunch Schedule_A.schedule, activate_thread
  for its_cdt[wp]: "\<lambda>s :: det_state. P (cdt s)"
  and its_original[wp]: "\<lambda>s :: det_state. P (is_original_cap s)"
  and its_caps[wp]: "\<lambda>s :: det_state. P (caps_of_state s)"
  and its_types[wp]: "\<lambda>s :: det_state. P (typ_at T p s)"
  (wp: crunch_wps dxo_wp_weak simp: crunch_simps)

lemma schedule_view [wp]: "Schedule_A.schedule \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
  by (rule view_lift; wp)

lemma activate_view [wp]: "activate_thread \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
  by (rule view_lift; wp)

lemma time_slice_view [wp]: "thread_set_time_slice t n \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
  unfolding thread_set_time_slice_def by (rule thread_set_view) (simp add: ran_tcb_cap_cases)

crunch timer_tick, reply_from_kernel, handle_yield
  for view[wp]: "\<lambda>s. Q (view s)"
  (wp: crunch_wps dxo_wp_weak simp: crunch_simps)

context
  fixes aag :: "'a PAS" and C :: "'a set" and M N S :: "cslot_ptr set" and st0 :: det_state
begin

private abbreviation (input) "good_plain \<equiv> kept aag C M N S st0"

lemma fault_kept: "\<lbrace>\<lambda>s. good_plain s \<and> plain_thread aag C t (view s)\<rbrace> handle_fault t f \<lbrace>\<lambda>_. good_plain\<rbrace>"
proof (rule pointwise, elim conjE)
  fix st assume st: "good_plain st" and plain: "plain_thread aag C t (view st)"
  have double: "\<lbrace>good_plain\<rbrace> handle_double_fault t f g \<lbrace>\<lambda>_. good_plain\<rbrace>" for g
    unfolding handle_double_fault_def by (wpsimp wp:)
  have "\<lbrace>\<lambda>s. s = st\<rbrace> send_fault_ipc t f \<lbrace>\<lambda>_. good_plain\<rbrace>, \<lbrace>\<lambda>_. good_plain\<rbrace>"
    unfolding send_fault_ipc_def Let_def cap_fault_on_failure_def fun_app_def
    apply (rule bindE_wp_fwd[where Q'="\<lambda>_ s. s = st"], wpsimp wp: thread_get_wp')
    apply (rule bindE_wp_fwd[where Q'="\<lambda>c s. s = st \<and> plain_cap aag C c"])
     apply (rule handleE'_wp[where F="\<lambda>_ s. s = st"])
      apply (wpsimp simp: st)
     apply (rule plain_lookup(1)[OF plain])
    apply (rule known(2))
    apply (rename_tac cap, case_tac cap; simp; (solves \<open>wpsimp simp: st\<close>)?)
    apply (intro conjI impI)
     apply (wpsimp wp: send_kept simp: st)
    apply (wpsimp simp: st)
    done
  then show "\<lbrace>\<lambda>s. s = st\<rbrace> handle_fault t f \<lbrace>\<lambda>_. good_plain\<rbrace>"
    unfolding handle_fault_def
    apply -
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. s = st"], wpsimp)
    apply (rule bind_wp_fwd, rule catch_wp[OF double], assumption)
    apply wpsimp
    done
qed

lemma now_active:
  "\<lbrace>\<lambda>s :: det_state. s = st\<rbrace> set_thread_state (cur_thread st) Restart \<lbrace>\<lambda>_. ct_active\<rbrace>"
proof -
  have "\<lbrace>\<lambda>s :: det_state. s = st\<rbrace> set_thread_state (cur_thread st) Restart \<lbrace>\<lambda>_ s. cur_thread s = cur_thread st\<rbrace>"
    by (rule hoare_weaken_pre[OF set_thread_state_ct]) simp
  moreover have "\<lbrace>\<top>\<rbrace> set_thread_state (cur_thread st) Restart \<lbrace>\<lambda>_. st_tcb_at active (cur_thread st)\<rbrace>"
    by (wpsimp wp: sts_st_tcb_at_cases)
  ultimately show ?thesis
    unfolding ct_in_state_def valid_def by fastforce
qed

lemma with_invariants:
  fixes P :: "det_state \<Rightarrow> bool"
  assumes "\<lbrace>P\<rbrace> perform_invocation blocking calling i \<lbrace>\<lambda>_. Q\<rbrace>, \<lbrace>E\<rbrace>"
    and "\<And>s. P s \<Longrightarrow> invs s \<and> ct_active s \<and> valid_invocation i s \<and> simple_sched_action s \<and> valid_list s"
  shows "\<lbrace>P\<rbrace> perform_invocation blocking calling i \<lbrace>\<lambda>_ s. Q s \<and> invs s\<rbrace>, \<lbrace>E\<rbrace>"
  using assms pinv_invs[of i blocking calling] unfolding validE_def valid_def
  by (fastforce split: sum.split sum.split_asm)

lemma invocation_lift_current:
  fixes P :: "det_state \<Rightarrow> bool"
  assumes st: "P st" "einvs st" "ct_active st" "schact_is_rct st"
    and fault: "finds_capabilities st \<or> (\<forall>f. \<lbrace>\<lambda>s. s = st\<rbrace> handle_fault (cur_thread st) f \<lbrace>\<lambda>_. P\<rbrace>)"
    and state: "\<lbrace>\<lambda>s. P s \<and> st_tcb_at ((=) Restart) (cur_thread st) s\<rbrace> set_thread_state (cur_thread st) Running \<lbrace>\<lambda>_. P\<rbrace>"
    and reply: "\<And>x. \<lbrace>\<lambda>s. P s \<and> invs s\<rbrace> reply_from_kernel (cur_thread st) x \<lbrace>\<lambda>_. P\<rbrace>"
    and restart: "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state (cur_thread st) Restart \<lbrace>\<lambda>_. R\<rbrace>"
    and perform: "\<And>i. asks st i \<Longrightarrow> \<lbrace>\<lambda>s. einvs s \<and> simple_sched_action s \<and> valid_invocation i s \<and> R s\<rbrace>
        perform_invocation blocking calling i \<lbrace>\<lambda>_ s. P s \<and> invs s\<rbrace>, \<lbrace>E\<rbrace>"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking \<lbrace>\<lambda>_. P\<rbrace>, \<lbrace>E\<rbrace>"
proof -
  let ?t = "cur_thread st"
  have answer: "\<lbrace>\<lambda>s. (P s \<and> invs s) \<and> st_tcb_at ((=) Restart) ?t s\<rbrace> reply_from_kernel ?t x
      \<lbrace>\<lambda>_ s. P s \<and> st_tcb_at ((=) Restart) ?t s\<rbrace>" for x
    by (rule hoare_vcg_conj_lift[OF reply]) (wpsimp simp: reply_from_kernel_def)
  have carry_out: "\<lbrace>\<lambda>s. s = st \<and> valid_invocation i st \<and> asks st i\<rbrace>
      doE without_preemption $ set_thread_state ?t Restart;
            reply \<leftarrow> perform_invocation blocking calling i;
            without_preemption $ do
                state \<leftarrow> get_thread_state ?t;
                case state of
                      Restart \<Rightarrow> do
                          when calling $ reply_from_kernel ?t (0, reply);
                          set_thread_state ?t Running
                      od
                    | _ \<Rightarrow> return ()
            od
       odE \<lbrace>\<lambda>_. P\<rbrace>, \<lbrace>E\<rbrace>" for i
  proof (rule assume_first[where P="asks st i" and R="\<lambda>s. s = st \<and> valid_invocation i st"])
    assume "asks st i"
    note p = perform[OF this]
    have "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state ?t Restart \<lbrace>\<lambda>_. R\<rbrace>" by (rule restart)
    moreover have "\<lbrace>\<lambda>s. s = st \<and> valid_invocation i st\<rbrace> set_thread_state ?t Restart
        \<lbrace>\<lambda>_ s. einvs s \<and> simple_sched_action s \<and> valid_invocation i s\<rbrace>"
      apply (wpsimp wp: sts_invs_minor2 set_thread_state_runnable_valid_sched)
      using st
      apply (auto simp: ct_in_state_def schact_is_rct_def simple_sched_action_def elim!: pred_tcb_weakenE st_tcb_ex_cap
              dest: st_tcb_at_idle_thread simp: st_tcb_at_tcb_at runnable_eq_active)
      done
    ultimately have v: "\<lbrace>\<lambda>s. s = st \<and> valid_invocation i st\<rbrace> set_thread_state ?t Restart
        \<lbrace>\<lambda>_ s. einvs s \<and> simple_sched_action s \<and> valid_invocation i s \<and> R s\<rbrace>"
      unfolding valid_def by fastforce
    show "\<lbrace>\<lambda>s. s = st \<and> valid_invocation i st\<rbrace>
      doE without_preemption $ set_thread_state ?t Restart;
            reply \<leftarrow> perform_invocation blocking calling i;
            without_preemption $ do
                state \<leftarrow> get_thread_state ?t;
                case state of
                      Restart \<Rightarrow> do
                          when calling $ reply_from_kernel ?t (0, reply);
                          set_thread_state ?t Running
                      od
                    | _ \<Rightarrow> return ()
            od
       odE \<lbrace>\<lambda>_. P\<rbrace>, \<lbrace>E\<rbrace>"
      apply (rule bindE_wp_fwd, subst fun_app_def, rule without_preemption_wp, rule v)
      apply (simp only: K_bind_def)
      apply (rule bindE_wp_fwd, rule p)
      apply (wpsimp wp: state answer gts_wp)
      done
  qed simp
  have faulty: "\<lbrace>\<lambda>s. s = st \<and> \<not> finds_capabilities st\<rbrace> when blocking $ handle_fault ?t f \<lbrace>\<lambda>_. P\<rbrace>" for f
    using fault st(1) by (cases blocking) (auto simp: when_def valid_def return_def)
  have body: "\<lbrace>\<lambda>s. s = st\<rbrace> syscall (look_up ?t info ptr)
      (\<lambda>fault. when blocking $ handle_fault ?t fault)
      (decode ?t info ptr)
      (\<lambda>err. when calling $ reply_from_kernel ?t $ msg_from_syscall_error err)
      (\<lambda>i. doE without_preemption $ set_thread_state ?t Restart;
            reply \<leftarrow> perform_invocation blocking calling i;
            without_preemption $ do
                state \<leftarrow> get_thread_state ?t;
                case state of
                      Restart \<Rightarrow> do
                          when calling $ reply_from_kernel ?t (0, reply);
                          set_thread_state ?t Running
                      od
                    | _ \<Rightarrow> return ()
            od
       odE) \<lbrace>\<lambda>_. P\<rbrace>, \<lbrace>E\<rbrace>"
    if m: "message info ptr st" for info ptr
  proof (rule syscall_valid[where P_flt="\<lambda>_ s. s = st \<and> \<not> finds_capabilities st" and P_err="\<lambda>_ s. s = st"
          and P_no_err="\<lambda>i s. s = st \<and> valid_invocation i st \<and> asks st i"
          and P_no_flt="\<lambda>found s. s = st \<and> (Inr found, st) \<in> fst (look_up ?t info ptr st) \<and> decodable found st"])
    show "\<lbrace>\<lambda>s. s = st\<rbrace> when calling $ reply_from_kernel ?t $ msg_from_syscall_error err \<lbrace>\<lambda>_. P\<rbrace>" for err
      using st(1,2) by (cases calling; wpsimp wp: reply)
    show "\<lbrace>\<lambda>s. s = st \<and> (Inr found, st) \<in> fst (look_up ?t info ptr st) \<and> decodable found st\<rbrace>
        decode ?t info ptr found \<lbrace>\<lambda>i s. s = st \<and> valid_invocation i st \<and> asks st i\<rbrace>, \<lbrace>\<lambda>_ s. s = st\<rbrace>" for found
    proof (rule assume_first[OF hoare_strengthen_postE[OF remember_both[OF decode_inv decode_valid]]])
      show "s = st \<and> (Inr found, st) \<in> fst (look_up ?t info ptr st) \<and> decodable found st
        \<Longrightarrow> (Inr found, st) \<in> fst (look_up ?t info ptr st) \<and> s = st \<and> decodable found st" for s by simp
    qed (use m in \<open>unfold asks_def, blast+\<close>)
    show "\<lbrace>\<lambda>s. s = st\<rbrace> look_up ?t info ptr
        \<lbrace>\<lambda>found s. s = st \<and> (Inr found, st) \<in> fst (look_up ?t info ptr st) \<and> decodable found st\<rbrace>,
        \<lbrace>\<lambda>_ s. s = st \<and> \<not> finds_capabilities st\<rbrace>"
      by (rule hoare_weaken_preE[OF hoare_strengthen_postE[OF remember_both[OF look_up_inv look_up_decodable]]])
         (use m st(2) in \<open>auto simp: finds_capabilities_def\<close>)
  qed (rule faulty, rule carry_out)
  show ?thesis
    unfolding handle_invocation_alt
    apply (rule bindE_wp_fwd[where Q'="\<lambda>t s. s = st \<and> t = ?t"], wpsimp)
    apply (rename_tac t, case_tac "t \<noteq> ?t", simp, simp only: not_not simp_thms)
    apply (rule bindE_wp_fwd[where Q'="\<lambda>info s. s = st \<and> (info, st) \<in> fst (get_message_info ?t st)"])
     apply (subst fun_app_def, rule without_preemption_wp, rule hoare_weaken_pre, rule remember, rule get_mi_inv, simp)
    apply (rename_tac info)
    apply (rule_tac Q'="\<lambda>ptr s. s = st \<and> message info ptr st" in bindE_wp_fwd)
     apply (subst fun_app_def, rule without_preemption_wp)
     apply (rule hoare_strengthen_post, rule hoare_vcg_conj_lift[OF remember hoare_vcg_prop], wpsimp)
     apply (simp add: message_def)
    apply (rename_tac ptr, case_tac "\<not> message info ptr st", simp)
    apply (simp only: not_not simp_thms, rule body, assumption)
    done
qed

text \<open>Often the property does not depend on the state of any thread.\<close>

lemma invocation_lift:
  fixes P :: "det_state \<Rightarrow> bool"
  assumes st: "P st" "einvs st" "ct_active st" "schact_is_rct st"
    and fault: "finds_capabilities st \<or> (\<forall>f. \<lbrace>\<lambda>s. s = st\<rbrace> handle_fault (cur_thread st) f \<lbrace>\<lambda>_. P\<rbrace>)"
    and state: "\<And>t x. set_thread_state t x \<lbrace>P\<rbrace>"
    and reply: "\<And>t x. \<lbrace>\<lambda>s. P s \<and> invs s\<rbrace> reply_from_kernel t x \<lbrace>\<lambda>_. P\<rbrace>"
    and restart: "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state (cur_thread st) Restart \<lbrace>\<lambda>_. R\<rbrace>"
    and perform: "\<And>i. asks st i \<Longrightarrow> \<lbrace>\<lambda>s. einvs s \<and> simple_sched_action s \<and> valid_invocation i s \<and> R s\<rbrace>
        perform_invocation blocking calling i \<lbrace>\<lambda>_ s. P s \<and> invs s\<rbrace>, \<lbrace>E\<rbrace>"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking \<lbrace>\<lambda>_. P\<rbrace>, \<lbrace>E\<rbrace>"
  by (rule invocation_lift_current[OF st fault _ reply restart perform]) (rule hoare_weaken_pre, rule state, simp)

lemma invocation_kept:
  assumes st: "good_plain st" "einvs st" "ct_active st" "schact_is_rct st"
    and fault: "finds_capabilities st \<or> plain_thread aag C (cur_thread st) (view st)"
    and restart: "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state (cur_thread st) Restart \<lbrace>\<lambda>_. R\<rbrace>"
    and perform: "\<And>i. asks st i \<Longrightarrow> \<lbrace>\<lambda>s. einvs s \<and> simple_sched_action s \<and> valid_invocation i s \<and> view s = view st \<and> R s\<rbrace>
        perform_invocation blocking calling i \<lbrace>\<lambda>_. good_plain\<rbrace>, \<lbrace>E\<rbrace>"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking \<lbrace>\<lambda>_. good_plain\<rbrace>, \<lbrace>E\<rbrace>"
proof (rule invocation_lift[where P=good_plain, OF st, where R="\<lambda>s. view s = view st \<and> ct_active s \<and> R s"])
  show "finds_capabilities st \<or> (\<forall>f. \<lbrace>\<lambda>s. s = st\<rbrace> handle_fault (cur_thread st) f \<lbrace>\<lambda>_. good_plain\<rbrace>)"
    using fault st(1) by (auto intro: hoare_weaken_pre[OF fault_kept])
  show "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state (cur_thread st) Restart \<lbrace>\<lambda>_ s. view s = view st \<and> ct_active s \<and> R s\<rbrace>"
    by (rule hoare_weaken_pre, rule hoare_vcg_conj_lift[OF steady(1)[where Q="\<lambda>v. v = view st"]
          hoare_vcg_conj_lift[OF now_active restart]]) simp
  show "\<lbrace>\<lambda>s. einvs s \<and> simple_sched_action s \<and> valid_invocation i s \<and> view s = view st \<and> ct_active s \<and> R s\<rbrace>
      perform_invocation blocking calling i \<lbrace>\<lambda>_ s. good_plain s \<and> invs s\<rbrace>, \<lbrace>E\<rbrace>" if "asks st i" for i
    by (rule with_invariants[OF hoare_weaken_preE[OF perform[OF that]]]) auto
qed (wpsimp+)

lemma yields: "\<lbrakk> \<lbrace>P\<rbrace> f \<lbrace>Q\<rbrace>, \<lbrace>E\<rbrace>; (Inr r, s') \<in> fst (f s); P s \<rbrakk> \<Longrightarrow> Q r s'"
  unfolding validE_def by (drule use_valid, assumption, assumption) simp

lemma plain_asks:
  assumes "plain_thread aag C (cur_thread st) (view st)" "asks st i"
  shows "(\<exists>ep b gr. i = InvokeEndpoint ep b False gr) \<or> (\<exists>n b. i = InvokeNotification n b)"
proof -
  let ?t = "cur_thread st"
  obtain info ptr found where f: "(Inr found, st) \<in> fst (look_up ?t info ptr st)"
      "(Inr i, st) \<in> fst (decode ?t info ptr found st)"
    using assms(2) unfolding asks_def by blast
  have "\<lbrace>\<lambda>s. s = st\<rbrace> look_up ?t info ptr \<lbrace>\<lambda>r _. plain_cap aag C (fst (snd r))\<rbrace>, \<lbrace>\<lambda>_ _. True\<rbrace>"
    unfolding look_up_def fun_app_def cap_fault_on_failure_def
    apply (rule bindE_wp_fwd[where Q'="\<lambda>r _. plain_cap aag C (fst r)"])
     apply (rule handleE'_wp[where F="\<top>\<top>"], wpsimp)
     apply (rule hoare_strengthen_postE[OF plain_lookup(2)[OF assms(1)]]; simp)
    apply (wpsimp wp: hoare_vcg_prop)
    done
  from yields[OF this f(1)] have plain: "plain_cap aag C (fst (snd found))" by simp
  obtain slot cap extra buf where found: "found = (slot, cap, extra, buf)" by (cases found)
  let ?Q = "\<lambda>i. (\<exists>ep b gr. i = InvokeEndpoint ep b False gr) \<or> (\<exists>n b. i = InvokeNotification n b)"
  have "\<lbrace>\<top>\<rbrace> decode_invocation l args p sl cap ex \<lbrace>\<lambda>i _. ?Q i\<rbrace>, \<lbrace>\<lambda>_ _. True\<rbrace>" for l args p sl ex
  proof (cases cap)
    case (EndpointCap ep b R)
    then show ?thesis using plain found
      by (cases "AllowSend \<in> R"; simp add: decode_invocation_def; wp; simp)
  next
    case (NotificationCap n b R)
    then show ?thesis by (cases "AllowSend \<in> R"; simp add: decode_invocation_def; wp; simp)
  next
    case NullCap
    then show ?thesis by (simp add: decode_invocation_def; wp)
  qed (use plain found in simp_all)
  then have "\<lbrace>\<top>\<rbrace> decode ?t info ptr found \<lbrace>\<lambda>i _. ?Q i\<rbrace>, \<lbrace>\<lambda>_ _. True\<rbrace>"
    unfolding decode_def found prod.case fun_app_def by (rule bindE_wp_fwd[rotated]) wpsimp
  from yields[OF this f(2)] show ?thesis by simp
qed

lemma plain_receives:
  assumes st: "good_plain st" "invs st" "pas_refined (limits aag U C V u) st"
    and plain: "plain_thread aag C (cur_thread st) (view st)"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_recv blocking \<lbrace>\<lambda>_. good_plain\<rbrace>"
proof -
  let ?t = "cur_thread st"
  have t: "tcb_at ?t st" using st(2) by (simp add: tcb_at_invs)
  have forget: "\<lbrace>\<lambda>s. s = st\<rbrace> delete_caller_cap ?t
      \<lbrace>\<lambda>_ s. (pas_refined (limits aag U C V u) s \<and> invs s) \<and> good_plain s \<and> tcb_at ?t s\<rbrace>"
    by (rule hoare_weaken_pre, rule hoare_vcg_conj_lift[OF forget_caller_keeps_limits
          hoare_vcg_conj_lift[OF forget_kept]], wpsimp) (use st t in auto)
  have wait: "\<lbrace>\<lambda>s. s = st\<rbrace> delete_caller_cap ?t >>= (\<lambda>_. receive_ipc ?t (EndpointCap ep b R) blocking) \<lbrace>\<lambda>_. good_plain\<rbrace>"
    if "pasObjectAbs aag ep \<in> C" for ep b R
    by (rule bind_wp_fwd, rule forget, rule hoare_weaken_pre, rule receive_kept[where U=U and V=V and u=u])
       (simp add: that)
  have fault: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_fault ?t f \<lbrace>\<lambda>_. good_plain\<rbrace>" for f
    by (rule hoare_weaken_pre, rule fault_kept) (simp add: st plain)
  show ?thesis
    unfolding handle_recv_def Let_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>t s. s = st \<and> t = ?t"], wpsimp)
    apply (rename_tac t, case_tac "t \<noteq> ?t", simp, simp only: not_not simp_thms)
    apply (rule bind_wp_fwd[where Q'="\<lambda>ptr s. s = st"], wpsimp wp: user_getreg_inv)
    apply (rule catch_wp[where E="\<lambda>_ s. s = st"], rule fault)
    apply (subst fun_app_def, unfold cap_fault_on_failure_def)
    apply (rule handleE'_wp[where F="\<lambda>_ s. s = st"], wpsimp)
    apply (rule bindE_wp_fwd, rule plain_lookup(1)[OF plain])
    apply (rule known(2))
    apply (rename_tac cap, case_tac cap; simp split del: if_split; (solves wpsimp)?)
     apply (rename_tac R, case_tac "AllowRead \<in> R"; simp)
      apply (rule wait, simp)
     apply wpsimp
    apply (wpsimp wp: receive_signal_kept get_simple_ko_wp simp: st)
    done
qed

context
  fixes st and calling blocking :: bool
  assumes st: "good_plain st" "einvs st" "ct_active st" "schact_is_rct st"
    and plain: "plain_thread aag C (cur_thread st) (view st)"
begin

lemma plain_invokes: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking \<lbrace>\<lambda>_. good_plain\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof (rule invocation_kept[OF st disjI2[OF plain], where R=\<top>], wpsimp)
  fix i assume "asks st i"
  have good_plain: "good_plain s" if "view s = view st" for s using st(1) that by simp
  show "\<lbrace>\<lambda>s. einvs s \<and> simple_sched_action s \<and> valid_invocation i s \<and> view s = view st \<and> \<top> s\<rbrace>
      perform_invocation blocking calling i \<lbrace>\<lambda>_. good_plain\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
  proof (rule hoare_weaken_preE[rotated])
    show "good_plain s \<and> invs s" if "einvs s \<and> simple_sched_action s \<and> valid_invocation i s \<and> view s = view st \<and> \<top> s" for s
      using that good_plain[of s] by blast
    show "\<lbrace>\<lambda>s. good_plain s \<and> invs s\<rbrace> perform_invocation blocking calling i \<lbrace>\<lambda>_. good_plain\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
      using plain_asks[OF plain \<open>asks st i\<close>] by (elim disjE exE; simp; wpsimp wp: send_kept signal_kept)
  qed
qed

end

end

text \<open>An interrupt sends a signal at most, unless a virtual processor is active. Then it can be a
  fault of the current thread.\<close>

context Arch begin

lemmas [wp] = processor_view

lemma reserved_kept:
  "\<lbrace>\<lambda>s. kept aag C M N S st0 s \<and> (no_vcpu_active (arch_state s) \<or> plain_thread aag C (cur_thread s) (view s))\<rbrace>
   handle_reserved_irq irq \<lbrace>\<lambda>_. kept aag C M N S st0\<rbrace>"
proof -
  let ?P = "\<lambda>s. kept aag C M N S st0 s \<and> plain_thread aag C (cur_thread s) (view s)"
  have steps: "\<And>m. do_machine_op m \<lbrace>?P\<rbrace>" "\<And>v i x. vgic_update_lr v i x \<lbrace>?P\<rbrace>" "\<And>v x. vcpu_update v x \<lbrace>?P\<rbrace>"
    by (rule hoare_lift_Pf[where f=cur_thread]; wpsimp)+
  have tail: "\<lbrace>?P\<rbrace> gets cur_thread >>= (\<lambda>ct. get_thread_state ct >>= (\<lambda>ts. when (runnable ts) (handle_fault ct f)))
      \<lbrace>\<lambda>_. kept aag C M N S st0\<rbrace>" for f
    by (wpsimp wp: fault_kept gts_wp)
  have other: "\<lbrace>?P\<rbrace> return () \<lbrace>\<lambda>_. kept aag C M N S st0\<rbrace>" by wpsimp
  have "\<lbrace>?P\<rbrace> vgic_maintenance \<lbrace>\<lambda>_. kept aag C M N S st0\<rbrace>" "\<lbrace>?P\<rbrace> vppi_event irq \<lbrace>\<lambda>_. kept aag C M N S st0\<rbrace>"
    unfolding vgic_maintenance_def vppi_event_def fun_app_def K_bind_def
     apply (rule bind_wp_fwd[where Q'="\<lambda>_. ?P"], wpsimp)
     apply (rename_tac v, case_tac v, simp only: option.case, rule other)
     apply (rename_tac p, case_tac p, rename_tac a, case_tac a; simp only: option.case prod.case bool.case)
      apply (rule tail | rule bind_wp_fwd[where Q'="\<lambda>_. ?P"], (wpsimp wp: steps; fail))+
     apply (rule other)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. ?P"], wpsimp)
    apply (rename_tac v, case_tac v, simp only: option.case, rule other)
    apply (rename_tac p, case_tac p, rename_tac a, case_tac a; simp only: option.case prod.case bool.case)
     apply (rule tail | rule bind_wp_fwd[where Q'="\<lambda>_. ?P"], (wpsimp wp: steps; fail))+
    apply (rule other)
    done
  note one = this
  have "irq_vppi_event_index irqVGICMaintenance = None"
    by (simp add: irq_vppi_event_index_def irqVGICMaintenance_def irqVTimerEvent_def)
  then have "\<lbrace>?P\<rbrace> handle_reserved_irq irq \<lbrace>\<lambda>_. kept aag C M N S st0\<rbrace>"
    unfolding handle_reserved_irq_def by (cases "irq = irqVGICMaintenance"; simp; wpsimp wp: one)
  with reserved_no_change[where P="kept aag C M N S st0"] show ?thesis unfolding valid_def by blast
qed

end

lemma interrupt_kept:
  "\<lbrace>\<lambda>s. kept aag C M N S st0 s \<and> invs s \<and> (no_vcpu_active (arch_state s) \<or> plain_thread aag C (cur_thread s) (view s))\<rbrace>
   maybe_handle_interrupt \<lbrace>\<lambda>_. kept aag C M N S st0\<rbrace>"
proof -
  let ?P = "\<lambda>s. kept aag C M N S st0 s \<and> invs s \<and> (no_vcpu_active (arch_state s) \<or> plain_thread aag C (cur_thread s) (view s))"
  have "\<lbrace>?P\<rbrace> handle_interrupt irq \<lbrace>\<lambda>_. kept aag C M N S st0\<rbrace>" for irq
    unfolding handle_interrupt_def AARCH64_A.arch_mask_irq_signal_def
    by (wpsimp wp: signal_kept Arch.reserved_kept get_cap_wp simp: get_irq_slot_def get_irq_state_def)
  moreover have "\<lbrace>?P\<rbrace> do_machine_op getActiveIRQ \<lbrace>\<lambda>_. ?P\<rbrace>"
    by (rule hoare_lift_Pf[where f=cur_thread]; wpsimp)
  ultimately show ?thesis
    unfolding maybe_handle_interrupt_def AARCH64_A.handle_spurious_irq_def
    apply -
    apply (rule bind_wp_fwd, assumption)
    apply (rename_tac found, case_tac found; simp)
    apply wpsimp
    done
qed

section \<open>The monitor's own calls\<close>

lemma channel_finalised:
  "channel_cap cap \<Longrightarrow> \<lbrace>\<lambda>s. Q (view s)\<rbrace> finalise_cap cap final \<lbrace>\<lambda>rv s. rv = (NullCap, NullCap) \<and> Q (view s)\<rbrace>"
  by (cases cap; cases final; simp add: liftM_def; wpsimp)

lemma channel_slot_finalised:
  "\<lbrace>\<lambda>s. Q (view s) \<and> cte_wp_at channel_cap slot s\<rbrace> rec_del (FinaliseSlotCall slot exposed)
   \<lbrace>\<lambda>rv s. rv = (True, NullCap) \<and> Q (view s)\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
  apply (subst rec_del.simps[abs_def])
  apply (rule bindE_wp_fwd[where Q'="\<lambda>cap s. channel_cap cap \<and> Q (view s)"])
   apply (wp without_preemption_wp get_cap_wp)
   apply (clarsimp simp: cte_wp_at_caps_of_state)
  apply (rename_tac cap)
  apply (case_tac "\<not> channel_cap cap", simp)
  apply (case_tac "cap = NullCap")
   apply (simp, wp, simp)
  apply (simp split del: if_split)
  apply (rule bindE_wp_fwd[where Q'="\<lambda>_ s. Q (view s)"])
   apply (wp without_preemption_wp)
  apply (rule bindE_wp_fwd[where Q'="\<lambda>rv s. rv = (NullCap, NullCap) \<and> Q (view s)"])
   apply (simp only: liftE_validE)
   apply (rule channel_finalised, assumption)
  apply (case_tac "rv \<noteq> (NullCap, NullCap)", simp)
  apply (simp add: cap_removeable_def)
  apply (wp, simp)
  done

lemma both_outcomes:
  "\<lbrace>P\<rbrace> f \<lbrace>Q\<rbrace>, \<lbrace>E\<rbrace> \<Longrightarrow> \<lbrace>P\<rbrace> f \<lbrace>Q'\<rbrace>, \<lbrace>E'\<rbrace> \<Longrightarrow> \<lbrace>P\<rbrace> f \<lbrace>\<lambda>r s. Q r s \<and> Q' r s\<rbrace>, \<lbrace>\<lambda>e s. E e s \<and> E' e s\<rbrace>"
  unfolding validE_def valid_def by (fastforce split: sum.splits)

context
  fixes aag :: "'a PAS" and C :: "'a set" and M N S :: "cslot_ptr set" and st0 :: det_state
begin

private abbreviation (input) "good_slots \<equiv> kept aag C M N S st0"

lemma delete_kept:
  "\<lbrace>\<lambda>s. good_slots s \<and> cte_wp_at channel_cap slot s \<and> slot \<notin> N \<and> below S slot (cdt s)\<rbrace> cap_delete slot \<lbrace>\<lambda>_. good_slots\<rbrace>"
  unfolding cap_delete_def
  apply (rule validE_valid)
  apply (subst rec_del.simps[abs_def])
  apply (rule bindE_wp[where Q'="\<lambda>_. good_slots"])
   apply wpsimp
  apply (rule bindE_wp_fwd)
   apply (rule hoare_weaken_preE, rule hoare_strengthen_postE)
      apply (rule channel_slot_finalised[where Q="\<lambda>v. kept_view aag C M N S (view st0) v \<and> may_clear N S slot v"])
     apply assumption
    apply simp
   apply (clarsimp simp: cte_wp_at_caps_of_state may_clear_def view_def)
  apply (case_tac "rv \<noteq> (True, NullCap)", simp)
  apply (wpsimp wp: empty_kept)
  done

lemma revoke_kept:
  assumes "slot \<in> S"
  shows "\<lbrace>\<lambda>s. pas_refined (limits aag U C V u) s \<and> einvs s \<and> simple_sched_action s \<and> cte_wp_at channel_cap slot s \<and> good_slots s\<rbrace>
    cap_revoke slot \<lbrace>\<lambda>_. good_slots\<rbrace>, \<lbrace>\<lambda>_. good_slots\<rbrace>"
proof -
  let ?ok = "\<lambda>s. revoking (limits aag U C V u) \<top> slot s \<and> good_slots s"
  have delete: "\<lbrace>\<lambda>s. ?ok s \<and> cte_wp_at channel_cap p s \<and> p \<notin> N \<and> below S p (cdt s)\<rbrace> cap_delete p \<lbrace>\<lambda>_. ?ok\<rbrace>" for p
    by (rule hoare_weaken_pre[OF hoare_vcg_conj_lift[OF delete_goes_on delete_kept]]) auto
  have preempt: "\<lbrace>?ok\<rbrace> preemption_point \<lbrace>\<lambda>_. ?ok\<rbrace>"
    by (rule hoare_vcg_conj_lift[OF preemption_goes_on]) (wp preemption_point_inv' | simp)+
  have child: "cte_wp_at channel_cap p s \<and> p \<notin> N \<and> below S p (cdt s)" if "?ok s" "p \<in> descendants_of slot (cdt s)" for p s
  proof (intro conjI)
    show b: "below S p (cdt s)" using that(2) assms unfolding below_def descendants_of_def by (auto dest: trancl_into_rtrancl)
    show "cte_wp_at channel_cap p s"
      using that descendant_channel[of s slot _ p] by (auto simp: revoking_def cte_wp_at_caps_of_state)
    have "apart N S (cdt s)" using that(1) unfolding kept_view_def view_def by auto
    then show "p \<notin> N" using b unfolding apart_def below_def by blast
  qed
  have "s \<turnstile> \<lbrace>?ok\<rbrace> cap_revoke slot' \<lbrace>\<lambda>_. ?ok\<rbrace>, \<lbrace>\<lambda>_. ?ok\<rbrace>" if "slot' = slot" for s slot'
    using that
  proof (induct rule: cap_revoke.induct[where ?a0.0=slot' and ?a1.0=s])
    case (1 slot'' s)
    show ?case
      apply (subst cap_revoke.simps)
      apply (rule hoare_pre_spec_validE)
       apply (wp "1.hyps"[OF _ _ _ _ _ _ _ _ _ "1.prems"])
              apply (wp preempt)[1]
             apply (wp select_ext_weak_wp delete
                    | simp split del: if_split | wp (once) hoare_vcg_const_imp_lift hoare_drop_imps)+
      apply (clarsimp simp: "1.prems")
      apply (drule child[rotated], simp, simp)
      done
  qed
  from use_spec(2)[OF this[OF refl]] show ?thesis
    by (rule hoare_weaken_preE[OF hoare_strengthen_postE]) (auto simp: revoking_def)
qed

lemma set_frame_kept:
  "\<lbrace>\<lambda>s. good_slots s \<and> (\<exists>c'. caps_of_state s slot = Some c' \<and> same_frame c' c)\<rbrace> set_cap c slot \<lbrace>\<lambda>_. good_slots\<rbrace>"
proof -
  have "kept_view aag C M N S v (caps(slot \<mapsto> c), m, T)"
    if k: "kept_view aag C M N S v (caps, m, T)" and c: "caps slot = Some c'" "same_frame c' c" for v caps m T c'
  proof -
    obtain caps0 m0 T0 where v: "v = (caps0, m0, T0)" by (cases v)
    have "may_become aag C M N slot (caps0 slot) (Some c)" if "watched T0 slot"
    proof -
      have "may_become aag C M N slot (caps0 slot) (Some c')" using k[unfolded kept_view_def v prod.case] that c(1) by metis
      moreover have "c' \<noteq> NullCap" "\<not> given_cap aag C c'" using frame_kinds[OF c(2)] by (auto simp: frame_cap_def)
      ultimately show ?thesis using c(2) unfolding may_become_def by (auto dest: frame_trans)
    qed
    then show ?thesis using k unfolding kept_view_def v by auto
  qed
  note step = this
  show ?thesis by (rule hoare_weaken_pre[OF set_cap_view]) (clarsimp simp: view_def step)
qed

lemma set_unwatched_kept:
  "\<lbrace>\<lambda>s. good_slots s \<and> tcb_at t s\<rbrace> set_cap c (t, tcb_cnode_index 2) \<lbrace>\<lambda>_. good_slots\<rbrace>"
proof -
  have "kept_view aag C M N S v (caps(p \<mapsto> c), m, T)"
    if "kept_view aag C M N S v (caps, m, T)" "\<not> watched T p" for v caps m T p
    using that unfolding kept_view_def by (auto split: prod.splits)
  note step = this
  show ?thesis by (rule hoare_weaken_pre[OF set_cap_view]) (simp add: view_def unwatched step)
qed

end

context Arch begin

crunch unmap_page, store_pte, perform_flush, invalidate_tlb_by_asid_va
  for its_cdt[wp]: "\<lambda>s :: det_state. P (cdt s)"
  and its_original[wp]: "\<lambda>s :: det_state. P (is_original_cap s)"
  and its_caps[wp]: "\<lambda>s :: det_state. P (caps_of_state s)"
  and its_types[wp]: "\<lambda>s :: det_state. P (typ_at T p s)"
  (wp: crunch_wps set_object_wp simp: crunch_simps)

lemma page_views [wp]:
  "unmap_page a b c d \<lbrace>\<lambda>s. Q (view s)\<rbrace>" "store_pte e f g \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
  "invalidate_tlb_by_asid_va h i \<lbrace>\<lambda>s. Q (view s)\<rbrace>" "perform_flush j k l m n u \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
  by (rule view_lift; wp)+

lemma page_kept:
  "\<lbrace>\<lambda>s. kept aag C M N S st0 s \<and> (\<forall>slot. frame_slot i = Some slot
        \<longrightarrow> (\<exists>c. caps_of_state s slot = Some c \<and> page_from c slot i))\<rbrace> perform_page_invocation i \<lbrace>\<lambda>_. kept aag C M N S st0\<rbrace>"
proof (cases i)
  case (PageMap cap slot x)
  obtain pte p level where x: "x = (pte, p, level)" by (cases x)
  have map: "\<lbrace>\<lambda>s. kept aag C M N S st0 s \<and> (\<exists>c'. caps_of_state s slot = Some c' \<and> same_frame c' (ArchObjectCap cap))\<rbrace>
      perform_pg_inv_map cap slot pte p level \<lbrace>\<lambda>_. kept aag C M N S st0\<rbrace>"
    unfolding perform_pg_inv_map_def
    apply (rule bind_wp_fwd, rule get_pte_inv)
    apply (rule bind_wp_fwd, rule set_frame_kept)
    apply (simp add: when_def split del: if_split)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. kept aag C M N S st0"], wp)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. kept aag C M N S st0"], wp)
    apply wpsimp
    done
  show ?thesis
    unfolding perform_page_invocation_def PageMap x
    apply (simp, wp map)
    apply (fastforce simp: same_frame_def)
    done
next
  case (PageUnmap cap slot)
  have same: "\<lbrace>\<lambda>s. kept aag C M N S st0 s \<and> (\<exists>c. caps_of_state s slot = Some c \<and> frame_cap c)\<rbrace> unmap_page a b c d
      \<lbrace>\<lambda>_ s. kept aag C M N S st0 s \<and> (\<exists>c. caps_of_state s slot = Some c \<and> frame_cap c)\<rbrace>" for a b c d
    using page_views(1)[where Q="\<lambda>v. kept_view aag C M N S (view st0) v \<and> (\<exists>c. fst v slot = Some c \<and> frame_cap c)"]
    by (simp add: view_def)
  have unmap: "\<lbrace>\<lambda>s. kept aag C M N S st0 s \<and> (\<exists>c. caps_of_state s slot = Some c \<and> frame_cap c)\<rbrace>
      perform_pg_inv_unmap cap slot \<lbrace>\<lambda>_. kept aag C M N S st0\<rbrace>"
    unfolding perform_pg_inv_unmap_def fun_app_def K_bind_def
    apply (rule bind_wp_fwd[OF assert_inv])
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. kept aag C M N S st0 s \<and> (\<exists>c. caps_of_state s slot = Some c \<and> frame_cap c)"])
     apply (cases "acap_map_data cap"; simp split: prod.split; (intro allI impI)?; (rule same | wp))
    apply (rule bind_wp_fwd[where Q'="\<lambda>c s. kept aag C M N S st0 s \<and> caps_of_state s slot = Some c \<and> frame_cap c"])
     apply (wp get_cap_wp, clarsimp simp: cte_wp_at_caps_of_state)
    apply (rule hoare_weaken_pre, rule set_frame_kept)
    apply (clarsimp simp: frame_cap_def same_frame_def update_map_data_def)
    done
  show ?thesis
    unfolding perform_page_invocation_def PageUnmap
    apply (simp, wp unmap)
    apply (fastforce simp: frame_cap_def)
    done
qed (unfold perform_page_invocation_def perform_pg_inv_get_addr_def, wpsimp+)

lemma only_pages: "planned_request aag U C use cn bits (InvokeArchObject j) s \<Longrightarrow> \<exists>p. j = InvokePage p"
  by (cases j) (simp_all add: planned_request_def may_ask_def)

lemma page_request_kept:
  "\<lbrace>\<lambda>s. kept aag C M N S st0 s \<and> (\<forall>slot. frame_slot i = Some slot
        \<longrightarrow> (\<exists>c. caps_of_state s slot = Some c \<and> page_from c slot i))\<rbrace>
   arch_perform_invocation (InvokePage i) \<lbrace>\<lambda>_. kept aag C M N S st0\<rbrace>"
  unfolding arch_perform_invocation_def valid_arch_inv_def fun_app_def
  by (simp only: arch_invocation.case) (rule liftE_wp[THEN validE_valid], rule page_kept)

end

crunch set_priority
  for its_cdt[wp]: "\<lambda>s :: det_state. P (cdt s)"
  and its_original[wp]: "\<lambda>s :: det_state. P (is_original_cap s)"
  and its_caps[wp]: "\<lambda>s :: det_state. P (caps_of_state s)"
  and its_types[wp]: "\<lambda>s :: det_state. P (typ_at T p s)"
  (wp: crunch_wps thread_set_caps_of_state_trivial simp: crunch_simps ran_tcb_cap_cases)

lemma set_priority_view [wp]: "set_priority t p \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
  by (rule view_lift; wp)

text \<open>The slot that a request fills, empties or revokes.\<close>

definition request_slot :: "invocation \<Rightarrow> cslot_ptr option" where
  "request_slot i = (case i of InvokeCNode j \<Rightarrow> (case j of InsertCall _ _ slot \<Rightarrow> Some slot
     | DeleteCall slot \<Rightarrow> Some slot | RevokeCall slot \<Rightarrow> Some slot | _ \<Rightarrow> None) | _ \<Rightarrow> None)"

context
  fixes aag :: "'a PAS" and C :: "'a set" and M N S :: "cslot_ptr set" and st0 :: det_state
begin

private abbreviation (input) "good_call \<equiv> kept aag C M N S st0"

lemma thread_kept:
  "\<lbrace>good_call and invs and tcb_at t\<rbrace> suspend t \<lbrace>\<lambda>_. good_call\<rbrace>"
  "\<lbrace>good_call and invs and tcb_at t\<rbrace> restart t \<lbrace>\<lambda>_. good_call\<rbrace>"
proof -
  have cancelled: "\<lbrace>good_call and invs and tcb_at t\<rbrace> cancel_ipc t \<lbrace>\<lambda>_ s. good_call s \<and> tcb_at t s\<rbrace>"
    by (wpsimp wp: cancel_kept)
  have original: "\<lbrace>\<lambda>s. good_call s \<and> tcb_at t s\<rbrace> set_original (t, i) b \<lbrace>\<lambda>_ s. good_call s \<and> tcb_at t s\<rbrace>" for i b
  proof (rule validI)
    fix s r s' assume s: "good_call s \<and> tcb_at t s" and step: "(r, s') \<in> fst (set_original (t, i) b s)"
    have "good_call s'" by (rule use_valid[OF step set_original_kept s])
    then show "good_call s' \<and> tcb_at t s'" using s good_parts(1) by blast
  qed
  have master: "\<lbrace>\<lambda>s. good_call s \<and> tcb_at t s\<rbrace> setup_reply_master t \<lbrace>\<lambda>_. good_call\<rbrace>"
    unfolding setup_reply_master_def
    apply (rule bind_wp_fwd[OF get_cap_inv])
    apply (rename_tac c, case_tac "c = NullCap"; simp)
     apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. good_call s \<and> tcb_at t s"])
      apply (rule original)
     apply (rule set_unwatched_kept)
    apply wpsimp
    done
  show "\<lbrace>good_call and invs and tcb_at t\<rbrace> suspend t \<lbrace>\<lambda>_. good_call\<rbrace>"
    unfolding suspend_def update_restart_pc_def
    by (wpsimp wp: hoare_drop_imps hoare_strengthen_post[OF cancelled])
  show "\<lbrace>good_call and invs and tcb_at t\<rbrace> restart t \<lbrace>\<lambda>_. good_call\<rbrace>"
    unfolding restart_def by (wpsimp wp: master hoare_strengthen_post[OF cancelled] gts_wp)
qed

lemma request_kept:
  assumes request: "planned_request aag U C use cn bits i s"
    and M: "\<And>slot. request_slot i = Some slot \<Longrightarrow> slot \<in> M \<and> slot \<in> S \<and> slot \<notin> N"
  shows "\<lbrace>\<lambda>s'. s' = s \<and> good_call s \<and> pas_refined (limits aag U C V u) s \<and> einvs s \<and> simple_sched_action s \<and> valid_invocation i s\<rbrace>
    perform_invocation blocking calling i \<lbrace>\<lambda>_. good_call\<rbrace>, \<lbrace>\<lambda>_. good_call\<rbrace>"
proof (cases i)
  case (InvokeNotification n b)
  then show ?thesis by (wpsimp wp: signal_kept)
next
  case (InvokeTCB j)
  then show ?thesis
  proof (cases j)
    case (ThreadControl t slot ep mcp prio cr vr buf)
    then have none: "ep = None" "mcp = None" "cr = None" "vr = None" "buf = None"
      using request unfolding InvokeTCB planned_request_def may_ask_def by (simp_all split: option.splits)
    have "\<lbrace>good_call\<rbrace> invoke_tcb (ThreadControl t slot None None prio None None None) \<lbrace>\<lambda>_. good_call\<rbrace>, \<lbrace>\<lambda>_. good_call\<rbrace>"
      by (cases prio; simp add: option_update_thread_def; wpsimp)
    then show ?thesis unfolding InvokeTCB ThreadControl none
      by (simp only: perform_invocation.simps) (erule hoare_weaken_preE, simp)
  qed (use request in \<open>simp add: planned_request_def may_ask_def; wpsimp wp: thread_kept\<close>)+
next
  case (InvokeCNode j)
  then show ?thesis
  proof (cases j)
    case (InsertCall cap src dest)
    have "given_cap aag C cap \<and> \<not> is_untyped_cap cap" "dest \<in> M"
      using request M[of dest] unfolding InvokeCNode InsertCall planned_request_def request_slot_def by (cases cap; simp)+
    then show ?thesis unfolding InvokeCNode InsertCall by (wpsimp wp: insert_kept simp: invoke_cnode_def)
  next
    case (DeleteCall slot)
    then have "slot \<in> S" "slot \<notin> N" "cte_wp_at channel_cap slot s"
      using request M[of slot] unfolding InvokeCNode planned_request_def request_slot_def by simp_all
    then have "\<lbrace>\<lambda>s'. s' = s \<and> good_call s\<rbrace> cap_delete slot \<lbrace>\<lambda>_. good_call\<rbrace>, \<lbrace>\<lambda>_. good_call\<rbrace>"
      by (intro valid_validE hoare_weaken_pre[OF delete_kept]) (simp add: below_self)
    then show ?thesis unfolding InvokeCNode DeleteCall
      by (simp add: invoke_cnode_def) (rule hoare_weaken_preE, erule bindE_wp_fwd, wp, simp)
  next
    case (RevokeCall slot)
    then have "slot \<in> S" "cte_wp_at channel_cap slot s"
      using request M[of slot] unfolding InvokeCNode planned_request_def request_slot_def by simp_all
    then show ?thesis unfolding InvokeCNode RevokeCall
      by (wpsimp wp: revoke_kept[where U=U and V=V and u=u] simp: invoke_cnode_def)
  qed (use request in \<open>simp add: planned_request_def may_ask_def\<close>)+
next
  case (InvokeArchObject j)
  then obtain p where i: "i = InvokeArchObject (AARCH64_A.InvokePage p)" using request Arch.only_pages by blast
  show ?thesis
    unfolding i perform_invocation.simps fun_app_def
    by (rule hoare_weaken_preE, rule valid_validE, rule Arch.page_request_kept)
       (use request in \<open>auto simp: i Arch.planned_page\<close>)
qed (use request in \<open>simp add: planned_request_def may_ask_def\<close>)+

lemma monitor_receives:
  assumes st: "good_call st" "invs st" "pas_refined (limits aag U C V u) st" and may: "may_wait aag C st"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_recv blocking \<lbrace>\<lambda>_. good_call\<rbrace>"
proof -
  let ?t = "cur_thread st"
  have t: "tcb_at ?t st" using st(2) by (simp add: tcb_at_invs)
  have look: "\<lbrace>\<lambda>s. s = st\<rbrace> lookup_cap ?t ptr
      \<lbrace>\<lambda>c s. s = st \<and> (\<exists>ep b R. c = EndpointCap ep b R \<and> AllowRead \<in> R \<and> pasObjectAbs aag ep \<in> C)\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    if "(ptr, st) \<in> fst ((liftM data_to_cptr $ as_user ?t $ getRegister AARCH64_A.cap_register) st)" for ptr
    apply (rule hoare_weaken_preE[OF hoare_strengthen_postE[OF remember_both[where R=\<top> and Q="\<top>\<top>"]]])
        apply wpsimp
       apply wpsimp
    using may that unfolding may_wait_def by fastforce+
  have forget: "\<lbrace>\<lambda>s. s = st\<rbrace> delete_caller_cap ?t
      \<lbrace>\<lambda>_ s. (pas_refined (limits aag U C V u) s \<and> invs s) \<and> good_call s \<and> tcb_at ?t s\<rbrace>"
    by (rule hoare_weaken_pre, rule hoare_vcg_conj_lift[OF forget_caller_keeps_limits
          hoare_vcg_conj_lift[OF forget_kept]], wpsimp) (use st t in auto)
  have wait: "\<lbrace>\<lambda>s. s = st\<rbrace> delete_caller_cap ?t >>= (\<lambda>_. receive_ipc ?t (EndpointCap ep b R) blocking) \<lbrace>\<lambda>_. good_call\<rbrace>"
    if "pasObjectAbs aag ep \<in> C" for ep b R
    by (rule bind_wp_fwd, rule forget, rule hoare_weaken_pre, rule receive_kept[where U=U and V=V and u=u]) (simp add: that)
  show ?thesis
    unfolding handle_recv_def Let_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>t s. s = st \<and> t = ?t"], wpsimp)
    apply (rename_tac t, case_tac "t \<noteq> ?t", simp, simp only: not_not simp_thms)
    apply (rule bind_wp_fwd[where Q'="\<lambda>ptr s. s = st
        \<and> (ptr, st) \<in> fst ((liftM data_to_cptr $ as_user ?t $ getRegister AARCH64_A.cap_register) st)"])
     apply (rule hoare_weaken_pre, rule remember, wpsimp wp: user_getreg_inv, simp)
    apply (rename_tac ptr, case_tac "(ptr, st) \<notin> fst ((liftM data_to_cptr $ as_user ?t $ getRegister AARCH64_A.cap_register) st)", simp)
    apply (simp only: not_not simp_thms)
    apply (rule catch_wp[where E="\<lambda>_ _. False"], simp)
    apply (subst fun_app_def, unfold cap_fault_on_failure_def)
    apply (rule handleE'_wp[where F="\<lambda>_ _. False"], simp)
    apply (rule bindE_wp_fwd, erule look)
    apply (rule known(2))
    apply (elim exE conjE)
    apply (simp add: liftE_validE)
    apply (rule wait, assumption)
    done
qed

section \<open>One kernel entry\<close>

lemma call_kept:
  assumes "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. good_call\<rbrace>, \<lbrace>\<lambda>_ s. good_call s \<and> no_vcpu_active (arch_state s)\<rbrace>"
    and "invs st" "ev \<noteq> event.Interrupt \<longrightarrow> ct_active st"
    and step: "(r, s) \<in> fst (call_kernel ev st)"
  shows "good_call s"
proof -
  have i: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<top>\<top>\<rbrace>, \<lbrace>\<lambda>_. invs\<rbrace>"
    by (rule hoare_weaken_preE, rule hoare_strengthen_postE, rule valid_validE, rule he_invs) (use assms(2,3) in auto)
  have "\<lbrace>\<lambda>s. s = st\<rbrace> call_kernel ev \<lbrace>\<lambda>_. good_call\<rbrace>"
    unfolding call_kernel_def
    apply (wp schedule_view)
      apply (rule interrupt_kept)
     apply (rule hoare_strengthen_postE[OF both_outcomes[OF assms(1) i]]; simp)
    apply simp
    done
  from use_valid[OF step this] show ?thesis by simp
qed

end

section \<open>What each party asks for\<close>

lemma planned_request_same:
  assumes "view s = view st"
  shows "changing_slot use cn bits s = changing_slot use cn bits st"
    and "planned_request aag U C use cn bits i s = planned_request aag U C use cn bits i st"
proof -
  have caps: "caps_of_state s = caps_of_state st" using assms by (simp add: view_def)
  then show slots: "changing_slot use cn bits s = changing_slot use cn bits st"
    by (simp add: changing_slot_def fun_eq_iff)
  show "planned_request aag U C use cn bits i s = planned_request aag U C use cn bits i st"
    unfolding planned_request_def may_ask_def cte_wp_at_caps_of_state caps slots by (rule refl)
qed

lemma kept_plain:
  assumes "kept aag C M N S st s" "invs st" "plain_thread aag C t (view st)" "tcb_at t st"
  shows "plain_thread aag C t (view s)"
proof -
  have k: "\<And>slot. watched (\<lambda>p. tcb_at p st) slot \<Longrightarrow> may_become aag C M N slot (caps_of_state st slot) (caps_of_state s slot)"
    using assms(1) unfolding kept_view_def view_def by (case_tac slot) simp
  have "plain_cap aag C c"
    if table: "caps_of_state s (t, tcb_cnode_index 0) = Some (CNodeCap q b g)" and c: "caps_of_state s (q, i) = Some c" for q b g i c
  proof -
    have "may_become aag C M N (t, tcb_cnode_index 0) (caps_of_state st (t, tcb_cnode_index 0)) (Some (CNodeCap q b g))"
      using k[of "(t, tcb_cnode_index 0)"] table by (simp add: watched_def)
    then have old: "caps_of_state st (t, tcb_cnode_index 0) = Some (CNodeCap q b g)"
      unfolding may_become_def by (auto simp: frame_cap_def same_frame_def)
    have "\<not> tcb_at q st"
      using caps_of_state_valid[OF assms(2) old] by (auto simp: valid_cap_simps obj_at_def is_obj_defs)
    then have "may_become aag C M N (q, i) (caps_of_state st (q, i)) (Some c)"
      using k[of "(q, i)"] c by (simp add: watched_def)
    moreover have "plain_cap aag C c'" if "caps_of_state st (q, i) = Some c'" for c'
      using assms(3) old that unfolding plain_thread_def view_def by fastforce
    ultimately show ?thesis
      unfolding may_become_def by (elim disjE exE conjE; force simp: frame_cap_def same_frame_def elim: given_cap.elims)
  qed
  then show ?thesis unfolding plain_thread_def view_def by auto
qed

context Arch begin

lemma vm_fault_view: "\<lbrace>\<lambda>s. Q (view s)\<rbrace> handle_vm_fault t f \<lbrace>\<lambda>_ s. Q (view s)\<rbrace>, \<lbrace>\<lambda>_ s. Q (view s)\<rbrace>"
  unfolding handle_vm_fault_def by (cases f; wpsimp)

lemma hypervisor_fault_is_fault:
  assumes fault: "\<And>g. \<lbrace>\<lambda>s. Q (view s)\<rbrace> handle_fault t g \<lbrace>\<lambda>_. R\<rbrace>"
  shows "\<lbrace>\<lambda>s. Q (view s)\<rbrace> handle_hypervisor_fault t f \<lbrace>\<lambda>_. R\<rbrace>"
proof (cases f)
  case (ARMVCPUFault hsr)
  have "\<lbrace>\<lambda>s. Q (view s)\<rbrace> do_machine_op getESR >>= (\<lambda>esr. handle_fault t (g esr)) \<lbrace>\<lambda>_. R\<rbrace>" for g
    by (rule bind_wp_fwd[where Q'="\<lambda>_ s. Q (view s)"], wp, rule fault)
  then show ?thesis unfolding ARMVCPUFault by (simp add: fault)
qed

end

lemma plain_event_kept:
  assumes st: "kept aag C M N S st st" "einvs st" "ev \<noteq> event.Interrupt \<longrightarrow> ct_active st" "schact_is_rct st"
      "pas_refined (limits aag U C V u) st"
    and plain: "plain_thread aag C (cur_thread st) (view st)" and answer: "ct_active st \<Longrightarrow> may_answer st"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. kept aag C M N S st\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof -
  let ?t = "cur_thread st" and ?good = "kept aag C M N S st"
  let ?P = "\<lambda>s. ?good s \<and> plain_thread aag C ?t (view s)"
  have t: "tcb_at ?t st" using st(2) by (simp add: tcb_at_invs)
  have lifted: "(\<And>Q. f \<lbrace>\<lambda>s. Q (view s)\<rbrace>) \<Longrightarrow> f \<lbrace>?P\<rbrace>" for f :: "(det_state, 'r) nondet_monad"
    .
  note machine = lifted[OF machine_view] and user = lifted[OF steady(2)]
  have fault: "\<lbrace>?P\<rbrace> handle_fault ?t f \<lbrace>\<lambda>_. ?good\<rbrace>" for f by (rule fault_kept)
  have first: "\<lbrace>\<lambda>s. s = st\<rbrace> gets cur_thread >>= g \<lbrace>\<lambda>_. ?good\<rbrace>"
    if "\<lbrace>?P\<rbrace> g ?t \<lbrace>\<lambda>_. ?good\<rbrace>" for g :: "obj_ref \<Rightarrow> (det_state, unit) nondet_monad"
    apply (rule bind_wp_fwd[where Q'="\<lambda>t s. s = st \<and> t = ?t"], wpsimp)
    apply (rule known(1), simp)
    apply (rule hoare_weaken_pre, rule that)
    using st(1) plain by simp
  show ?thesis
  proof (cases ev)
    case (SyscallEvent call)
    have active: "ct_active st" using st(3) SyscallEvent by simp
    note asks = plain_invokes[OF st(1,2) active st(4) plain]
    note waits = plain_receives[OF st(1) _ st(5) plain]
    have inv: "invs st" using st(2) by simp
    note may = answer[OF active]
    have answers: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_reply \<lbrace>\<lambda>_. ?good\<rbrace>"
      by (rule hoare_weaken_pre, rule answer_kept) (simp add: st(1) t may)
    have after: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_reply \<lbrace>\<lambda>_ s. ?good s \<and> invs s \<and> pas_refined (limits aag U C V u) s \<and> cur_thread s = ?t\<rbrace>"
    proof (rule validI)
      fix s r s' assume "s = st" and "(r, s') \<in> fst (handle_reply s)"
      then have step: "(r, s') \<in> fst (handle_reply st)" by simp
      have "invs s'" by (rule use_valid[OF step hr_invs]) (use inv active in simp)
      moreover have "pas_refined (limits aag U C V u) s'"
        by (rule use_valid[OF step handle_reply_keeps_limits]) (use st(5) inv may in simp)
      ultimately show "?good s' \<and> invs s' \<and> pas_refined (limits aag U C V u) s' \<and> cur_thread s' = ?t"
        using use_valid[OF step answers refl] use_valid[OF step handle_reply_untouched[OF active may] refl]
        unfolding untouched_def by blast
    qed
    have both: "\<lbrace>\<lambda>s. s = st\<rbrace> do handle_reply; handle_recv True od \<lbrace>\<lambda>_. ?good\<rbrace>"
      apply (rule bind_wp_fwd, rule after)
      apply (simp only: K_bind_def)
      apply (rule pointwise, elim conjE)
      apply (rule plain_receives, assumption+)
      apply (simp, rule kept_plain[OF _ inv plain t], assumption)
      done
    have yield: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_yield \<lbrace>\<lambda>_. ?good\<rbrace>"
      by (rule hoare_weaken_pre, rule handle_yield_view) (simp add: st(1))
    show ?thesis
      unfolding SyscallEvent
      by (cases call; simp add: handle_send_def handle_call_def asks)
         ((rule waits answers yield both[unfolded K_bind_def]; simp add: inv)+)
  next
    case Interrupt
    then show ?thesis
      by simp (rule hoare_weaken_pre, rule interrupt_kept, use st(1,2) plain in simp)
  next
    case (UnknownSyscall n)
    then show ?thesis by simp (rule first, wp fault)
  next
    case (UserLevelFault a b)
    then show ?thesis by simp (rule first, wp fault)
  next
    case (VMFaultEvent f)
    have "\<lbrace>?P\<rbrace> handle_vm_fault ?t f \<lbrace>\<lambda>_. ?P\<rbrace>, \<lbrace>\<lambda>_. ?P\<rbrace>"
      by (rule Arch.vm_fault_view)
    then have "\<lbrace>?P\<rbrace> handle_vm_fault ?t f \<lbrace>\<lambda>_. ?good\<rbrace>, \<lbrace>\<lambda>_. ?P\<rbrace>" by (rule hoare_strengthen_postE; simp)
    then have "\<lbrace>?P\<rbrace> handle_vm_fault ?t f <catch> handle_fault ?t \<lbrace>\<lambda>_. ?good\<rbrace>" by (rule catch_wp[OF fault])
    then have "\<lbrace>?P\<rbrace> do handle_vm_fault ?t f <catch> handle_fault ?t; return () od \<lbrace>\<lambda>_. ?good\<rbrace>"
      by (rule bind_wp_fwd) wp
    then show ?thesis unfolding VMFaultEvent by simp (rule first, simp)
  next
    case (HypervisorEvent f)
    have "\<lbrace>?P\<rbrace> handle_hypervisor_fault ?t f \<lbrace>\<lambda>_. ?good\<rbrace>"
      by (rule Arch.hypervisor_fault_is_fault) (rule fault)
    then show ?thesis unfolding HypervisorEvent by simp (rule first, simp)
  qed
qed

lemma listed_event_kept:
  assumes st: "kept aag C M N S st st" "einvs st" "ct_active st" "schact_is_rct st" "pas_refined (limits aag U C V u) st"
    and may: "may_do aag U C (call_event c) st"
    and request: "\<And>i. has_message c \<Longrightarrow> c \<noteq> Yield \<Longrightarrow> asks st i \<Longrightarrow> planned_request aag U C use cn bits i st"
    and M: "\<And>i slot. has_message c \<Longrightarrow> c \<noteq> Yield \<Longrightarrow> asks st i \<Longrightarrow> request_slot i = Some slot
      \<Longrightarrow> slot \<in> M \<and> slot \<in> S \<and> slot \<notin> N"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event (call_event c) \<lbrace>\<lambda>_. kept aag C M N S st\<rbrace>, \<lbrace>\<lambda>_. kept aag C M N S st\<rbrace>"
proof -
  let ?t = "cur_thread st" and ?good = "kept aag C M N S st"
  have t: "tcb_at ?t st" and inv: "invs st" using st(2) by (simp_all add: tcb_at_invs)
  have asks: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking \<lbrace>\<lambda>_. ?good\<rbrace>, \<lbrace>\<lambda>_. ?good\<rbrace>"
    if c: "has_message c" "c \<noteq> Yield" and found: "finds_capabilities st" for calling blocking
  proof (rule invocation_kept[OF st(1-4) disjI1[OF found], where R="pas_refined (limits aag U C V u)"])
    show "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state ?t Restart \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>"
      by (wpsimp wp: set_thread_state_pas_refined simp: st(5))
    fix i assume "asks st i"
    note r = request[OF c this] and M = M[OF c this]
    show "\<lbrace>\<lambda>s. einvs s \<and> simple_sched_action s \<and> valid_invocation i s \<and> view s = view st \<and> pas_refined (limits aag U C V u) s\<rbrace>
        perform_invocation blocking calling i \<lbrace>\<lambda>_. ?good\<rbrace>, \<lbrace>\<lambda>_. ?good\<rbrace>"
      unfolding validE_def
    proof (rule pointwise, unfold validE_def[symmetric], elim conjE)
      fix s assume s: "einvs s" "simple_sched_action s" "valid_invocation i s" "view s = view st" "pas_refined (limits aag U C V u) s"
      have "?good s" using st(1) s(4) by simp
      then show "\<lbrace>\<lambda>s'. s' = s\<rbrace> perform_invocation blocking calling i \<lbrace>\<lambda>_. ?good\<rbrace>, \<lbrace>\<lambda>_. ?good\<rbrace>"
        by (intro hoare_weaken_preE[OF request_kept[where s=s and U=U and use=use and cn=cn and bits=bits and V=V and u=u]])
           (use r M s in \<open>simp_all add: planned_request_same[OF s(4)]\<close>)
    qed
  qed
  have waits: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_recv b \<lbrace>\<lambda>_. ?good\<rbrace>" if "may_wait aag C st" for b
    by (rule monitor_receives[OF st(1) inv st(5) that])
  have both: "\<lbrace>\<lambda>s. s = st\<rbrace> do handle_reply; handle_recv True od \<lbrace>\<lambda>_. ?good\<rbrace>"
    if m: "may_answer st" "\<forall>r s'. (r, s') \<in> fst (handle_reply st) \<longrightarrow> may_wait aag C s'"
  proof -
    have after: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_reply \<lbrace>\<lambda>_ s. ?good s \<and> invs s \<and> pas_refined (limits aag U C V u) s \<and> may_wait aag C s\<rbrace>"
    proof (rule validI)
      fix s r s' assume "s = st" and "(r, s') \<in> fst (handle_reply s)"
      then have step: "(r, s') \<in> fst (handle_reply st)" by simp
      have "invs s'" by (rule use_valid[OF step hr_invs]) (use inv st(3) in simp)
      moreover have "pas_refined (limits aag U C V u) s'"
        by (rule use_valid[OF step handle_reply_keeps_limits]) (use st(5) inv m(1) in simp)
      moreover have "?good s'" by (rule use_valid[OF step answer_kept]) (simp add: st(1) t m(1))
      ultimately show "?good s' \<and> invs s' \<and> pas_refined (limits aag U C V u) s' \<and> may_wait aag C s'"
        using m(2) step by blast
    qed
    show ?thesis
      by (rule bind_wp_fwd, rule after, simp only: K_bind_def) (rule pointwise, elim conjE, rule monitor_receives)
  qed
  have yield: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_yield \<lbrace>\<lambda>_. ?good\<rbrace>"
    by (rule hoare_weaken_pre, rule handle_yield_view) (simp add: st(1))
  note calls = handle_send_def handle_call_def
  have liftwp: "\<lbrace>P\<rbrace> f \<lbrace>\<lambda>_. ?good\<rbrace> \<Longrightarrow> \<lbrace>P\<rbrace> liftE f \<lbrace>\<lambda>_. ?good\<rbrace>, \<lbrace>\<lambda>_. ?good\<rbrace>" for P and f :: "(det_state, unit) nondet_monad"
    by (simp add: liftE_validE)
  show ?thesis
  proof (cases "has_message c \<and> c \<noteq> Yield")
    case True
    then show ?thesis using may asks unfolding has_message_def by (cases c; simp add: calls)
  next
    case False
    then show ?thesis using may waits both[unfolded K_bind_def] yield
      unfolding has_message_def by (cases c; simp add: liftwp)
  qed
qed

section \<open>What stays true from one kernel entry to the next\<close>

text \<open>
  \<open>on_plan\<close> is \<open>slots_planned\<close> with what is needed to keep it. The thread \<open>mt\<close> is the monitor's,
  and the only one of its party. A domain that gets grants is an untrusted party with one thread,
  and its CNodes hold nothing but channels and notifications. The slots that the plan needs were
  not derived from a slot that is spare, belongs to a thread, or belongs to an untrusted party.
\<close>

definition domain_cnodes :: "(cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> nat \<Rightarrow> det_state \<Rightarrow> obj_ref set" where
  "domain_cnodes use cn bits s = {x. \<exists>p first depth. use p = DomainCNode first depth
     \<and> caps_of_state s (cn, place bits p) = Some (CNodeCap x (unat depth) [])}"

definition only_channels :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> 'a \<Rightarrow> det_state \<Rightarrow> bool" where
  "only_channels aag chans u s \<longleftrightarrow>
     (\<forall>q i c. pasObjectAbs aag q = u \<and> \<not> tcb_at q s \<and> caps_of_state s (q, i) = Some c \<longrightarrow> plain_cap aag chans c)"

definition one_thread :: "'a PAS \<Rightarrow> 'a \<Rightarrow> det_state \<Rightarrow> bool" where
  "one_thread aag u s \<longleftrightarrow>
     (\<forall>t t'. tcb_at t s \<and> tcb_at t' s \<and> pasObjectAbs aag t = u \<and> pasObjectAbs aag t' = u \<longrightarrow> t = t')"

definition needed :: "(cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> nat \<Rightarrow> cslot_ptr set" where
  "needed use cn bits = {(cn, place bits p) | p. use p \<in> {Endpoint, Notification, Control}}"

definition taken :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> nat \<Rightarrow> det_state \<Rightarrow> cslot_ptr set" where
  "taken aag U use cn bits s = {(cn, place bits p) | p. use p = Spare}
     \<union> {(q, i). tcb_at q s \<or> pasObjectAbs aag q \<in> U}"

definition on_plan :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> nat \<Rightarrow> obj_ref \<Rightarrow> det_state \<Rightarrow> bool" where
  "on_plan aag U use cn bits mt s \<longleftrightarrow>
     slots_planned aag U (channels aag U s) use cn bits mt s
   \<and> tcb_at mt s \<and> pasObjectAbs aag mt \<notin> U \<and> one_thread aag (pasObjectAbs aag mt) s
   \<and> (\<forall>x \<in> domain_cnodes use cn bits s. pasObjectAbs aag x \<in> U
        \<and> only_channels aag (channels aag U s) (pasObjectAbs aag x) s \<and> one_thread aag (pasObjectAbs aag x) s)
   \<and> apart (needed use cn bits) (taken aag U use cn bits s) (cdt s)"

lemma apart_subset: "apart N S m \<Longrightarrow> S' \<subseteq> S \<Longrightarrow> apart N S' m"
  unfolding apart_def by blast

lemma apart_disjoint: "apart N S m \<Longrightarrow> slot \<in> N \<Longrightarrow> slot \<notin> S"
  unfolding apart_def by blast

lemma plain_mono: "plain_cap aag C c \<Longrightarrow> C \<subseteq> C' \<Longrightarrow> plain_cap aag C' c"
  by (cases c) auto

lemma cnode_not_thread:
  assumes "invs s" "caps_of_state s slot = Some (CNodeCap q b g)" shows "\<not> tcb_at q s"
  using caps_of_state_valid[OF assms] by (auto simp: valid_cap_simps obj_at_def is_obj_defs)

lemma changing_holds_channel:
  assumes "slots_planned aag U C use cn bits mt s" "changing_slot use cn bits s slot"
  shows "\<exists>c. caps_of_state s slot = Some c \<and> channel_cap c"
proof -
  have fits: "\<exists>cap. caps_of_state s (cn, place bits p) = Some cap \<and> fits aag U C s (use p) cap" if "use p \<noteq> Other" for p
    using assms(1) that unfolding slots_planned_def slot_fits_def by blast
  from assms(2) show ?thesis unfolding changing_slot_def
  proof (elim disjE exE conjE)
    fix p assume "use p = Spare" "slot = (cn, place bits p)"
    then show ?thesis using fits[of p] by auto
  next
    fix p first depth x i
    assume "use p = DomainCNode first depth" "caps_of_state s (cn, place bits p) = Some (CNodeCap x (unat depth) [])"
      "for_grants first i" "slot = (x, place (unat depth) i)"
    then show ?thesis using fits[of p] by (auto simp: cte_wp_at_caps_of_state)
  qed
qed

text \<open>
  It is enough that a kernel entry minds the slots of the monitor and of the domains that get
  grants. \<open>q\<close> below is an object of one of them. The other untrusted parties may do what they like
  with their own.
\<close>

lemma place_inj:
  assumes "p < 2 ^ bits" "q < 2 ^ bits" "bits < 64" "place bits p = place bits q"
  shows "p = q"
proof -
  have "to_bl p = replicate (64 - bits) False @ place bits p" if "p < 2 ^ bits" for p :: machine_word
    using address_split[OF that assms(3)] append_take_drop_id[of "64 - bits" "to_bl p"] by (simp add: place_def)
  then have "to_bl p = to_bl q" using assms by metis
  then show ?thesis by (rule word_bl.Rep_eqD)
qed

lemma plan_preserved:
  assumes plan: "on_plan aag U use cn bits mt st" and inv: "invs st"
    and C: "channels aag U st \<subseteq> channels aag U s"
    and slots: "\<And>q i. pasObjectAbs aag q \<notin> U \<or> pasObjectAbs aag q \<in> pasObjectAbs aag ` domain_cnodes use cn bits st
        \<Longrightarrow> watched (\<lambda>p. tcb_at p st) (q, i)
        \<Longrightarrow> may_become aag (channels aag U st) M (needed use cn bits) (q, i) (caps_of_state st (q, i)) (caps_of_state s (q, i))"
    and threads: "\<And>q. pasObjectAbs aag q \<notin> U \<or> pasObjectAbs aag q \<in> pasObjectAbs aag ` domain_cnodes use cn bits st
        \<Longrightarrow> tcb_at q s = tcb_at q st"
    and M: "\<And>slot. slot \<in> M \<Longrightarrow> changing_slot use cn bits st slot"
    and cdt: "apart (needed use cn bits) (taken aag U use cn bits st) (cdt s)"
  shows "on_plan aag U use cn bits mt s"
proof -
  let ?C = "channels aag U st" and ?C' = "channels aag U s" and ?N = "needed use cn bits" and ?S = "taken aag U use cn bits st"
  let ?abs = "pasObjectAbs aag"
  note p = plan[unfolded on_plan_def]
  have planned: "slots_planned aag U ?C use cn bits mt st" and mt: "tcb_at mt st" "?abs mt \<notin> U" "one_thread aag (?abs mt) st"
    and domains: "\<And>x. x \<in> domain_cnodes use cn bits st \<Longrightarrow> ?abs x \<in> U \<and> only_channels aag ?C (?abs x) st \<and> one_thread aag (?abs x) st"
    and before: "apart ?N ?S (cdt st)"
    using p by blast+
  note q = planned[unfolded slots_planned_def]
  have bits: "0 < bits" "bits < 64" and cn: "?abs cn \<notin> U"
    and table: "caps_of_state st (mt, tcb_cnode_index 0) = Some (own_cspace cn bits)" using q by blast+
  have cn': "\<not> tcb_at cn st" using cnode_not_thread[OF inv table[unfolded own_cspace_def]] .
  have in_S: "slot \<in> ?S" if "slot \<in> M" for slot
    using M[OF that] domains unfolding changing_slot_def taken_def domain_cnodes_def by fastforce
  have own: "may_become aag ?C M ?N (cn, i) (caps_of_state st (cn, i)) (caps_of_state s (cn, i))" for i
    by (rule slots) (use cn cn' in \<open>auto simp: watched_def\<close>)
  have same: "caps_of_state s slot = Some c"
    if c: "caps_of_state st slot = Some c" and b: "may_become aag ?C M ?N slot (caps_of_state st slot) (caps_of_state s slot)"
      and other: "\<not> channel_cap c" "\<not> reply_cap c" "\<not> frame_cap c" for slot c
  proof -
    have "slot \<notin> M" using changing_holds_channel[OF planned M[of slot]] c other(1) by auto
    then show ?thesis using b c other unfolding may_become_def by (auto dest: frame_kinds)
  qed
  have stays: "caps_of_state s slot = Some c"
    if c: "caps_of_state st slot = Some c" and b: "may_become aag ?C M ?N slot (caps_of_state st slot) (caps_of_state s slot)"
      and k: "slot \<in> ?N" "channel_cap c" for slot c
  proof -
    have "slot \<notin> M" using apart_disjoint[OF before k(1)] in_S by blast
    moreover have "\<not> reply_cap c" "\<not> frame_cap c" using k(2) by (auto simp: reply_cap_def frame_cap_def same_frame_def)
    ultimately show ?thesis using b c k(1) unfolding may_become_def by (auto dest: frame_kinds)
  qed
  have none: "caps_of_state st slot = None"
    if "caps_of_state s slot = None" "may_become aag ?C M ?N slot (caps_of_state st slot) (caps_of_state s slot)" for slot
    using that unfolding may_become_def by auto
  have fits: "p < 2 ^ bits \<and> (\<exists>cap. caps_of_state st (cn, place bits p) = Some cap \<and> fits aag U ?C st (use p) cap)" if "use p \<noteq> Other" for p
    using q that unfolding slot_fits_def by blast
  have node: "caps_of_state s (cn, i) = Some (CNodeCap x b g) \<longleftrightarrow> caps_of_state st (cn, i) = Some (CNodeCap x b g)" for i x b g
  proof
    assume new: "caps_of_state s (cn, i) = Some (CNodeCap x b g)"
    then show "caps_of_state st (cn, i) = Some (CNodeCap x b g)"
      using own[of i] unfolding may_become_def by (auto simp: frame_cap_def same_frame_def)
  qed (rule same[OF _ own]; simp add: reply_cap_def frame_cap_def same_frame_def)
  have nodes: "domain_cnodes use cn bits s = domain_cnodes use cn bits st"
    unfolding domain_cnodes_def node by (rule refl)
  have thread: "caps_of_state s (cn, i) = Some (ThreadCap t)" if "caps_of_state st (cn, i) = Some (ThreadCap t)" for i t
    by (rule same[OF that own]) (simp_all add: reply_cap_def frame_cap_def same_frame_def)
  have channel: "\<exists>c'. caps_of_state s slot = Some c' \<and> (c' = c \<or> given_cap aag ?C c')"
    if c: "caps_of_state st slot = Some c" "channel_cap c"
      and b: "may_become aag ?C M ?N slot (caps_of_state st slot) (caps_of_state s slot)" for slot c
    using that unfolding may_become_def by (auto simp: frame_cap_def same_frame_def)
  have holds: "slot_fits aag U ?C' cn bits s p (use p)" if used: "use p \<noteq> Other" for p
  proof -
    obtain cap where cap: "p < 2 ^ bits" "caps_of_state st (cn, place bits p) = Some cap" "fits aag U ?C st (use p) cap"
      using fits[OF used] by blast
    have "\<exists>cap'. caps_of_state s (cn, place bits p) = Some cap' \<and> fits aag U ?C' s (use p) cap'"
    proof (cases "use p")
      case Thread
      then show ?thesis using cap(2,3) thread by fastforce
    next
      case (DomainCNode first depth)
      then obtain x where x: "cap = CNodeCap x (unat depth) []" "0 < depth" "depth \<le> 64"
          "\<And>i. for_grants first i \<Longrightarrow> cte_wp_at channel_cap (x, place (unat depth) i) st"
        using cap(3) by auto
      have mine: "x \<in> domain_cnodes use cn bits st" unfolding domain_cnodes_def using DomainCNode cap(2) x(1) by blast
      have "\<not> tcb_at x st" using cnode_not_thread[OF inv cap(2)[unfolded x(1)]] .
      then have b: "may_become aag ?C M ?N (x, i) (caps_of_state st (x, i)) (caps_of_state s (x, i))" for i
        by (intro slots) (use mine in \<open>auto simp: watched_def\<close>)
      have "cte_wp_at channel_cap (x, place (unat depth) i) s" if "for_grants first i" for i
      proof -
        obtain c where c: "caps_of_state st (x, place (unat depth) i) = Some c" "channel_cap c"
          using x(4)[OF \<open>for_grants first i\<close>] by (auto simp: cte_wp_at_caps_of_state)
        from channel[OF c b] c(2) show ?thesis by (auto simp: cte_wp_at_caps_of_state elim: given_cap.elims)
      qed
      moreover have "caps_of_state s (cn, place bits p) = Some cap" using cap(2) node unfolding x(1) by blast
      ultimately show ?thesis using DomainCNode x by simp
    next
      case Endpoint
      then have k: "(cn, place bits p) \<in> ?N" by (auto simp: needed_def)
      then show ?thesis using stays[OF cap(2) own k] cap(3) C Endpoint by auto
    next
      case Notification
      then have k: "(cn, place bits p) \<in> ?N" by (auto simp: needed_def)
      then show ?thesis using stays[OF cap(2) own k] cap(3) Notification by auto
    next
      case Control
      then have k: "(cn, place bits p) \<in> ?N" by (auto simp: needed_def)
      then show ?thesis using stays[OF cap(2) own k] cap(3) C Control by auto
    next
      case Frame
      then have "frame_cap cap" using cap(3) by (auto simp: frame_cap_def same_frame_def)
      moreover from this have "\<not> channel_cap cap" "\<not> reply_cap cap" by (auto simp: reply_cap_def frame_cap_def same_frame_def)
      moreover from this have "(cn, place bits p) \<notin> M" using changing_holds_channel[OF planned M] cap(2) by fastforce
      ultimately have "\<exists>c. caps_of_state s (cn, place bits p) = Some c \<and> frame_cap c"
        using own[of "place bits p"] cap(2) unfolding may_become_def by (auto dest: frame_kinds)
      then show ?thesis using Frame by (auto simp: frame_cap_def same_frame_def)
    next
      case AddressSpace
      then show ?thesis using none[OF _ own[of "place bits p"]] cap(2) by auto
    next
      case Spare
      then have "channel_cap cap" using cap(3) by auto
      from channel[OF cap(2) this own] obtain c where c: "caps_of_state s (cn, place bits p) = Some c" "c = cap \<or> given_cap aag ?C c" by blast
      from c(2) have "fits aag U ?C' s Spare c" using cap(3) C Spare by (cases c) auto
      then show ?thesis unfolding Spare using c(1) by (intro exI[of _ c] conjI)
    next
      case Unused
      then have empty: "cap = NullCap" using cap(3) by simp
      have "(cn, place bits p) \<notin> M"
      proof
        assume "(cn, place bits p) \<in> M"
        from M[OF this] consider p' where "use p' = Spare" "place bits p = place bits p'"
          | "cn \<in> domain_cnodes use cn bits st"
          unfolding changing_slot_def domain_cnodes_def by blast
        then show False
        proof cases
          case 1
          then have "p' < 2 ^ bits" using fits[of p'] by simp
          from place_inj[OF cap(1) this bits(2) 1(2)] show False using 1(1) Unused by simp
        qed (use domains cn in blast)
      qed
      then have "caps_of_state s (cn, place bits p) = Some NullCap"
        using own[of "place bits p"] cap(2) unfolding may_become_def empty by (auto simp: frame_cap_def same_frame_def)
      then show ?thesis unfolding Unused by simp
    qed (use used in simp)
    then show ?thesis unfolding slot_fits_def using cap(1) by blast
  qed
  have me: "caps_of_state s (mt, tcb_cnode_index 0) = Some (own_cspace cn bits)"
    by (rule same[OF table slots]) (use mt(2) in \<open>simp_all add: watched_def own_cspace_def reply_cap_def frame_cap_def same_frame_def\<close>)
  have "slots_planned aag U ?C' use cn bits mt s"
    unfolding slots_planned_def
    using q holds me thread node by (auto simp: own_cspace_def)
  moreover have one: "one_thread aag u s" if "one_thread aag u st" "u \<notin> U \<or> u \<in> ?abs ` domain_cnodes use cn bits st" for u
    using that threads unfolding one_thread_def by metis
  moreover have "only_channels aag ?C' (?abs x) s" if x: "x \<in> domain_cnodes use cn bits st" for x
    unfolding only_channels_def
  proof (intro allI impI, elim conjE)
    fix q i c assume q: "?abs q = ?abs x" "\<not> tcb_at q s" "caps_of_state s (q, i) = Some c"
    have mine: "?abs q \<in> ?abs ` domain_cnodes use cn bits st" unfolding q(1) using x by blast
    then have t: "\<not> tcb_at q st" using threads q(2) by blast
    then have b: "may_become aag ?C M ?N (q, i) (caps_of_state st (q, i)) (Some c)"
      using slots[of q i] mine q(3) by (simp add: watched_def)
    have old: "plain_cap aag ?C c'" if "caps_of_state st (q, i) = Some c'" for c'
      using domains[OF x] q(1) t that unfolding only_channels_def by blast
    have "plain_cap aag ?C c"
      using b old unfolding may_become_def by (elim disjE exE conjE; force simp: frame_cap_def same_frame_def elim: given_cap.elims)
    then show "plain_cap aag ?C' c" using C by (rule plain_mono)
  qed
  moreover have "taken aag U use cn bits s \<subseteq> ?S" unfolding taken_def using threads by auto
  ultimately show ?thesis
    unfolding on_plan_def nodes using mt domains threads apart_subset[OF cdt] by blast
qed

lemma kept_start:
  assumes "on_plan aag U use cn bits mt st" "view s = view st"
  shows "kept aag C {slot. changing_slot use cn bits st slot} (needed use cn bits) (taken aag U use cn bits st) st s"
proof -
  have "{slot. changing_slot use cn bits st slot} \<subseteq> taken aag U use cn bits st"
    using assms(1) unfolding on_plan_def changing_slot_def taken_def domain_cnodes_def by fastforce
  moreover have "(t, i) \<in> taken aag U use cn bits st" if "tcb_at t st" for t i using that by (simp add: taken_def)
  ultimately show ?thesis
    using assms(1) unfolding assms(2) unfolding kept_view_def view_def on_plan_def by (auto simp: may_become_def)
qed

lemma kept_on_plan:
  assumes "on_plan aag U use cn bits mt st" "invs st" "channels aag U st \<subseteq> channels aag U s"
    and kept: "kept aag (channels aag U st) {slot. changing_slot use cn bits st slot} (needed use cn bits) (taken aag U use cn bits st) st s"
  shows "on_plan aag U use cn bits mt s"
proof (rule plan_preserved[OF assms(1-3)])
  have T: "(\<lambda>p. tcb_at p s) = (\<lambda>p. tcb_at p st)" using kept unfolding kept_view_def view_def by simp
  show "tcb_at q s = tcb_at q st" for q using fun_cong[OF T, of q] .
qed (use kept in \<open>auto simp: kept_view_def view_def\<close>)

section \<open>Entries of the other untrusted parties\<close>

text \<open>The integrity theorem says that they leave alone what belongs to others.\<close>

fun object_kept :: "'a set \<Rightarrow> 'a PAS \<Rightarrow> kernel_object option \<Rightarrow> kernel_object option \<Rightarrow> bool" where
  "object_kept subjects aag (Some (CNode n c)) ko = (\<exists>c'. ko = Some (CNode n c') \<and> cnode_integrity subjects aag c c')"
| "object_kept subjects aag (Some (TCB t)) ko = (\<exists>t'. ko = Some (TCB t')
     \<and> reply_cap_deletion_integrity subjects aag (tcb_ctable t) (tcb_ctable t'))"
| "object_kept subjects aag _ ko = ((\<forall>n c. ko \<noteq> Some (CNode n c)) \<and> (\<forall>t. ko \<noteq> Some (TCB t)))"

lemma object_kept_refl: "object_kept subjects aag ko ko"
  by (cases "(subjects, aag, ko, ko)" rule: object_kept.cases)
     (simp_all add: cnode_integrity_def reply_cap_deletion_integrity_def)

lemma object_kept_step:
  assumes "integrity_obj_atomic aag activate subjects l ko ko'" "l \<notin> subjects"
  shows "object_kept subjects aag ko ko'"
  using assms by (cases rule: integrity_obj_atomic.cases) (auto simp: reply_cap_deletion_integrity_def)

lemma object_kept_trans:
  "object_kept subjects aag a b \<Longrightarrow> object_kept subjects aag b c \<Longrightarrow> object_kept subjects aag a c"
  by (cases "(subjects, aag, a, b)" rule: object_kept.cases)
     (auto intro: cnode_integrity_trans simp: reply_cap_deletion_integrity_def
       split: option.splits kernel_object.splits elim!: object_kept.elims(2))

lemma objects_kept:
  assumes "integrity aag X st s" "\<not> is_subject aag q"
  shows "object_kept {pasSubject aag} aag (kheap st q) (kheap s q)"
proof -
  have "integrity_obj aag (pasMayActivate aag) {pasSubject aag} (pasObjectAbs aag q) (kheap st q) (kheap s q)"
    using assms(1) unfolding integrity_subjects_def by blast
  then show ?thesis unfolding integrity_obj_def
    by (induction rule: rtranclp_induct) (use assms(2) in \<open>auto intro: object_kept_refl object_kept_trans dest: object_kept_step\<close>)
qed

lemma object_kept_threads: "object_kept subjects aag (kheap st q) (kheap s q) \<Longrightarrow> tcb_at q s = tcb_at q st"
  by (cases "(subjects, aag, kheap st q, kheap s q)" rule: object_kept.cases) (auto simp: obj_at_def is_tcb)

lemma object_kept_caps:
  fixes st s :: det_state
  assumes "object_kept subjects aag' (kheap st q) (kheap s q)" "watched (\<lambda>p. tcb_at p st) (q, i)" "valid_objs st" "valid_objs s"
  shows "may_become aag C M N (q, i) (caps_of_state st (q, i)) (caps_of_state s (q, i))"
proof -
  have formed: "well_formed_cnode_n n c" if "kheap t q = Some (CNode n c)" "valid_objs t" for t :: det_state and n c
    by (rule valid_objsE[OF that(2,1)]) (simp add: valid_obj_def valid_cs_def valid_cs_size_def)
  have cnode: "caps_of_state t (q, i) = c i" if "kheap t q = Some (CNode n c)" "valid_objs t" for t :: det_state and n c
    using that(1) formed[OF that] by (cases "c i") (auto simp: caps_of_state_cte_wp_at cte_wp_at_cases)
  have no_cap: "caps_of_state t (q, i) = None"
    if "\<And>n c. kheap t q \<noteq> Some (CNode n c)" "\<And>x. kheap t q \<noteq> Some (TCB x)" for t :: det_state
    using that by (auto simp: caps_of_state_cte_wp_at cte_wp_at_cases)
  consider n c where "kheap st q = Some (CNode n c)" | t where "kheap st q = Some (TCB t)"
    | "\<And>n c. kheap st q \<noteq> Some (CNode n c)" "\<And>x. kheap st q \<noteq> Some (TCB x)" by blast
  then show ?thesis
  proof cases
    case (1 n c)
    then obtain c' where k: "kheap s q = Some (CNode n c')" "cnode_integrity subjects aag' c c'"
      using assms(1) by auto
    show ?thesis unfolding cnode[OF 1 assms(3)] cnode[OF k(1) assms(4)]
      using k(2)[unfolded cnode_integrity_def, THEN spec, of i]
      by (auto simp: may_become_def reply_cap_deletion_integrity_def reply_cap_def)
  next
    case (2 t)
    then obtain t' where k: "kheap s q = Some (TCB t')"
        "reply_cap_deletion_integrity subjects aag' (tcb_ctable t) (tcb_ctable t')"
      using assms(1) by auto
    have i: "i = tcb_cnode_index 0" using assms(2) 2 by (auto simp: watched_def obj_at_def is_tcb)
    have "caps_of_state r (q, i) = Some (tcb_ctable x)" if "kheap r q = Some (TCB x)" for r :: det_state and x
      using that unfolding i by (auto simp: caps_of_state_cte_wp_at cte_wp_at_cases)
    note caps = this[OF 2] this[OF k(1)]
    show ?thesis unfolding caps
      using k(2) by (auto simp: may_become_def reply_cap_deletion_integrity_def reply_cap_def)
  next
    case 3
    then have "\<And>n c. kheap s q \<noteq> Some (CNode n c)" "\<And>x. kheap s q \<noteq> Some (TCB x)"
      using assms(1) by (cases "(subjects, aag', kheap st q, kheap s q)" rule: object_kept.cases; auto)+
    then have "caps_of_state s (q, i) = None" by (intro no_cap)
    moreover have "caps_of_state st (q, i) = None" by (intro no_cap 3)
    ultimately show ?thesis by (simp add: may_become_def)
  qed
qed

lemma derivations_kept:
  assumes "integrity aag X st s" "apart N S (cdt st)"
    and "\<And>q i. is_subject aag q \<or> tcb_at q st \<Longrightarrow> (q, i) \<in> S"
  shows "apart N S (cdt s)"
proof (rule apart_changed[OF assms(2)])
  fix z assume "cdt s z \<noteq> cdt st z"
  then have "cdt_change_allowed aag {pasSubject aag} (cdt st) (tcb_states_of_state st) z"
    using assms(1) unfolding integrity_subjects_def integrity_cdt_def by (metis prod.inject)
  then obtain x where x: "(x, z) \<in> (cdt_parent_rel (cdt st))\<^sup>*"
      "cdt_direct_change_allowed aag {pasSubject aag} (tcb_states_of_state st) x"
    unfolding cdt_change_allowed_def by blast
  from x(2) have "is_subject aag (fst x) \<or> tcb_at (fst x) st"
    by (cases rule: cdt_direct_change_allowed.cases) (auto simp: tcb_states_of_state_def tcb_at_def split: option.splits)
  then show "\<exists>x \<in> S. (x, z) \<in> (cdt_parent_rel (cdt st))\<^sup>*" using x(1) assms(3)[of "fst x" "snd x"] by auto
qed

lemma integrity_on_plan:
  assumes plan: "on_plan aag U use cn bits mt st" and inv: "invs st" "invs s"
    and C: "channels aag U st \<subseteq> channels aag U s"
    and int: "integrity (for_state (running aag u) st) X st s"
    and u: "u \<in> U" "u \<notin> pasObjectAbs aag ` domain_cnodes use cn bits st"
  shows "on_plan aag U use cn bits mt s"
proof (rule plan_preserved[OF plan inv(1) C, where M="{}"])
  fix q assume "pasObjectAbs aag q \<notin> U \<or> pasObjectAbs aag q \<in> pasObjectAbs aag ` domain_cnodes use cn bits st"
  then have "\<not> is_subject (for_state (running aag u) st) q" using u by auto
  note k = objects_kept[OF int this]
  show "tcb_at q s = tcb_at q st" by (rule object_kept_threads[OF k])
  show "may_become aag (channels aag U st) {} (needed use cn bits) (q, i) (caps_of_state st (q, i)) (caps_of_state s (q, i))"
    if "watched (\<lambda>p. tcb_at p st) (q, i)" for i
    by (rule object_kept_caps[OF k that]) (use inv in \<open>auto simp: invs_valid_objs\<close>)
next
  show "apart (needed use cn bits) (taken aag U use cn bits st) (cdt s)"
    by (rule derivations_kept[OF int]) (use plan u(1) in \<open>auto simp: on_plan_def taken_def\<close>)
qed simp

section \<open>Each kernel entry keeps the plan\<close>

lemma channels_grow:
  assumes "authority aag s \<subseteq> state_policy (running aag u) st" "u \<in> U"
  shows "channels aag U st \<subseteq> channels aag U s"
proof
  fix c assume c: "c \<in> channels aag U st"
  have "(c, Types.Grant, c) \<notin> authority aag s"
  proof
    assume "(c, Types.Grant, c) \<in> authority aag s"
    then have "(c, copied Types.Grant, c) \<in> policy (held_by_parties (running aag u) st) (range (pasIRQAbs (running aag u))) (pasSubject (running aag u))"
      using assms(1) by (auto simp: state_policy_def in_from_copy)
    from policy_adds_little[OF this] have "(c, copied Types.Grant, c) \<in> held_by_parties (running aag u) st \<or> c = u" by auto
    then have "(c, Types.Grant, c) \<in> authority aag st" using c assms(2)
      unfolding in_held_by_parties authority_running channels_def by blast
    then show False using c by (simp add: channels_def)
  qed
  then show "c \<in> channels aag U s" using c by (simp add: channels_def)
qed

lemma channels_stay:
  "authority aag s \<subseteq> harmless U (channels aag U st) \<Longrightarrow> channels aag U st \<subseteq> channels aag U s"
  unfolding channels_def by (auto dest!: subsetD)

lemma may_run_limits:
  assumes "may_run aag U s" "u \<in> U"
  shows "pas_refined (limits aag U (channels aag U s) {} u) s"
proof -
  have "U \<inter> channels aag U s = {}" by (auto simp: channels_def)
  then show ?thesis using assms rules_harmless[OF assms(2)] by (simp add: may_run_def limits_refined)
qed

lemma view_on_plan:
  assumes "on_plan aag U use cn bits mt st" "invs st" "view s = view st" "channels aag U st \<subseteq> channels aag U s"
  shows "on_plan aag U use cn bits mt s"
  by (rule kept_on_plan[OF assms(1,2,4) kept_start[OF assms(1,3)]])

lemma idle_no_vcpu:
  assumes "invs s" "valid_cur_hyp s" "ct_idle s"
  shows "no_vcpu_active (arch_state s)"
proof -
  have idle: "valid_idle s" "only_idle s" using assms(1) by (auto simp: invs_def valid_state_def)
  then have t: "cur_thread s = idle_thread s" using assms(3) unfolding only_idle_def ct_in_state_def by blast
  have "AARCH64.active_cur_vcpu_of s = None"
    using assms(2) idle(1) unfolding AARCH64.valid_cur_hyp_def AARCH64.valid_cur_vcpu_def valid_idle_def t
    by (auto simp: pred_tcb_at_def obj_at_def AARCH64.valid_arch_idle_def)
  then show ?thesis unfolding no_vcpu_active_def AARCH64.active_cur_vcpu_of_def by (auto split: option.splits)
qed

context
  fixes aag :: "'a PAS" and U :: "'a set" and use :: "cptr \<Rightarrow> slot_use" and cn :: obj_ref and bits :: nat
    and mt :: obj_ref and st :: det_state and ev :: event and r s and u
  assumes u: "u \<in> U" and run: "may_run aag U st" and plan: "on_plan aag U use cn bits mt st"
    and step: "(r, s) \<in> fst (call_kernel ev st)" and running: "ev \<noteq> event.Interrupt \<longrightarrow> ct_running st"
begin

abbreviation (input) "refilled \<equiv> {slot. changing_slot use cn bits st slot}"
abbreviation (input) "stays \<equiv> kept aag (channels aag U st) refilled (needed use cn bits) (taken aag U use cn bits st) st"

lemma facts:
  "einvs st" "invs st" "schact_is_rct st" "ev \<noteq> event.Interrupt \<longrightarrow> ct_active st" "stays st"
  "pas_refined (limits aag U (channels aag U st) {} u) st"
  using run running kept_start[OF plan refl] may_run_limits[OF run u] by (auto simp: may_run_def active_from_running)

text \<open>
  The next lemmas hold for any sets \<open>M\<close>, \<open>N\<close> and \<open>S\<close> that fit the state, and not only for those of
  \<open>stays\<close>.
\<close>

lemma quiet_keeps:
  assumes "kept aag C M N S st st" "ev = event.Interrupt" "no_vcpu_active (arch_state st)"
  shows "kept aag C M N S st s"
proof (rule call_kept[OF _ facts(2,4) step])
  show "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. kept aag C M N S st\<rbrace>, \<lbrace>\<lambda>_ s. kept aag C M N S st s \<and> no_vcpu_active (arch_state s)\<rbrace>"
    unfolding assms(2) by simp (rule hoare_weaken_pre, rule interrupt_kept, use facts(2) assms(1,3) in simp)
qed

lemmas quiet_entry = quiet_keeps[OF facts(5)]

lemma domain_keeps:
  assumes start: "kept aag (channels aag U st) M N S st st"
    and x: "x \<in> domain_cnodes use cn bits st" and t: "ct_running st" "pasObjectAbs aag (cur_thread st) = pasObjectAbs aag x"
  shows "kept aag (channels aag U st) M N S st s"
proof (rule call_kept[OF _ facts(2,4) step])
  let ?C = "channels aag U st" and ?t = "cur_thread st"
  have rules: "authority aag st \<subseteq> harmless U ?C" using rules_harmless[OF u] run by (auto simp: may_run_def)
  have d: "pasObjectAbs aag x \<in> U" "only_channels aag ?C (pasObjectAbs aag x) st" "one_thread aag (pasObjectAbs aag x) st"
    using plan x unfolding on_plan_def by blast+
  have tcb: "tcb_at ?t st" using facts(2) by (simp add: tcb_at_invs)
  have plain: "plain_thread aag ?C ?t (view st)"
    unfolding plain_thread_def view_def prod.case
  proof (intro allI impI, elim conjE)
    fix q b g i c assume c: "caps_of_state st (?t, tcb_cnode_index 0) = Some (CNodeCap q b g)" "caps_of_state st (q, i) = Some c"
    have "(pasObjectAbs aag ?t, Types.Control, pasObjectAbs aag q) \<in> authority aag st"
      by (rule held[OF c(1)]) (auto simp: cap_auth_conferred_def)
    then have "pasObjectAbs aag q = pasObjectAbs aag x" using rules t(2) d(1) by fastforce
    then show "plain_cap aag ?C c" using d(2) c(2) cnode_not_thread[OF facts(2) c(1)] unfolding only_channels_def by blast
  qed
  have "alone aag st" using d(3) tcb t(2) unfolding alone_def one_thread_def by metis
  then have answer: "may_answer st" if "ct_active st" using answer_allowed[OF rules _ facts(2) that] by blast
  show "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. kept aag ?C M N S st\<rbrace>, \<lbrace>\<lambda>_ s. kept aag ?C M N S st s \<and> no_vcpu_active (arch_state s)\<rbrace>"
    by (rule hoare_strengthen_postE[OF plain_event_kept[OF start facts(1,4,3,6) plain answer]]; simp)
qed

lemmas domain_entry = domain_keeps[OF facts(5)]

lemma after_untrusted:
  assumes "enters aag u ev st"
  shows "invs s" "channels aag U st \<subseteq> channels aag U s" "integrity (for_state (running aag u) st) {} st s"
proof -
  show "invs s" using kernel_entry_keeps_rules[OF u run assms step] by (simp add: may_run_def)
  show "channels aag U st \<subseteq> channels aag U s"
    by (rule channels_grow[OF refined_authority[OF entry_refined[OF u run assms step]] u])
  show "integrity (for_state (running aag u) st) {} st s"
    using use_valid[OF step kernel_entry_integrity] may_run_may_enter[OF run u assms] by blast
qed

lemma untrusted_entry_on_plan:
  assumes "enters aag u ev st"
  shows "on_plan aag U use cn bits mt s"
proof (cases "ct_running st")
  case False
  then have "ct_idle st" "ev = event.Interrupt" using run running by (auto simp: may_run_def)
  have "no_vcpu_active (arch_state st)"
    by (rule idle_no_vcpu[OF facts(2) _ \<open>ct_idle st\<close>]) (use run in \<open>simp add: may_run_def\<close>)
  from quiet_entry[OF \<open>ev = event.Interrupt\<close> this] have "stays s" .
  then show ?thesis by (rule kept_on_plan[OF plan facts(2) after_untrusted(2)[OF assms]])
next
  case True
  then have t: "pasObjectAbs aag (cur_thread st) = u" using assms by (simp add: enters_def)
  show ?thesis
  proof (cases "u \<in> pasObjectAbs aag ` domain_cnodes use cn bits st")
    case True
    then obtain x where "x \<in> domain_cnodes use cn bits st" "pasObjectAbs aag (cur_thread st) = pasObjectAbs aag x" using t by auto
    from domain_entry[OF this(1) \<open>ct_running st\<close> this(2)] show ?thesis
      by (rule kept_on_plan[OF plan facts(2) after_untrusted(2)[OF assms]])
  next
    case False
    show ?thesis by (rule integrity_on_plan[OF plan facts(2) after_untrusted[OF assms] u False])
  qed
qed

lemma plan_follows:
  assumes "cur_thread st = mt"
  shows "follows_plan aag U (channels aag U st) use cn bits st" "alone aag st"
  using plan assms unfolding on_plan_def alone_def one_thread_def by metis+

lemma planned_keeps:
  assumes start: "kept aag (channels aag U st) M N S st st"
    and ct: "ct_running st \<Longrightarrow> cur_thread st = mt" and vcpu: "no_vcpu_active (arch_state st)"
    and ev: "ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c st)"
    and M: "\<And>c i slot. ev = call_event c \<Longrightarrow> listed use c \<Longrightarrow> carries c st \<Longrightarrow> has_message c \<Longrightarrow> c \<noteq> Yield \<Longrightarrow> asks st i
      \<Longrightarrow> planned_request aag U (channels aag U st) use cn bits i st \<Longrightarrow> request_slot i = Some slot
      \<Longrightarrow> slot \<in> M \<and> slot \<in> S \<and> slot \<notin> N"
  shows "may_do aag U (channels aag U st) ev st \<and> kept aag (channels aag U st) M N S st s"
proof (cases "ev = event.Interrupt")
  case True
  then show ?thesis using quiet_keeps[OF start] vcpu by simp
next
  case False
  let ?C = "channels aag U st" and ?good = "kept aag (channels aag U st) M N S st"
  obtain c where c: "ev = call_event c" "listed use c" "carries c st" using False ev by blast
  have r: "ct_running st" using False running by simp
  note follows = plan_follows[OF ct[OF r]]
  have may: "may_do aag U ?C (call_event c) st"
    by (rule listed_call_allowed[OF _ run r follows(2,1) c(2,3)]) (use u in blast)
  have active: "ct_active st" by (rule active_from_running[OF r])
  have request: "planned_request aag U ?C use cn bits i st" if "has_message c" "c \<noteq> Yield" "asks st i" for i
    by (rule listed_request_planned(2)[OF follows(1) c(2,3) that(1,2) _ that(3)]) (simp add: facts(2) tcb_at_invs)
  have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. ?good\<rbrace>, \<lbrace>\<lambda>_. ?good\<rbrace>"
    unfolding c(1)
    by (rule listed_event_kept[OF start facts(1) active facts(3,6) may, where use=use and cn=cn and bits=bits])
       (use request M[OF c] in blast)+
  moreover have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. pas_refined (limits aag U ?C {} u)\<rbrace>,
      \<lbrace>\<lambda>_ s. pas_refined (limits aag U ?C {} u) s \<and> no_vcpu_active (arch_state s)\<rbrace>"
    by (rule event_keeps_limits[OF u _ nothing_twice facts(6,1,4,3) vcpu])
       (use may c(1) in \<open>auto simp: channels_def\<close>)
  ultimately have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. ?good\<rbrace>, \<lbrace>\<lambda>_ s. ?good s \<and> no_vcpu_active (arch_state s)\<rbrace>"
    by (rule hoare_strengthen_postE[OF both_outcomes]) auto
  from call_kept[OF this facts(2,4) step] show ?thesis using may c(1) by simp
qed

lemma requests_refill:
  "planned_request aag U C use cn bits i st \<Longrightarrow> request_slot i = Some slot \<Longrightarrow> changing_slot use cn bits st slot"
  unfolding planned_request_def request_slot_def by (auto split: invocation.splits cnode_invocation.splits)

lemma planned_entry_on_plan:
  assumes ct: "ct_running st \<Longrightarrow> cur_thread st = mt" and vcpu: "no_vcpu_active (arch_state st)"
    and ev: "ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c st)"
  shows "on_plan aag U use cn bits mt s" "may_run aag U s" "stays s"
proof -
  let ?C = "channels aag U st"
  have may: "may_do aag U ?C ev st \<and> stays s"
  proof (rule planned_keeps[OF facts(5) ct vcpu ev])
    fix i slot assume "planned_request aag U ?C use cn bits i st" "request_slot i = Some slot"
    then have "changing_slot use cn bits st slot" by (rule requests_refill)
    moreover from this have "slot \<in> taken aag U use cn bits st" using facts(5) unfolding kept_view_def view_def by auto
    ultimately show "slot \<in> refilled \<and> slot \<in> taken aag U use cn bits st \<and> slot \<notin> needed use cn bits"
      using plan apart_disjoint unfolding on_plan_def by blast
  qed
  show "stays s" using may by blast
  show "may_run aag U s"
    by (rule monitor_entry_keeps_rules[OF _ run running vcpu conjunct1[OF may] step]) (use u in blast)
  have "U \<inter> ?C = {}" by (auto simp: channels_def)
  from entry_keeps_limits[OF u this nothing_twice facts(6,1,4,3) vcpu conjunct1[OF may] nothing_requested step]
  have "authority aag s \<subseteq> harmless U ?C"
    unfolding limits_refined[OF u \<open>U \<inter> ?C = {}\<close> nothing_twice] by auto
  from kept_on_plan[OF plan facts(2) channels_stay[OF this] conjunct2[OF may]] show "on_plan aag U use cn bits mt s" .
qed

end

section \<open>Whole runs\<close>

text \<open>
  \<open>planned_step\<close> is a step of the monitor in which every entry into the kernel is an interrupt or
  a call on the list. Unlike \<open>listed_step\<close>, it says nothing about the monitor's slots.
\<close>

definition planned_step :: "'a PAS \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref
    \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "planned_step aag use mt = {(((tc, s), m, e), g'). (\<exists>uop. (((tc, s), m, e), g') \<in> Step (ADT_A uop) ())
     \<and> (ct_running s \<longrightarrow> cur_thread s = mt)
     \<and> (\<forall>ev r s1. m = KernelMode \<and> e = Some ev \<and> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)
          \<longrightarrow> no_vcpu_active (arch_state s1)
            \<and> (ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1)))}"

lemma step_shape [consumes 2, case_names enter machine]:
  assumes step: "(((tc, s), m, e), ((tc', s'), m', e')) \<in> Step (ADT_A uop) ()" and go: "may_go_on aag U ((tc, s), m, e)"
  obtains (enter) ev r1 s1 r where "m = KernelMode" "e = Some ev" "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s"
      "(r1, s1) \<in> fst (save_registers tc (cur_thread s) s)" "(r, s') \<in> fst (call_kernel ev s1)"
  | (machine) "only_machine s s'" "(\<exists>r. ct_running s \<and> (r, s') \<in> fst (do_user_op uop tc s)) \<or> (\<exists>r. (r, s') \<in> fst (check_active_irq s))"
proof (cases m)
  case KernelMode
  then obtain ev where ev: "e = Some ev" "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s" using go by auto
  with KernelMode step have "(tc', s') \<in> fst (kernel_entry ev tc s)"
    by (auto simp: ADT_A_def global_automaton_def kernel_call_A_def)
  from entry_split[OF this] show ?thesis using enter[OF KernelMode ev] by blast
next
  case UserMode
  then have "e = None" "ct_running s" using go by auto
  with UserMode step consider r where "(r, s') \<in> fst (do_user_op uop tc s)" | r where "(r, s') \<in> fst (check_active_irq s)"
    by (auto simp: ADT_A_def global_automaton_def do_user_op_A_def monad_to_transition_def check_active_irq_A_def)
  then show ?thesis
  proof cases
    case 1
    have "only_machine s s'" by (rule use_valid[OF 1 program_only_machine]) (rule only_machine_refl)
    then show ?thesis using machine 1 \<open>ct_running s\<close> by blast
  next
    case 2
    have "only_machine s s'" by (rule use_valid[OF 2 irq_only_machine]) (rule only_machine_refl)
    then show ?thesis using machine 2 by blast
  qed
next
  case IdleMode
  then have "e = None" using go by auto
  with IdleMode step obtain r where r: "(r, s') \<in> fst (check_active_irq s)"
    by (auto simp: ADT_A_def global_automaton_def check_active_irq_A_def)
  have "only_machine s s'" by (rule use_valid[OF r irq_only_machine]) (rule only_machine_refl)
  then show ?thesis using machine r by blast
qed

lemma machine_on_plan:
  assumes "on_plan aag U use cn bits mt s" "invs s" "only_machine s s'"
  shows "on_plan aag U use cn bits mt s'"
proof -
  obtain m where s: "s' = s\<lparr>machine_state := m\<rparr>" using assms(3) unfolding only_machine_def by blast
  have "authority aag s' = authority aag s" by (simp add: s authority_def state_objs_to_policy_def)
  then have "channels aag U s \<subseteq> channels aag U s'" by (simp add: channels_def)
  moreover have "view s' = view s" unfolding s by (rule view_simps)
  ultimately show ?thesis by (intro view_on_plan[OF assms(1,2)])
qed

lemma saved_on_plan:
  assumes "on_plan aag U use cn bits mt s" "may_run aag U s" "u \<in> U"
    and step: "(r, s1) \<in> fst (save_registers tc (cur_thread s) s)"
  shows "on_plan aag U use cn bits mt s1"
proof (rule view_on_plan[OF assms(1)])
  show "invs s" using assms(2) by (simp add: may_run_def)
  have "save_registers tc (cur_thread s) \<lbrace>\<lambda>s'. view s' = view s\<rbrace>" by (rule thread_set_view) (simp add: ran_tcb_cap_cases)
  from use_valid[OF step this refl] show "view s1 = view s" .
  have "pas_refined (for_state (running aag u) s) s1"
    by (rule use_valid[OF step save_registers_refined may_run_refined[OF assms(2,3)]])
  then show "channels aag U s \<subseteq> channels aag U s1" by (rule channels_grow[OF refined_authority assms(3)])
qed

lemma untrusted_step_on_plan:
  assumes "(g, g') \<in> untrusted_step aag U" "may_go_on aag U g" "on_plan aag U use cn bits mt (snd (fst g))"
  shows "on_plan aag U use cn bits mt (snd (fst g'))"
proof -
  obtain tc s m e tc' s' m' e' where g: "g = ((tc, s), m, e)" "g' = ((tc', s'), m', e')" by (metis prod.exhaust)
  have ok: "may_run aag U s" and plan: "on_plan aag U use cn bits mt s" using assms(2,3) g by simp_all
  then have inv: "invs s" by (simp add: may_run_def)
  from assms(1,2)[unfolded g] show ?thesis
  proof (cases rule: step_cases)
    case (enter u ev s1 r r1)
    have "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s1" using enter(5) by (simp add: enters_def)
    from untrusted_entry_on_plan[OF enter(1,4) saved_on_plan[OF plan ok enter(1,2)] enter(3) this enter(5)]
    show ?thesis by (simp add: g)
  next
    case (compute u uop r)
    have "only_machine s s'" by (rule use_valid[OF compute(4) program_only_machine]) (rule only_machine_refl)
    from machine_on_plan[OF plan inv this] show ?thesis by (simp add: g)
  next
    case (interrupt r)
    have "only_machine s s'" by (rule use_valid[OF interrupt(1) irq_only_machine]) (rule only_machine_refl)
    from machine_on_plan[OF plan inv this] show ?thesis by (simp add: g)
  qed
qed

text \<open>So \<open>listed_step\<close> needs no assumption about the slots, and the plan holds after the step.\<close>

lemma planned_step_listed:
  assumes step: "(g, g') \<in> planned_step aag use mt" and go: "may_go_on aag U g"
    and plan: "on_plan aag U use cn bits mt (snd (fst g))" and some: "U \<noteq> {}"
  shows "(g, g') \<in> listed_step aag U use cn bits" and "on_plan aag U use cn bits mt (snd (fst g'))"
proof -
  obtain tc s m e tc' s' m' e' where g: "g = ((tc, s), m, e)" "g' = ((tc', s'), m', e')" by (metis prod.exhaust)
  obtain u where u: "u \<in> U" using some by blast
  have ok: "may_run aag U s" and plan': "on_plan aag U use cn bits mt s" using go plan g by simp_all
  then have inv: "invs s" by (simp add: may_run_def)
  obtain uop where uop: "(((tc, s), m, e), ((tc', s'), m', e')) \<in> Step (ADT_A uop) ()"
    and mt: "ct_running s \<Longrightarrow> cur_thread s = mt"
    and entry: "\<And>ev r s1. m = KernelMode \<Longrightarrow> e = Some ev \<Longrightarrow> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)
          \<Longrightarrow> no_vcpu_active (arch_state s1)
            \<and> (ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1))"
    using step unfolding planned_step_def g by auto
  have saved: "may_run aag U s1 \<and> cur_thread s1 = cur_thread s \<and> ct_running s1 = ct_running s \<and> on_plan aag U use cn bits mt s1"
    if "(r, s1) \<in> fst (save_registers tc (cur_thread s) s)" for r s1
    using saved_may_run[OF ok u that] saved_on_plan[OF plan' ok u that] by blast
  have "alone aag s1 \<and> follows_plan aag U (channels aag U s1) use cn bits s1"
    if s1: "(r, s1) \<in> fst (save_registers tc (cur_thread s) s)" and run: "ct_running s" for r s1
    using saved[OF s1] mt[OF run] unfolding on_plan_def alone_def one_thread_def by metis
  moreover have "ct_running s" if "m = KernelMode" "e = Some ev" "ev \<noteq> event.Interrupt" for ev using go that g by auto
  ultimately show "(g, g') \<in> listed_step aag U use cn bits"
    using uop entry unfolding listed_step_def g by (simp only: mem_Collect_eq prod.case) blast
  from uop go[unfolded g(1)] show "on_plan aag U use cn bits mt (snd (fst g'))"
  proof (cases rule: step_shape)
    case (enter ev r1 s1 r)
    note now = entry[OF enter(1,2,4)]
    have "on_plan aag U use cn bits mt s'"
      by (rule planned_entry_on_plan(1)[OF u _ _ enter(5)]) (use saved[OF enter(4)] enter(3) mt now in auto)
    then show ?thesis by (simp add: g)
  next
    case machine
    from machine_on_plan[OF plan' inv machine(1)] show ?thesis by (simp add: g)
  qed
qed

text \<open>
  The main result. If the slots fit the plan at the start, they fit it at the end, whatever the
  monitor and the untrusted parties did in between and in whatever order. The rules of the
  integrity theorem hold as well.
\<close>

theorem planned_run_keeps_plan:
  assumes "(g, g') \<in> (untrusted_step aag U \<union> planned_step aag use mt)\<^sup>*"
    and "may_go_on aag U g" "on_plan aag U use cn bits mt (snd (fst g))" "U \<noteq> {}"
  shows "may_go_on aag U g' \<and> on_plan aag U use cn bits mt (snd (fst g'))"
  using assms(1)
proof (induction rule: rtrancl_induct)
  case base
  show ?case using assms(2,3) by blast
next
  case (step g1 g2)
  then have go: "may_go_on aag U g1" and plan: "on_plan aag U use cn bits mt (snd (fst g1))" by blast+
  from step.hyps(2) show ?case
  proof
    assume s: "(g1, g2) \<in> untrusted_step aag U"
    from step_goes_on[OF s go] untrusted_step_on_plan[OF s go plan] show ?thesis ..
  next
    assume "(g1, g2) \<in> planned_step aag use mt"
    note l = planned_step_listed[OF this go plan assms(4)]
    from monitor_step_goes_on[OF listed_step_allowed[OF l(1) go assms(4)] go assms(4)] l(2) show ?thesis ..
  qed
qed

corollary planned_run_follows_plan:
  assumes "(g, g') \<in> (untrusted_step aag U \<union> planned_step aag use mt)\<^sup>*"
    and "may_go_on aag U g" "on_plan aag U use cn bits mt (snd (fst g))" "U \<noteq> {}"
    and "cur_thread (snd (fst g')) = mt"
  shows "follows_plan aag U (channels aag U (snd (fst g'))) use cn bits (snd (fst g')) \<and> alone aag (snd (fst g'))"
  using planned_run_keeps_plan[OF assms(1-4)] assms(5) unfolding on_plan_def alone_def one_thread_def by metis

section \<open>The conditions can hold\<close>

context Arch begin

text \<open>
  The conditions of \<open>planned_run_keeps_plan\<close> can hold together. In the example state the agent runs
  and the monitor waits. The monitor's CNode has a slot of each kind that the start-up plan has.
\<close>

definition example_use :: "cptr \<Rightarrow> slot_use" where
  "example_use p = (if p = 0 then Control else if p = 3 then Thread else if p = 4 then DomainCNode 1 2
     else if p = 5 then Spare else if p = 6 then Endpoint else if p = 7 then Notification
     else if p = 8 then Frame else if p = 9 then AddressSpace else if p = 10 then Unused else Other)"

lemma example_places:
  "place 4 0 = [False, False, False, False]" "place 4 1 = [False, False, False, True]"
  "place 4 2 = [False, False, True, False]" "place 4 3 = [False, False, True, True]"
  "place 4 4 = [False, True, False, False]" "place 4 5 = [False, True, False, True]"
  "place 4 6 = [False, True, True, False]" "place 4 7 = [False, True, True, True]"
  "place 4 8 = [True, False, False, False]" "place 4 9 = [True, False, False, True]"
  "place 4 10 = [True, False, True, False]"
  by (simp_all add: place_def to_bl_def bin_to_bl_def bin_to_bl_aux.simps)

lemma monitor_slots:
  "caps_of_state agent_at_work (monitor_cnode, [False, False, False, False]) = Some (EndpointCap endpoint 0 {AllowRead})"
  "caps_of_state agent_at_work (monitor_cnode, [False, False, False, True]) = Some (ThreadCap monitor_thread)"
  "caps_of_state agent_at_work (monitor_cnode, [False, False, True, False]) = Some monitor_table"
  "caps_of_state agent_at_work (monitor_cnode, [False, False, True, True]) = Some (ThreadCap agent_thread)"
  "caps_of_state agent_at_work (monitor_cnode, [False, True, False, False]) = Some (CNodeCap agent_cnode 2 [])"
  "caps_of_state agent_at_work (monitor_cnode, [False, True, False, True]) = Some NullCap"
  "caps_of_state agent_at_work (monitor_cnode, [False, True, True, False]) = Some (EndpointCap tool_endpoint 0 {AllowWrite, AllowGrantReply})"
  "caps_of_state agent_at_work (monitor_cnode, [False, True, True, True]) = Some (NotificationCap tool_notification 0 {AllowWrite})"
  "caps_of_state agent_at_work (monitor_cnode, [True, False, False, False]) = Some tool_page_cap"
  "caps_of_state agent_at_work (monitor_cnode, [True, False, False, True]) = Some root_cap"
  "caps_of_state agent_at_work (monitor_cnode, [True, False, True, False]) = Some NullCap"
  by (simp_all add: tables_of_caps monitor_caps_def empty_cnode_def)

lemma agent_slots:
  assumes "length i = 2"
  shows "\<exists>c. caps_of_state agent_at_work (agent_cnode, i) = Some c \<and> channel_cap c"
  using assms by (simp add: tables_of_caps agent_caps_def empty_cnode_def)

lemma every_thread: "tcb_at t agent_at_work \<Longrightarrow> t = agent_thread \<or> t = monitor_thread \<or> belongs_to t = Nobody"
  by (auto simp: obj_at_def is_tcb dest: old_belongs elim!: heap_cases objects_cases split: kernel_object.splits)

lemma endpoint_is_channel: "Channel \<in> channels example {Agent} agent_at_work" "Requests \<in> channels example {Agent} agent_at_work"
proof -
  have only: "p \<in> {endpoint, tool_endpoint, tool_notification}" if "belongs_to p = c" "c \<in> {Channel, Requests}" for p c
    using that by (simp add: belongs_to_def split: if_split_asm)
  have "(p, Types.Grant, q) \<notin> state_objs_to_policy agent_at_work" if p: "p \<in> {endpoint, tool_endpoint, tool_notification}" for p q
    unfolding state_objs_to_policy_def
  proof
    assume "(p, Types.Grant, q) \<in> state_bits_to_policy (caps_of_state agent_at_work)
      (thread_st_auth agent_at_work) (thread_bound_ntfns agent_at_work) (cdt agent_at_work)
      (state_vrefs agent_at_work) (state_hyp_refs_of agent_at_work)"
    then show False
    proof (cases rule: state_bits_to_policy.cases)
      case (sbta_caps ptr cap)
      then show ?thesis using every_cap[of ptr cap] p by auto
    next
      case sbta_ts
      then show ?thesis using p by (auto simp add: thread_st_auth_def tcb_states_of_state_def get_tcb_def)
    next
      case (sbta_vref x y)
      then show ?thesis using p by (auto simp: state_vrefs_def vspace_objs_of_Some aobjs_of_Some)
    qed simp_all
  qed
  then have a: "(c, Types.Grant, c) \<notin> auth_graph_map belongs_to (state_objs_to_policy agent_at_work)"
    if "c \<in> {Channel, Requests}" for c
    unfolding auth_graph_map_def using only[OF _ that] by blast
  have b: "(c, Types.Grant, c) \<notin> state_asids_to_policy example agent_at_work" if "c \<in> {Channel, Requests}" for c
    unfolding state_asids_to_policy_arch_def
    by (rule notI, erule state_asids_to_policy_aux.cases) (use that in \<open>auto split: if_split_asm\<close>)
  have d: "(c, Types.Grant, c) \<notin> state_irqs_to_policy example agent_at_work" if "c \<in> {Channel, Requests}" for c
    by (rule notI, erule state_irqs_to_policy_aux.cases) (use that in auto)
  show "Channel \<in> channels example {Agent} agent_at_work" "Requests \<in> channels example {Agent} agent_at_work"
    using a b d by (simp_all add: channels_def authority_def)
qed

theorem on_plan_witness:
  "on_plan example {Agent} example_use monitor_cnode 4 monitor_thread agent_at_work"
proof -
  let ?C = "channels example {Agent} agent_at_work"
  have fits: "slot_fits example {Agent} ?C monitor_cnode 4 agent_at_work p (example_use p)" if "example_use p \<noteq> Other" for p
  proof -
    have "p \<in> {0, 3, 4, 5, 6, 7, 8, 9, 10}" using that by (simp add: example_use_def split: if_split_asm)
    then show ?thesis
      using agent_slots endpoint_is_channel
      by (elim insertE emptyE)
         (simp_all add: tool_page_cap_def slot_fits_def example_use_def example_places monitor_slots cte_wp_at_caps_of_state place_def)
  qed
  have planned: "slots_planned example {Agent} ?C example_use monitor_cnode 4 monitor_thread agent_at_work"
    unfolding slots_planned_def using fits
    by (simp add: own_thread_def own_cnode_def example_places monitor_slots has_caps own_cspace_def monitor_table_def)
  have nodes: "domain_cnodes example_use monitor_cnode 4 agent_at_work = {agent_cnode}"
    by (auto simp: domain_cnodes_def example_use_def example_places monitor_slots split: if_split_asm
        intro!: exI[of _ "4 :: cptr"])
  have one: "one_thread example Monitor agent_at_work" "one_thread example Agent agent_at_work"
    unfolding one_thread_def by (auto dest!: every_thread)
  have only: "only_channels example ?C Agent agent_at_work"
    unfolding only_channels_def
    using endpoint_is_channel by (auto dest!: every_cap simp: kinds)
  have underived: "cdt_parent_rel Map.empty = {}" by (auto simp: cdt_parent_rel_def is_cdt_parent_def)
  have "apart (needed example_use monitor_cnode 4) (taken example {Agent} example_use monitor_cnode 4 agent_at_work) Map.empty"
    unfolding apart_def needed_def taken_def underived
    by (auto simp: example_use_def example_places obj_at_def is_tcb split: if_split_asm)
  then show ?thesis unfolding on_plan_def nodes using planned one only kinds(2) by simp
qed

theorem planned_run_witness:
  "may_go_on example {Agent} ((tc, agent_at_work), UserMode, None)
   \<and> on_plan example {Agent} example_use monitor_cnode 4 monitor_thread (snd (fst ((tc, agent_at_work), UserMode, None)))"
  using may_go_on_witness on_plan_witness by simp

end

text \<open>
  The same for steps in which the monitor enters the kernel through seL4's library. Of the call
  itself, \<open>library_step\<close> assumes only that it is on the list, and that the kernel starts from the
  registers and the memory that the library left.
\<close>

definition library_step :: "'a PAS \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> machine_word
    \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "library_step aag use mt ubuf = {(((tc, s), m, e), g'). (\<exists>uop. (((tc, s), m, e), g') \<in> Step (ADT_A uop) ())
     \<and> (ct_running s \<longrightarrow> cur_thread s = mt)
     \<and> (\<forall>ev r s1. m = KernelMode \<and> e = Some ev \<and> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)
          \<longrightarrow> no_vcpu_active (arch_state s1)
            \<and> (ev = event.Interrupt
               \<or> (\<exists>c entry. listed use c \<and> passes_on c ubuf entry \<and> delivered entry ubuf ev s1)))}"

lemma library_step_planned: "library_step aag use mt ubuf \<subseteq> planned_step aag use mt"
proof
  fix x assume step: "x \<in> library_step aag use mt ubuf"
  obtain tc s m e g' where x: "x = (((tc, s), m, e), g')" by (metis prod.exhaust)
  note st = step[unfolded library_step_def x mem_Collect_eq prod.case]
  show "x \<in> planned_step aag use mt" unfolding planned_step_def x mem_Collect_eq prod.case
  proof (intro conjI allI impI)
    show "\<exists>uop. (((tc, s), m, e), g') \<in> Step (ADT_A uop) ()" by (rule conjunct1[OF st])
    show "cur_thread s = mt" if "ct_running s" using conjunct1[OF conjunct2[OF st]] that by (rule mp)
    fix ev r s1
    assume now: "m = KernelMode \<and> e = Some ev \<and> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)"
    note entry = conjunct2[OF conjunct2[OF st], THEN spec, THEN spec, THEN spec, THEN mp, OF now]
    show "no_vcpu_active (arch_state s1)" by (rule conjunct1[OF entry])
    from conjunct2[OF entry]
    show "ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1)"
    proof (elim disjE exE conjE)
      fix c entry assume c: "listed use c" "passes_on c ubuf entry" "delivered entry ubuf ev s1"
      then show ?thesis using passed_on_call_carries[OF c(2,3)] by (intro disjI2 exI[of _ c] conjI)
    qed (rule disjI1)
  qed
qed

theorem library_run_keeps_plan:
  assumes run: "(g, g') \<in> (untrusted_step aag U \<union> library_step aag use mt ubuf)\<^sup>*"
    and start: "may_go_on aag U g" "on_plan aag U use cn bits mt (snd (fst g))" "U \<noteq> {}"
  shows "may_go_on aag U g' \<and> on_plan aag U use cn bits mt (snd (fst g'))"
proof (rule planned_run_keeps_plan[OF _ start])
  show "(g, g') \<in> (untrusted_step aag U \<union> planned_step aag use mt)\<^sup>*"
    using run by (rule rtrancl_mono[THEN subsetD, rotated]) (use library_step_planned in blast)
qed

end
