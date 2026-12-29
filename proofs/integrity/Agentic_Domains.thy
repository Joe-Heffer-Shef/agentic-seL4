(*
 * What seL4 lets a domain do between two requests to the monitor.
 *
 * Agentic_C_Outside.thy in proofs/refinement says what agents and tool servers can do, and the
 * theorems about the C monitor rest on it (c_slot, dom_does and c_silent). This theory proves
 * the parts of it that are about seL4, of seL4's abstract specification: which messages a domain
 * can send and take, with which badge, that it gains no capability, what it can read, that an
 * interrupt changes nothing, and that only the supervisor can send to the monitor. For issue 121.
 *)

theory Agentic_Domains
  imports Agentic_Grants
begin

section \<open>Messages and who waits for them\<close>

definition endpoints :: "det_state \<Rightarrow> obj_ref \<Rightarrow> endpoint option" where
  "endpoints s p = (case kheap s p of Some (kernel_object.Endpoint e) \<Rightarrow> Some e | _ \<Rightarrow> None)"

definition badges :: "det_state \<Rightarrow> obj_ref \<Rightarrow> machine_word option" where
  "badges s t = map_option (\<lambda>r. r AARCH64_A.badge_register) (registers_in t s)"

type_synonym mail = "(obj_ref \<Rightarrow> thread_state option) \<times> (obj_ref \<Rightarrow> endpoint option) \<times> (obj_ref \<Rightarrow> machine_word option)"

definition mail :: "det_state \<Rightarrow> mail" where
  "mail s = (states s, endpoints s, badges s)"

lemma badges_lift:
  assumes "\<And>P t. f \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  shows "f \<lbrace>\<lambda>s. P (badges s)\<rbrace>"
proof (rule validI)
  fix s r s' assume p: "P (badges s)" and step: "(r, s') \<in> fst (f s)"
  have "registers_in t s' = registers_in t s" for t by (rule use_valid[OF step assms refl])
  then have "badges s' = badges s" by (simp add: badges_def fun_eq_iff)
  then show "P (badges s')" using p by simp
qed

lemma mail_lift:
  assumes "\<And>P. f \<lbrace>\<lambda>s. P (states s)\<rbrace>" "\<And>P. f \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>" "\<And>P t. f \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  shows "f \<lbrace>\<lambda>s. P (mail s)\<rbrace>"
proof (rule validI)
  fix s r s' assume p: "P (mail s)" and step: "(r, s') \<in> fst (f s)"
  have "states s' = states s" by (rule use_valid[OF step assms(1) refl])
  moreover have "endpoints s' = endpoints s" by (rule use_valid[OF step assms(2) refl])
  moreover have "badges s' = badges s" by (rule use_valid[OF step badges_lift[OF assms(3)] refl])
  ultimately show "P (mail s')" using p by (simp add: mail_def)
qed

lemma same_heap: "kheap s' = kheap s \<Longrightarrow> endpoints s' = endpoints s" "kheap s' = kheap s \<Longrightarrow> mail s' = mail s"
  by (auto simp: endpoints_def mail_def states_def badges_def registers_in_def get_tcb_def fun_eq_iff)


lemma heap_updates [simp]: fixes s :: det_state shows
  "endpoints (cdt_update f1 s) = endpoints s"
  "endpoints (is_original_cap_update f2 s) = endpoints s"
  "endpoints (cur_thread_update f3 s) = endpoints s"
  "endpoints (idle_thread_update f4 s) = endpoints s"
  "endpoints (scheduler_action_update f5 s) = endpoints s"
  "endpoints (domain_list_update f6 s) = endpoints s"
  "endpoints (domain_index_update f7 s) = endpoints s"
  "endpoints (domain_start_index_update f8 s) = endpoints s"
  "endpoints (cur_domain_update f9 s) = endpoints s"
  "endpoints (domain_time_update f10 s) = endpoints s"
  "endpoints (ready_queues_update f11 s) = endpoints s"
  "endpoints (machine_state_update f12 s) = endpoints s"
  "endpoints (interrupt_irq_node_update f13 s) = endpoints s"
  "endpoints (interrupt_states_update f14 s) = endpoints s"
  "endpoints (arch_state_update f15 s) = endpoints s"
  "endpoints (exst_update f16 s) = endpoints s"
  "endpoints (trans_state g s) = endpoints s"
  "mail (cdt_update f17 s) = mail s"
  "mail (is_original_cap_update f18 s) = mail s"
  "mail (cur_thread_update f19 s) = mail s"
  "mail (idle_thread_update f20 s) = mail s"
  "mail (scheduler_action_update f21 s) = mail s"
  "mail (domain_list_update f22 s) = mail s"
  "mail (domain_index_update f23 s) = mail s"
  "mail (domain_start_index_update f24 s) = mail s"
  "mail (cur_domain_update f25 s) = mail s"
  "mail (domain_time_update f26 s) = mail s"
  "mail (ready_queues_update f27 s) = mail s"
  "mail (machine_state_update f28 s) = mail s"
  "mail (interrupt_irq_node_update f29 s) = mail s"
  "mail (interrupt_states_update f30 s) = mail s"
  "mail (arch_state_update f31 s) = mail s"
  "mail (exst_update f32 s) = mail s"
  "mail (trans_state g s) = mail s"
  by (rule same_heap(1), simp | rule same_heap(2), simp)+

lemma set_tcb_endpoints: "\<lbrace>\<lambda>s. P (endpoints s) \<and> tcb_at p s\<rbrace> set_object p (TCB x) \<lbrace>\<lambda>_ s. P (endpoints s)\<rbrace>"
  apply (wpsimp wp: set_object_wp)
  apply (erule rsubst[where P=P])
  apply (auto simp: endpoints_def obj_at_def is_tcb fun_eq_iff)
  done

lemma set_cap_endpoints [wp]: "set_cap c p \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>"
  unfolding set_cap_def
  apply (wpsimp wp: set_object_wp get_object_wp simp: split_def)
  apply (safe; (erule rsubst[where P=P])?; auto simp: endpoints_def obj_at_def fun_eq_iff split: if_splits)
  done

lemma as_user_endpoints [wp]: "as_user t f \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>"
  unfolding as_user_def
  by (wpsimp wp: set_tcb_endpoints simp: split_def) (auto simp: tcb_at_def is_tcb)

lemma act_endpoints [wp]:
  "set_thread_state_act t \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>" "possible_switch_to t \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>"
  "tcb_sched_action a t \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>" "reschedule_required \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>"
  unfolding possible_switch_to_def set_thread_state_act_def reschedule_required_def tcb_sched_action_def
    set_scheduler_action_def set_tcb_queue_def
  by (wpsimp wp: hoare_drop_imps thread_get_wp' simp: get_tcb_queue_def)+

lemma sts_endpoints [wp]: "set_thread_state t x \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>"
  unfolding set_thread_state_def by (wpsimp wp: set_tcb_endpoints) (auto simp: tcb_at_def is_tcb)

lemma thread_set_endpoints [wp]: "thread_set g t \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>"
  unfolding thread_set_def by (wpsimp wp: set_tcb_endpoints) (auto simp: tcb_at_def is_tcb)

lemma machine_endpoints [wp]: "do_machine_op f \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>"
  unfolding do_machine_op_def by (wpsimp)

lemma extended_endpoints [wp]: "do_extended_op f \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>"
  unfolding do_extended_op_def by (wpsimp)

lemma set_endpoint_changes:
  "\<lbrace>\<lambda>s. P ((endpoints s)(p \<mapsto> v))\<rbrace> set_simple_ko kernel_object.Endpoint p v \<lbrace>\<lambda>_ s. P (endpoints s)\<rbrace>"
  unfolding set_simple_ko_def
  apply (wpsimp wp: set_object_wp get_object_wp)
  apply (intro conjI impI; erule rsubst[where P=P])
   apply (auto simp: endpoints_def fun_eq_iff)
  done

lemma set_notification_endpoints [wp]:
  "set_simple_ko kernel_object.Notification p v \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>"
  unfolding set_simple_ko_def
  apply (wpsimp wp: set_object_wp get_object_wp)
  apply (intro conjI impI; erule rsubst[where P=P])
   apply (auto simp: endpoints_def fun_eq_iff obj_at_def)
  done

lemma slot_endpoints [wp]:
  "empty_slot slot NullCap \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>" "cap_insert c src dest \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>"
  unfolding empty_slot_def post_cap_deletion_def set_cdt_def set_original_def cap_insert_def
    set_untyped_cap_as_full_def update_cdt_def cap_insert_ext_def update_cdt_list_def set_cdt_list_def
    empty_slot_ext_def
  by (wpsimp wp: get_cap_wp)+

lemma insert_registers: "cap_insert c src dest \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding cap_insert_def set_untyped_cap_as_full_def update_cdt_def set_cdt_def set_original_def
  by (wpsimp wp: set_cap_registers extended_registers insert_ext_registers get_cap_wp simp: kept_registers)

lemma insert_states: "cap_insert c src dest \<lbrace>\<lambda>s. P (states s)\<rbrace>"
  by (rule states_lift, wp)

lemma store_mail: "store_word_offs p i v \<lbrace>\<lambda>s. P (mail s)\<rbrace>"
  unfolding store_word_offs_def by (rule mail_lift; wpsimp wp: memory_registers)

lemma steady_mail [wp]:
  "possible_switch_to t \<lbrace>\<lambda>s. P (mail s)\<rbrace>" "tcb_sched_action a t \<lbrace>\<lambda>s. P (mail s)\<rbrace>" "reschedule_required \<lbrace>\<lambda>s. P (mail s)\<rbrace>"
  "do_machine_op f \<lbrace>\<lambda>s. P (mail s)\<rbrace>" "cap_insert c src dest \<lbrace>\<lambda>s. P (mail s)\<rbrace>" "empty_slot slot NullCap \<lbrace>\<lambda>s. P (mail s)\<rbrace>"
  "set_simple_ko kernel_object.Notification p v \<lbrace>\<lambda>s. P (mail s)\<rbrace>" "thread_set (tcb_fault_update g) t \<lbrace>\<lambda>s. P (mail s)\<rbrace>"
         apply (rule mail_lift; wp schedule_registers)
        apply (rule mail_lift; wp sched_registers)
       apply (rule mail_lift; (rule states_lift)?; wp sched_registers)
      apply (rule mail_lift; wp memory_registers)
     apply (rule mail_lift; wp insert_registers insert_states)
    apply (rule mail_lift; wp empty_registers)
   apply (rule mail_lift; wp set_object_ref_registers)
  apply (rule mail_lift; wp thread_set_registers; simp)
  done

text \<open>The rules for what does change.\<close>

lemma state_mail:
  "\<lbrace>\<lambda>s. P ((states s)(t \<mapsto> x), endpoints s, badges s)\<rbrace> set_thread_state t x \<lbrace>\<lambda>_ s. P (mail s)\<rbrace>"
proof (rule validI)
  fix s r s' assume p: "P ((states s)(t \<mapsto> x), endpoints s, badges s)" and step: "(r, s') \<in> fst (set_thread_state t x s)"
  have "states s' = (states s)(t \<mapsto> x)" by (rule use_valid[OF step set_state]) simp
  moreover have "endpoints s' = endpoints s" by (rule use_valid[OF step sts_endpoints refl])
  moreover have "badges s' = badges s" by (rule use_valid[OF step badges_lift[OF set_thread_state_registers] refl])
  ultimately show "P (mail s')" using p by (simp add: mail_def)
qed

lemma endpoint_mail:
  "\<lbrace>\<lambda>s. P (states s, (endpoints s)(p \<mapsto> v), badges s)\<rbrace> set_simple_ko kernel_object.Endpoint p v \<lbrace>\<lambda>_ s. P (mail s)\<rbrace>"
proof (rule validI)
  fix s r s' assume p: "P (states s, (endpoints s)(p \<mapsto> v), badges s)"
    and step: "(r, s') \<in> fst (set_simple_ko kernel_object.Endpoint p v s)"
  have "states s' = states s" by (rule use_valid[OF step steady_states(6) refl])
  moreover have "endpoints s' = (endpoints s)(p \<mapsto> v)" by (rule use_valid[OF step set_endpoint_changes]) simp
  moreover have "badges s' = badges s" by (rule use_valid[OF step badges_lift[OF set_object_ref_registers] refl])
  ultimately show "P (mail s')" using p by (simp add: mail_def)
qed

text \<open>\<open>but_badge r s\<close> leaves out the badge register of \<open>r\<close>, which a message to \<open>r\<close> may use on the way.\<close>

definition but_badge :: "obj_ref \<Rightarrow> det_state \<Rightarrow> mail" where
  "but_badge r s = (states s, endpoints s, (badges s)(r := None))"

lemma but_badge_lift:
  assumes "\<And>P. f \<lbrace>\<lambda>s. P (states s)\<rbrace>" "\<And>P. f \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>" "\<And>P t. t \<noteq> r \<Longrightarrow> f \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  shows "f \<lbrace>\<lambda>s. P (but_badge r s)\<rbrace>"
proof (rule validI)
  fix s x s' assume p: "P (but_badge r s)" and step: "(x, s') \<in> fst (f s)"
  have "states s' = states s" by (rule use_valid[OF step assms(1) refl])
  moreover have "endpoints s' = endpoints s" by (rule use_valid[OF step assms(2) refl])
  moreover have "registers_in t s' = registers_in t s" if "t \<noteq> r" for t by (rule use_valid[OF step assms(3)[OF that] refl])
  then have "(badges s')(r := None) = (badges s)(r := None)" by (simp add: badges_def fun_eq_iff)
  ultimately show "P (but_badge r s')" using p by (simp add: but_badge_def)
qed

lemma mail_but_badge: "(\<And>P. f \<lbrace>\<lambda>s. P (mail s)\<rbrace>) \<Longrightarrow> f \<lbrace>\<lambda>s. P (but_badge r s)\<rbrace>"
  by (drule meta_spec[where x="\<lambda>(f, e, b). P (f, e, b(r := None))"]) (simp add: mail_def but_badge_def)

lemma writing_mail:
  "as_user r f \<lbrace>\<lambda>s. P (but_badge r s)\<rbrace>"
  "set_mrs r buf msg \<lbrace>\<lambda>s. P (but_badge r s)\<rbrace>" "copy_mrs q sbuf r buf n \<lbrace>\<lambda>s. P (but_badge r s)\<rbrace>"
  "set_message_info r mi \<lbrace>\<lambda>s. P (but_badge r s)\<rbrace>"
proof -
  have store: "store_word_offs p i v \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>" "store_word_offs p i v \<lbrace>\<lambda>s. Q (states s)\<rbrace>" for p i v P Q
    unfolding store_word_offs_def by wpsimp+
  have mrs: "set_mrs r buf msg \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>" for P
    unfolding set_mrs_def
    by (wp set_tcb_endpoints zipWithM_x_inv' store | wpc | simp del: upt.simps)+ (auto simp: tcb_at_def is_tcb)
  have copy: "copy_mrs q sbuf r buf n \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>" "copy_mrs q sbuf r buf n \<lbrace>\<lambda>s. Q (states s)\<rbrace>" for P Q
    unfolding copy_mrs_def by (wp mapM_wp' store | wpc | simp del: upt.simps)+
  show "as_user r f \<lbrace>\<lambda>s. P (but_badge r s)\<rbrace>" by (rule but_badge_lift; wp as_user_registers; simp)
  show "set_mrs r buf msg \<lbrace>\<lambda>s. P (but_badge r s)\<rbrace>" by (rule but_badge_lift; wp mrs writes_registers; simp)
  show "copy_mrs q sbuf r buf n \<lbrace>\<lambda>s. P (but_badge r s)\<rbrace>" by (rule but_badge_lift; wp copy writes_registers; simp)
  show "set_message_info r mi \<lbrace>\<lambda>s. P (but_badge r s)\<rbrace>"
    unfolding set_message_info_def by (rule but_badge_lift; wp as_user_registers; simp)
qed

lemma badge_set:
  "\<lbrace>\<lambda>s. P (states s, endpoints s, (badges s)(r \<mapsto> b))\<rbrace> as_user r (setRegister AARCH64_A.badge_register b) \<lbrace>\<lambda>_ s. P (mail s)\<rbrace>"
proof (rule validI)
  fix s x s' assume p: "P (states s, endpoints s, (badges s)(r \<mapsto> b))"
    and step: "(x, s') \<in> fst (as_user r (setRegister AARCH64_A.badge_register b) s)"
  have b: "(states s', endpoints s', (badges s')(r := None)) = (states s, endpoints s, (badges s)(r := None))"
    using use_valid[OF step writing_mail(1)[where P="\<lambda>m. m = but_badge r s"]] by (simp add: but_badge_def)
  have "\<lbrace>\<top>\<rbrace> as_user r (setRegister AARCH64_A.badge_register b) \<lbrace>\<lambda>_ s. badges s r = Some b\<rbrace>"
    unfolding as_user_def
    apply (wpsimp wp: set_object_wp simp: split_def)
    apply (clarsimp simp: badges_def registers_in_def get_tcb_def AARCH64.setRegister_def AARCH64_A.arch_tcb_get_registers_def
        AARCH64_A.arch_tcb_context_set_def AARCH64_A.arch_tcb_context_get_def select_f_def in_monad
        modify_def get_def put_def bind_def AARCH64.user_context.sel split: AARCH64.user_context.splits)
    done
  from use_valid[OF step this] have "badges s' r = Some b" by simp
  then have "badges s' = (badges s)(r \<mapsto> b)" using b by (metis fun_upd_triv fun_upd_upd prod.inject)
  then show "P (mail s')" using p b by (simp add: mail_def)
qed

section \<open>What a domain's request may do to the messages\<close>

text \<open>
  \<open>messages m ep\<close> are the messages that wait at the endpoint \<open>ep\<close>, first come first: the badge,
  the thread that sends, and whether it waits for an answer. The kernel has no copy of the message
  itself. It stays with the sender until the server takes it. A call through a capability without
  the right to an answer never gets one, so it counts as a message that waits for none.
\<close>

definition waits_answer :: "sender_payload \<Rightarrow> bool" where
  "waits_answer d \<longleftrightarrow> sender_is_call d \<and> sender_can_grant_reply d"

fun messages :: "mail \<Rightarrow> obj_ref \<Rightarrow> (machine_word \<times> obj_ref \<times> bool) list" where
  "messages (f, e, b) ep = (case e ep of
     Some (SendEP q) \<Rightarrow> map (\<lambda>x. case f x of
         Some (BlockedOnSend _ d) \<Rightarrow> (sender_badge d, x, waits_answer d) | _ \<Rightarrow> (0, x, False)) q
   | _ \<Rightarrow> [])"

fun waits_at :: "mail \<Rightarrow> obj_ref \<Rightarrow> obj_ref \<Rightarrow> bool" where
  "waits_at (f, e, b) x ep = (\<exists>d. f x = Some (BlockedOnReceive ep d))"

fun badge_held :: "mail \<Rightarrow> obj_ref \<Rightarrow> machine_word option" where
  "badge_held (f, e, b) x = b x"

fun state_in :: "mail \<Rightarrow> obj_ref \<Rightarrow> thread_state option" where
  "state_in (f, e, b) x = f x"

text \<open>The kernel's own invariant about the queues: who is in one waits for that endpoint, and only once.\<close>

fun queues_ok :: "mail \<Rightarrow> bool" where
  "queues_ok (f, e, b) \<longleftrightarrow> (\<forall>ep q. e ep = Some (SendEP q) \<longrightarrow> q \<noteq> [] \<and> distinct q \<and> (\<forall>x \<in> set q. \<exists>d. f x = Some (BlockedOnSend ep d)))
    \<and> (\<forall>ep q. e ep = Some (RecvEP q) \<longrightarrow> q \<noteq> [] \<and> distinct q \<and> (\<forall>x \<in> set q. \<exists>d. f x = Some (BlockedOnReceive ep d)))"

text \<open>
  \<open>H\<close> are the capabilities that the domain with the thread \<open>t\<close> holds. A request may leave the
  messages alone, add one of its own, or take the first of a queue. Whoever else stops waiting at
  an endpoint has the badge of a capability from \<open>H\<close>.
\<close>

abbreviation may_answer_to :: "cap_rights \<Rightarrow> bool" where "may_answer_to R \<equiv> AllowGrantReply \<in> R \<or> AllowGrant \<in> R"

definition sent :: "(cap \<Rightarrow> bool) \<Rightarrow> obj_ref \<Rightarrow> mail \<Rightarrow> mail \<Rightarrow> bool" where
  "sent H t m m' \<longleftrightarrow> (\<exists>ep b R call. H (EndpointCap ep b R) \<and> AllowWrite \<in> R \<and> (call \<longrightarrow> may_answer_to R)
     \<and> messages m' = (messages m)(ep := messages m ep @ [(b, t, call)]))"

definition taken_by :: "(cap \<Rightarrow> bool) \<Rightarrow> obj_ref \<Rightarrow> mail \<Rightarrow> mail \<Rightarrow> bool" where
  "taken_by H t m m' \<longleftrightarrow> (\<exists>ep b R. H (EndpointCap ep b R) \<and> AllowRead \<in> R \<and> messages m ep \<noteq> []
     \<and> messages m' = (messages m)(ep := tl (messages m ep)) \<and> badge_held m' t = Some (fst (hd (messages m ep))))"

definition woken :: "(cap \<Rightarrow> bool) \<Rightarrow> obj_ref \<Rightarrow> mail \<Rightarrow> mail \<Rightarrow> bool" where
  "woken H t m m' \<longleftrightarrow> (\<forall>x ep. x \<noteq> t \<and> waits_at m x ep \<and> \<not> waits_at m' x ep \<longrightarrow>
     (\<exists>b R. AllowWrite \<in> R \<and> badge_held m' x = Some b
        \<and> (H (EndpointCap ep b R) \<or> (\<exists>n. H (NotificationCap n b R)))))"

definition effect :: "(cap \<Rightarrow> bool) \<Rightarrow> obj_ref \<Rightarrow> mail \<Rightarrow> mail \<Rightarrow> bool" where
  "effect H t m m' \<longleftrightarrow> (messages m' = messages m \<or> sent H t m m' \<or> taken_by H t m m') \<and> woken H t m m'"

text \<open>\<open>half\<close> is this without taking a message, and with \<open>t\<close> in no queue if it is to go on.\<close>

fun in_queue :: "mail \<Rightarrow> obj_ref \<Rightarrow> bool" where
  "in_queue (f, e, b) x \<longleftrightarrow> (\<exists>ep q. e ep = Some (SendEP q) \<and> x \<in> set q)"

definition half :: "(cap \<Rightarrow> bool) \<Rightarrow> obj_ref \<Rightarrow> mail \<Rightarrow> mail \<Rightarrow> bool" where
  "half H t m m' \<longleftrightarrow> (messages m' = messages m \<or> sent H t m m') \<and> woken H t m m'
     \<and> (state_in m' t = Some Structures_A.Restart \<longrightarrow> \<not> in_queue m' t)"

lemma messages_badge [simp]: "messages (f, e, b(x := v)) = messages (f, e, b)"
  by (rule ext) simp

lemma messages_elsewhere:
  assumes "\<And>ep q. e ep = Some (SendEP q) \<Longrightarrow> x \<notin> set q"
  shows "messages (f(x := v), e, b) = messages (f, e, b')"
  by (rule ext) (auto split: option.split endpoint.split dest: assms)

lemma messages_state:
  "\<not> in_queue (f, e, b) x \<Longrightarrow> messages (f(x := v), e, b) = messages (f, e, b')"
  by (rule messages_elsewhere) auto

lemma not_queued:
  assumes "queues_ok (f, e, b)" "\<And>ep d. f x \<noteq> Some (BlockedOnSend ep d)"
  shows "\<not> in_queue (f, e, b) x"
  using assms by fastforce

lemma half_effect: "half H t m m' \<Longrightarrow> effect H t m m'"
  by (auto simp: half_def effect_def)

lemma half_refl: "\<not> in_queue m t \<Longrightarrow> half H t m m"
  by (simp add: half_def woken_def)

text \<open>What \<open>t\<close> does to its own state and badge register does not matter.\<close>

lemma half_badge: "half H t m (f, e, b) \<Longrightarrow> half H t m (f, e, b(t := v))"
  unfolding half_def sent_def woken_def by (cases m) auto

lemma half_running:
  assumes "half H t m (f, e, b)" "f t = Some Structures_A.Restart"
  shows "half H t m (f(t := Some Structures_A.Running), e, b)"
proof -
  have q: "\<not> in_queue (f, e, b) t" using assms by (simp add: half_def)
  have "messages (f(t := Some Structures_A.Running), e, b) = messages (f, e, b)" by (rule messages_state[OF q])
  then show ?thesis using assms(1) q unfolding half_def sent_def woken_def by (cases m) auto
qed

text \<open>Starting from the state in which \<open>t\<close> is to go on, instead of running.\<close>

lemma half_from:
  assumes "\<not> in_queue (f, e, b) t" "half H t (f(t := v), e, b) m'"
  shows "half H t (f, e, b) m'"
proof -
  have "messages (f(t := v), e, b) = messages (f, e, b)" by (rule messages_state[OF assms(1)])
  then show ?thesis using assms(2) unfolding half_def sent_def woken_def by auto
qed

section \<open>Sending\<close>

lemmas state_parts = state_mail[where P="\<lambda>(f, e, b). P f e b" for P, unfolded mail_def, simplified]
lemmas endpoint_parts = endpoint_mail[where P="\<lambda>(f, e, b). P f e b" for P, unfolded mail_def, simplified]

lemma transfer_mail:
  "\<lbrace>\<lambda>s. P (states s, endpoints s, (badges s)(r \<mapsto> b))\<rbrace> do_ipc_transfer q ep b gp r \<lbrace>\<lambda>_ s. P (mail s)\<rbrace>"
proof -
  let ?R = "\<lambda>(f, e, g). P (f, e, g(r \<mapsto> b))"
  have last: "\<lbrace>\<lambda>s. ?R (but_badge r s)\<rbrace> as_user r (setRegister AARCH64_A.badge_register b) \<lbrace>\<lambda>_ s. P (mail s)\<rbrace>"
    by (rule hoare_weaken_pre, rule badge_set) (simp add: but_badge_def)
  have fault: "make_fault_msg f q \<lbrace>\<lambda>s. ?R (but_badge r s)\<rbrace>" for f
    by (rule make_fault_message_inv)
  have extra: "set_extra_badge buf v n \<lbrace>\<lambda>s. ?R (but_badge r s)\<rbrace>" for buf v n
    unfolding set_extra_badge_def by (rule mail_but_badge, rule store_mail)
  have insert: "cap_insert c src dest \<lbrace>\<lambda>s. ?R (but_badge r s)\<rbrace>" for c src dest
    by (rule mail_but_badge) wp
  have "\<lbrace>\<lambda>s. ?R (but_badge r s)\<rbrace> do_ipc_transfer q ep b gp r \<lbrace>\<lambda>_ s. P (mail s)\<rbrace>"
    unfolding do_ipc_transfer_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. ?R (but_badge r s)"], wp)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. ?R (but_badge r s)"], rule thread_get_inv)
    unfolding do_normal_transfer_def do_fault_transfer_def transfer_caps_def
    by (wp last writing_mail fault transfer_caps_loop_pres insert extra thread_get_wp' hoare_drop_imps | wpc | simp split del: if_split)+
      (auto simp: fun_upd_def)
  then show ?thesis by (simp add: but_badge_def)
qed

lemma caller_mail:
  "\<lbrace>\<lambda>s. P ((states s)(q \<mapsto> BlockedOnReply), endpoints s, badges s)\<rbrace> setup_caller_cap q r g \<lbrace>\<lambda>_ s. P (mail s)\<rbrace>"
  unfolding setup_caller_cap_def by (wpsimp wp: state_mail)

lemma endpoint_read:
  "\<lbrace>\<lambda>s. P s\<rbrace> get_simple_ko kernel_object.Endpoint ep \<lbrace>\<lambda>e s. P s \<and> endpoints s ep = Some e\<rbrace>"
  by (wpsimp wp: get_simple_ko_wp) (simp add: endpoints_def obj_at_def)

lemma messages_send:
  assumes "\<not> in_queue (f, e, b) t" "e ep = Some IdleEP \<and> q = [] \<or> e ep = Some (SendEP q)"
  shows "messages (f(t \<mapsto> BlockedOnSend ep d), e(ep \<mapsto> SendEP (q @ [t])), b)
    = (messages (f, e, b))(ep := messages (f, e, b) ep @ [(sender_badge d, t, waits_answer d)])"
proof (rule ext)
  fix p
  have other: "x \<noteq> t" if "e p = Some (SendEP q')" "x \<in> set q'" for x q' using assms(1) that by auto
  show "messages (f(t \<mapsto> BlockedOnSend ep d), e(ep \<mapsto> SendEP (q @ [t])), b) p
    = ((messages (f, e, b))(ep := messages (f, e, b) ep @ [(sender_badge d, t, waits_answer d)])) p"
    using assms(2) other by (cases "p = ep") (auto split: option.split endpoint.split)
qed

lemma send_half:
  assumes H: "H (EndpointCap ep b R)" "AllowWrite \<in> R" and gr: "gr \<Longrightarrow> may_answer_to R"
  shows "\<lbrace>\<lambda>s. mail s = m \<and> queues_ok m \<and> state_in m t \<in> {Some Structures_A.Restart, Some Structures_A.Running}\<rbrace>
    send_ipc block call b gp gr t ep \<lbrace>\<lambda>_ s. half H t m (mail s)\<rbrace>"
proof -
  obtain f e g where m: "m = (f, e, g)" by (cases m)
  have pre: "\<lbrace>\<lambda>s. mail s = m\<rbrace> get_simple_ko kernel_object.Endpoint ep \<lbrace>\<lambda>x s. states s = f \<and> endpoints s = e \<and> badges s = g \<and> e ep = Some x\<rbrace>"
    by (rule hoare_strengthen_post, rule endpoint_read) (auto simp: mail_def m)
  show ?thesis
  proof (rule hoare_gen_asm_spec[where S="queues_ok m \<and> state_in m t \<in> {Some Structures_A.Restart, Some Structures_A.Running}"], simp)
    assume "queues_ok m \<and> state_in m t \<in> {Some Structures_A.Restart, Some Structures_A.Running}"
    then have ok: "queues_ok (f, e, g)" and t: "f t = Some Structures_A.Restart \<or> f t = Some Structures_A.Running" by (auto simp: m)
    have free: "\<not> in_queue (f, e, g) t" by (rule not_queued[OF ok]) (use t in auto)
    have wait: "half H t m (f(t \<mapsto> BlockedOnSend ep d), e(ep \<mapsto> SendEP (q @ [t])), g)"
      if "e ep = Some IdleEP \<and> q = [] \<or> e ep = Some (SendEP q)" "sender_badge d = b" "sender_can_grant_reply d = gr" for q d
    proof -
      let ?m = "(f(t \<mapsto> BlockedOnSend ep d), e(ep \<mapsto> SendEP (q @ [t])), g)"
      have "sent H t m ?m"
        unfolding sent_def m messages_send[OF free that(1), of d]
        by (rule exI[of _ ep], rule exI[of _ b], rule exI[of _ R], rule exI[of _ "waits_answer d"])
           (use H gr that(2,3) in \<open>auto simp: waits_answer_def\<close>)
      then show ?thesis using t unfolding half_def woken_def m by auto
    qed
    have still: "half H t m (f, e, g)" using free t unfolding m by (intro half_refl) simp
    have deliver: "half H t m (f', e', g(x \<mapsto> b))"
      if q: "e ep = Some (RecvEP (x # q))" and e': "e' = e(ep \<mapsto> (case q of [] \<Rightarrow> IdleEP | _ \<Rightarrow> RecvEP q))"
        and f': "f' = f(x \<mapsto> Structures_A.Running) \<or> (\<exists>y. y \<noteq> Structures_A.Restart \<and> f' = f(x \<mapsto> Structures_A.Running, t \<mapsto> y))" for x q e' f'
    proof -
      have x: "\<exists>d. f x = Some (BlockedOnReceive ep d)" using ok q by fastforce
      then have xt: "x \<noteq> t" using t by auto
      have x_free: "\<not> in_queue (f, e, g) x" by (rule not_queued[OF ok]) (use x in auto)
      have same: "e' p = Some (SendEP q') \<longleftrightarrow> e p = Some (SendEP q')" for p q' using q e' by (auto split: list.splits)
      have msgs: "messages (h, e', g') = messages (h, e, g')" for h g'
        using q e' by (auto simp: fun_eq_iff split: list.splits)
      have "messages (f', e', g(x \<mapsto> b)) = messages (f, e, g)"
        using f'
      proof (elim disjE exE conjE)
        assume "f' = f(x \<mapsto> Structures_A.Running)"
        then show ?thesis unfolding msgs using messages_state[OF x_free] by simp
      next
        fix y assume y: "f' = f(x \<mapsto> Structures_A.Running, t \<mapsto> y)"
        have "\<not> in_queue (f(x \<mapsto> Structures_A.Running), e, g(x \<mapsto> b)) t" using free by auto
        then show ?thesis unfolding msgs y using messages_state messages_state[OF x_free] by metis
      qed
      moreover have "woken H t m (f', e', g(x \<mapsto> b))"
        unfolding woken_def m using f' H x xt by (auto split: if_splits)
      moreover have "\<not> in_queue (f', e', g(x \<mapsto> b)) t" using free by (auto simp: same)
      ultimately show ?thesis by (simp add: half_def m)
    qed
    let ?E = "\<lambda>q. e(ep \<mapsto> (case q of [] \<Rightarrow> IdleEP | _ \<Rightarrow> RecvEP q))"
    show "\<lbrace>\<lambda>s. mail s = m \<and> queues_ok m \<and> state_in m t \<in> {Some Structures_A.Restart, Some Structures_A.Running}\<rbrace>
        send_ipc block call b gp gr t ep \<lbrace>\<lambda>_ s. half H t m (mail s)\<rbrace>"
      unfolding send_ipc_def
      apply (rule bind_wp_fwd, rule hoare_weaken_pre, rule pre, simp)
      apply (rename_tac x, case_tac x; simp)
        apply (cases block; simp)
         apply (rule hoare_weaken_pre, wp endpoint_mail state_parts)
         apply (elim conjE, simp only:)
         apply (rule wait[where q="[]", simplified]; simp)
        apply (wpsimp simp: mail_def still)
       apply (cases block; simp)
        apply (rule hoare_weaken_pre, wp endpoint_mail state_parts)
        apply (elim conjE, simp only:)
        apply (rule wait; simp)
       apply (wpsimp simp: mail_def still)
      apply (rename_tac q, case_tac q; simp)
      apply (rename_tac x q)
      apply (rule_tac Q'="\<lambda>_ s. mail s = (f, e(ep \<mapsto> (case q of [] \<Rightarrow> IdleEP | _ \<Rightarrow> RecvEP q)), g) \<and> e ep = Some (RecvEP (x # q))" in bind_wp_fwd)
       apply (wpsimp wp: endpoint_mail, simp add: fun_upd_def)
      apply (rule_tac Q'="\<lambda>_ s. mail s = (f, ?E q, g) \<and> e ep = Some (RecvEP (x # q))" in bind_wp_fwd, wp)
      apply (rule_tac Q'="\<lambda>_ s. mail s = (f, ?E q, g(x \<mapsto> b)) \<and> e ep = Some (RecvEP (x # q))" in bind_wp_fwd)
       apply (rule hoare_weaken_pre, (wp transfer_mail | wpc)+, simp add: mail_def fun_upd_def)
      apply (rule_tac Q'="\<lambda>_ s. mail s = (f(x \<mapsto> Structures_A.Running), ?E q, g(x \<mapsto> b)) \<and> e ep = Some (RecvEP (x # q))" in bind_wp_fwd)
       apply (rule hoare_weaken_pre, wp state_mail, simp add: mail_def fun_upd_def)
      apply (rule_tac Q'="\<lambda>_ s. mail s = (f(x \<mapsto> Structures_A.Running), ?E q, g(x \<mapsto> b)) \<and> e ep = Some (RecvEP (x # q))" in bind_wp_fwd, wp)
      apply (cases call; simp only: when_def if_True if_False)
       apply (cases "gp \<or> gr"; simp only: if_True if_False)
        apply (rule hoare_weaken_pre, wp caller_mail)
        apply (simp only: mail_def prod.inject)
        apply (elim conjE)
        apply (rule deliver, assumption, rule refl)
        apply (rule disjI2)
        apply (rule exI, rule conjI[rotated], rule refl, simp)
       apply (rule hoare_weaken_pre, wp state_mail)
       apply (simp only: mail_def prod.inject)
        apply (elim conjE)
        apply (rule deliver, assumption, rule refl)
        apply (rule disjI2)
        apply (rule exI, rule conjI[rotated], rule refl, simp)
      apply (rule hoare_weaken_pre, wp)
      apply (elim conjE, (simp only:)?, rule deliver, assumption, rule refl, simp)
      done
  qed
qed

section \<open>Every capability that a request uses is one of the domain's own\<close>

text \<open>\<open>can_use s t c\<close> says that \<open>c\<close> is in a slot of the CNode that the thread \<open>t\<close> starts its look-up from.\<close>

definition can_use :: "det_state \<Rightarrow> obj_ref \<Rightarrow> cap \<Rightarrow> bool" where
  "can_use s t c \<longleftrightarrow> (\<exists>q n g i. caps_of_state s (t, tcb_cnode_index 0) = Some (CNodeCap q n g)
     \<and> caps_of_state s (q, i) = Some c)"

lemma own_resolve:
  assumes "\<And>q b g i c. root = CNodeCap q b g \<Longrightarrow> caps_of_state st (q, i) = Some c \<Longrightarrow> G c"
    and flat: "\<And>c. G c \<Longrightarrow> \<not> is_cnode_cap c"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> resolve_address_bits (root, cref)
    \<lbrace>\<lambda>r s. s = st \<and> (\<forall>c. caps_of_state st (fst r) = Some c \<longrightarrow> G c)\<rbrace>, \<lbrace>\<lambda>_ s. s = st\<rbrace>"
proof (cases "is_cnode_cap root")
  case False
  then show ?thesis
    unfolding resolve_address_bits_def by (subst resolve_address_bits'.simps) (cases root; wpsimp)
next
  case True
  then obtain q b g where root: "root = CNodeCap q b g" by (auto simp: is_cap_simps)
  note own = assms(1)[OF root]
  show ?thesis
    unfolding resolve_address_bits_def root
    apply (subst resolve_address_bits'.simps)
    apply (simp only: cap.case)
    apply (rule hoare_pre)
     apply (wp get_cap_wp | simp add: Let_def split del: if_split)+
        apply (rule hoare_FalseE)
       apply wpsimp
      apply (wpsimp wp: get_cap_wp)+
    apply (fastforce simp: cte_wp_at_caps_of_state dest: own flat)
    done
qed

context
  fixes st :: det_state and t :: obj_ref
  assumes flat: "\<And>c. can_use st t c \<Longrightarrow> \<not> is_cnode_cap c"
begin

lemma own_slot_lookup:
  "\<lbrace>\<lambda>s. s = st\<rbrace> lookup_slot_for_thread t ref
    \<lbrace>\<lambda>r s. s = st \<and> (\<forall>c. caps_of_state st (fst r) = Some c \<longrightarrow> can_use st t c)\<rbrace>, \<lbrace>\<lambda>_ s. s = st\<rbrace>"
  unfolding lookup_slot_for_thread_def
  apply (rule bindE_wp_fwd[where Q'="\<lambda>tcb s. s = st \<and> get_tcb t st = Some tcb"])
   apply wpsimp
  apply (rule known(2))
  apply (rule own_resolve[OF _ flat])
   apply (fastforce simp: can_use_def caps_of_state_tcb_index_trans tcb_cnode_map_def)
  apply assumption
  done

theorem own_lookup:
  "\<lbrace>\<lambda>s. s = st\<rbrace> lookup_cap t ref \<lbrace>\<lambda>c s. s = st \<and> can_use st t c\<rbrace>, \<lbrace>\<lambda>_ s. s = st\<rbrace>"
  "\<lbrace>\<lambda>s. s = st\<rbrace> lookup_cap_and_slot t ref \<lbrace>\<lambda>c s. s = st \<and> can_use st t (fst c)\<rbrace>, \<lbrace>\<lambda>_ s. s = st\<rbrace>"
  unfolding lookup_cap_def lookup_cap_and_slot_def
  by (rule bindE_wp_fwd[OF own_slot_lookup]; wpsimp wp: get_cap_wp simp: cte_wp_at_caps_of_state)+

end

lemma plain_own:
  "plain_thread aag C t (view s) \<longleftrightarrow> (\<forall>c. can_use s t c \<longrightarrow> plain_cap aag C c)"
  unfolding plain_thread_def view_def can_use_def by auto

lemma plain_flat: "plain_thread aag C t (view s) \<Longrightarrow> can_use s t c \<Longrightarrow> \<not> is_cnode_cap c"
  unfolding plain_own by (blast dest: plain_not_cnode)

lemma own_asks:
  assumes plain: "plain_thread aag C (cur_thread st) (view st)" and "asks st i"
  shows "(\<exists>ep b R. i = InvokeEndpoint ep b False (AllowGrantReply \<in> R) \<and> can_use st (cur_thread st) (EndpointCap ep b R) \<and> AllowWrite \<in> R)
    \<or> (\<exists>n b R. i = InvokeNotification n b \<and> can_use st (cur_thread st) (NotificationCap n b R) \<and> AllowWrite \<in> R)"
    (is "?Q i")
proof -
  let ?t = "cur_thread st" and ?H = "can_use st (cur_thread st)"
  obtain info ptr found where f: "(Inr found, st) \<in> fst (look_up ?t info ptr st)"
      "(Inr i, st) \<in> fst (decode ?t info ptr found st)"
    using assms(2) unfolding asks_def by blast
  have "\<lbrace>\<lambda>s. s = st\<rbrace> look_up ?t info ptr \<lbrace>\<lambda>r _. ?H (fst (snd r))\<rbrace>, \<lbrace>\<lambda>_ _. True\<rbrace>"
    unfolding look_up_def fun_app_def cap_fault_on_failure_def
    apply (rule bindE_wp_fwd[where Q'="\<lambda>r _. ?H (fst r)"])
     apply (rule handleE'_wp[where F="\<top>\<top>"], wpsimp)
     apply (rule hoare_strengthen_postE[OF own_lookup(2)[OF plain_flat[OF plain]]]; simp)
    apply (wpsimp wp: hoare_vcg_prop)
    done
  from yields[OF this f(1)] have own: "?H (fst (snd found))" by simp
  then have kind: "plain_cap aag C (fst (snd found))" using plain unfolding plain_own by blast
  obtain slot cap extra buf where found: "found = (slot, cap, extra, buf)" by (cases found)
  have "\<lbrace>\<top>\<rbrace> decode_invocation l args p sl cap ex \<lbrace>\<lambda>i _. ?Q i\<rbrace>, \<lbrace>\<lambda>_ _. True\<rbrace>" for l args p sl ex
  proof (cases cap)
    case (EndpointCap ep b R)
    then show ?thesis using own kind found
      by (cases "AllowSend \<in> R"; simp add: decode_invocation_def; wp; fastforce)
  next
    case (NotificationCap n b R)
    then show ?thesis using own found
      by (cases "AllowSend \<in> R"; simp add: decode_invocation_def; wp; fastforce)
  next
    case NullCap
    then show ?thesis by (simp add: decode_invocation_def; wp)
  qed (use kind found in simp_all)
  then have "\<lbrace>\<top>\<rbrace> decode ?t info ptr found \<lbrace>\<lambda>i _. ?Q i\<rbrace>, \<lbrace>\<lambda>_ _. True\<rbrace>"
    unfolding decode_def found prod.case fun_app_def by (rule bindE_wp_fwd[rotated]) wpsimp
  from yields[OF this f(2)] show ?thesis by simp
qed

section \<open>Signals\<close>

lemma queues_from_invs:
  assumes "invs s" shows "queues_ok (mail s)"
proof -
  have objs: "valid_objs s" "sym_refs (state_refs_of s)" using assms by (auto simp: invs_def valid_state_def valid_pspace_def)
  have at: "endpoints s ep = Some e \<longleftrightarrow> ko_at (kernel_object.Endpoint e) ep s" for ep e
    by (auto simp: endpoints_def obj_at_def split: option.splits kernel_object.splits)
  have valid: "valid_ep e s" if "ko_at (kernel_object.Endpoint e) ep s" for e ep
    using objs(1) that by (auto simp: valid_objs_def obj_at_def valid_obj_def dest!: bspec[where x=ep])
  have sender: "\<exists>d. states s x = Some (BlockedOnSend ep d)" if "ko_at (kernel_object.Endpoint (SendEP q)) ep s" "x \<in> set q" for ep q x
  proof -
    have "obj_at (\<lambda>ko. (ep, TCBBlockedSend) \<in> refs_of ko) x s"
      using sym_refs_ko_atD[OF that(1) objs(2)] that(2) by auto
    then show ?thesis by (auto simp: st_tcb_at_refs_of_rev states_st)
  qed
  have receiver: "\<exists>d. states s x = Some (BlockedOnReceive ep d)" if "ko_at (kernel_object.Endpoint (RecvEP q)) ep s" "x \<in> set q" for ep q x
  proof -
    have "obj_at (\<lambda>ko. (ep, TCBBlockedRecv) \<in> refs_of ko) x s"
      using sym_refs_ko_atD[OF that(1) objs(2)] that(2) by auto
    then show ?thesis by (auto simp: st_tcb_at_refs_of_rev states_st)
  qed
  show ?thesis
    unfolding mail_def queues_ok.simps at
    using sender receiver by (auto dest!: valid simp: valid_ep_def)
qed

text \<open>A thread that waits to receive is in the queue of that endpoint.\<close>

lemma waits_in_queue:
  assumes "invs s" "states s x = Some (BlockedOnReceive ep d)"
  shows "\<exists>q. endpoints s ep = Some (RecvEP q)"
proof -
  have "st_tcb_at ((=) (BlockedOnReceive ep d)) x s" using assms(2) by (simp add: states_st)
  from sym_refs_st_tcb_atD[OF this invs_sym_refs[OF assms(1)]] obtain ko where "ko_at ko ep s" "(x, EPRecv) \<in> refs_of ko"
    by (fastforce simp: obj_at_def)
  then show ?thesis
    by (cases ko) (auto simp: endpoints_def obj_at_def refs_of_def ep_q_refs_of_def ntfn_q_refs_of_def ntfn_bound_refs_def tcb_st_refs_of_def
        tcb_bound_refs_def split: endpoint.splits ntfn.splits thread_state.splits option.splits)
qed

lemma waits_for_signal:
  assumes "invs s" "ko_at (kernel_object.Notification n) p s" "ntfn_obj n = WaitingNtfn q" "x \<in> set q"
  shows "\<exists>y. states s x = Some (BlockedOnNotification y)"
proof -
  have objs: "valid_objs s" "sym_refs (state_refs_of s)" using assms(1) by (auto simp: invs_def valid_state_def valid_pspace_def)
  have "st_tcb_at (\<lambda>y. \<exists>r. y = BlockedOnNotification r) x s"
    by (rule ntfn_queued_st_tcb_at[OF assms(2) _ objs]) (use assms(3,4) in auto)
  then show ?thesis by (auto simp: states_st)
qed

lemma cancel_waiting_mail:
  "\<lbrace>\<lambda>s. (\<exists>q. e ep = Some (RecvEP q)) \<and> mail s = (f, e, g)\<rbrace> blocked_cancel_ipc (BlockedOnReceive ep d) x
   \<lbrace>\<lambda>_ s. \<exists>e'. (\<forall>p q. e' p = Some (SendEP q) \<longleftrightarrow> e p = Some (SendEP q)) \<and> mail s = (f(x \<mapsto> Structures_A.Inactive), e', g)\<rbrace>"
  unfolding blocked_cancel_ipc_def get_blocking_object_def thread_state.case return_bind
  apply (rule bind_wp_fwd[where Q'="\<lambda>k s. \<exists>q. k = RecvEP q \<and> e ep = Some (RecvEP q) \<and> mail s = (f, e, g)"])
   apply (wpsimp wp: get_simple_ko_wp)
   apply (fastforce simp: mail_def endpoints_def obj_at_def)
  apply (wpsimp wp: state_mail endpoint_parts simp: get_ep_queue_def)
  apply (auto simp: mail_def split: list.splits)
  done

lemma same_senders:
  assumes "\<And>p q. e' p = Some (SendEP q) \<longleftrightarrow> e p = Some (SendEP q)"
  shows "messages (f, e', g) = messages (f, e, g')" "in_queue (f, e', g) x \<longleftrightarrow> in_queue (f, e, g') x"
proof
  fix p show "messages (f, e', g) p = messages (f, e, g') p"
    using assms[of p] by (cases "e p"; cases "e' p") (auto split: endpoint.splits)
qed (simp add: assms)

text \<open>
  \<open>signalled b m m'\<close> is all that a signal with the badge \<open>b\<close> does: nothing to the messages, or it
  wakes one thread that waited, and that thread has the badge \<open>b\<close>.
\<close>

definition signalled :: "machine_word \<Rightarrow> mail \<Rightarrow> mail \<Rightarrow> bool" where
  "signalled b m m' \<longleftrightarrow> m' = m \<or> (\<exists>f e g x y e'. m = (f, e, g) \<and> m' = (f(x \<mapsto> Structures_A.Running), e', g(x \<mapsto> b))
     \<and> f x = Some y \<and> ((\<exists>ep d. y = BlockedOnReceive ep d) \<or> (\<exists>n. y = BlockedOnNotification n))
     \<and> (\<forall>p q. e' p = Some (SendEP q) \<longleftrightarrow> e p = Some (SendEP q)) \<and> \<not> in_queue m x)"

lemma send_signal_effect:
  "\<lbrace>\<lambda>s. mail s = m \<and> invs s\<rbrace> send_signal n b \<lbrace>\<lambda>_ s. signalled b m (mail s)\<rbrace>"
proof (rule pointwise, elim conjE)
  fix s0 assume m: "mail s0 = m" and inv: "invs s0"
  obtain f e g where fe: "m = (f, e, g)" by (cases m)
  have parts: "states s0 = f" "endpoints s0 = e" "badges s0 = g" using m fe by (auto simp: mail_def)
  have ok: "queues_ok (f, e, g)" using queues_from_invs[OF inv] m fe by simp
  have still: "signalled b m m" by (simp add: signalled_def)
  have wake: "signalled b m (f(x \<mapsto> Structures_A.Running), e', g(x \<mapsto> b))"
    if x: "f x = Some y" "(\<exists>ep d. y = BlockedOnReceive ep d) \<or> (\<exists>n. y = BlockedOnNotification n)"
      and e': "\<And>p q. e' p = Some (SendEP q) \<longleftrightarrow> e p = Some (SendEP q)" for x y e'
  proof -
    have "\<not> in_queue (f, e, g) x" by (rule not_queued[OF ok]) (use x in auto)
    then show ?thesis unfolding signalled_def fe using x e' by blast
  qed
  have quiet: "\<lbrace>\<lambda>s. s = s0\<rbrace> set_simple_ko kernel_object.Notification n v \<lbrace>\<lambda>_ s. signalled b m (mail s)\<rbrace>" for v
    by (wpsimp simp: m still)
  have waiting: "\<lbrace>\<lambda>s. s = s0\<rbrace> update_waiting_ntfn n q bt b \<lbrace>\<lambda>_ s. signalled b m (mail s)\<rbrace>"
    if w: "\<And>x. x \<in> set q \<Longrightarrow> \<exists>y. f x = Some (BlockedOnNotification y)" for q bt
  proof (cases q)
    case Nil then show ?thesis unfolding update_waiting_ntfn_def by simp
  next
    case (Cons x xs)
    then obtain y where "f x = Some (BlockedOnNotification y)" using w[of x] by auto
    then have x: "signalled b m (f(x \<mapsto> Structures_A.Running), e, g(x \<mapsto> b))" by (intro wake) auto
    have "\<lbrace>\<lambda>s. mail s = m\<rbrace> update_waiting_ntfn n q bt b \<lbrace>\<lambda>_ s. signalled b m (mail s)\<rbrace>"
      unfolding update_waiting_ntfn_def Cons
      apply simp
      apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. mail s = m"], wp)
      apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. mail s = (f(x \<mapsto> Structures_A.Running), e, g)"])
       apply (rule hoare_weaken_pre, rule state_mail, simp add: mail_def fe fun_upd_def)
      apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. mail s = (f(x \<mapsto> Structures_A.Running), e, g(x \<mapsto> b))"])
       apply (rule hoare_weaken_pre, rule badge_set, simp add: mail_def fun_upd_def)
      apply (rule hoare_weaken_pre, wp, simp add: x)
      done
    then show ?thesis by (rule hoare_weaken_pre) (simp add: m)
  qed
  have bound: "\<lbrace>\<lambda>s. s = s0\<rbrace> do cancel_ipc x; set_thread_state x Structures_A.Running;
        as_user x $ setRegister AARCH64_A.badge_register b; possible_switch_to x od \<lbrace>\<lambda>_ s. signalled b m (mail s)\<rbrace>"
    if x: "f x = Some (BlockedOnReceive ep d)" for x ep d
  proof -
    let ?same = "\<lambda>e'. \<forall>p q. e' p = Some (SendEP q) \<longleftrightarrow> e p = Some (SendEP q)"
    have q: "\<exists>q. e ep = Some (RecvEP q)" using waits_in_queue[OF inv] x parts by simp
    have a: "\<lbrace>\<lambda>s. s = s0\<rbrace> cancel_ipc x \<lbrace>\<lambda>_ s. \<exists>e'. ?same e' \<and> mail s = (f(x \<mapsto> Structures_A.Inactive), e', g)\<rbrace>"
      unfolding cancel_ipc_def
      apply (rule bind_wp_fwd[where Q'="\<lambda>y s. s = s0 \<and> y = BlockedOnReceive ep d"])
       apply (wpsimp wp: gts_wp)
       apply (use x parts(1) in \<open>auto simp: states_st\<close>)[1]
      apply (rule known(1), simp)
      apply (rule hoare_weaken_pre, rule cancel_waiting_mail)
      apply (simp add: q m fe)
      done
    have b: "\<lbrace>\<lambda>s. \<exists>e'. ?same e' \<and> mail s = (f(x \<mapsto> Structures_A.Inactive), e', g)\<rbrace> set_thread_state x Structures_A.Running
        \<lbrace>\<lambda>_ s. \<exists>e'. ?same e' \<and> mail s = (f(x \<mapsto> Structures_A.Running), e', g)\<rbrace>"
      by (rule hoare_weaken_pre, rule state_mail) (auto simp: mail_def)
    have c: "\<lbrace>\<lambda>s. \<exists>e'. ?same e' \<and> mail s = (f(x \<mapsto> Structures_A.Running), e', g)\<rbrace> as_user x (setRegister AARCH64_A.badge_register b)
        \<lbrace>\<lambda>_ s. \<exists>e'. ?same e' \<and> mail s = (f(x \<mapsto> Structures_A.Running), e', g(x \<mapsto> b))\<rbrace>"
      by (rule hoare_weaken_pre, rule badge_set) (auto simp: mail_def)
    show ?thesis
      apply (rule bind_wp_fwd, rule a)
      apply (simp only: K_bind_def fun_app_def)
      apply (rule bind_wp_fwd, rule b)
      apply (rule bind_wp_fwd, rule c)
      apply (rule hoare_weaken_pre, wp)
      apply (auto intro!: wake[OF x])
      done
  qed
  show "\<lbrace>\<lambda>s. s = s0\<rbrace> send_signal n b \<lbrace>\<lambda>_ s. signalled b m (mail s)\<rbrace>"
    unfolding send_signal_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>k s. s = s0 \<and> ko_at (kernel_object.Notification k) n s0"])
     apply (wpsimp wp: get_simple_ko_wp)
    apply (rule known(1))
    apply (rename_tac k, case_tac "ntfn_obj k"; simp)
      apply (case_tac "ntfn_bound_tcb k"; simp add: quiet)
      apply (rename_tac x)
      apply (rule_tac Q'="\<lambda>y s. s = s0 \<and> f x = Some y" in bind_wp_fwd)
       apply (wpsimp wp: gts_wp)
       apply (use parts(1) in \<open>auto simp: states_st\<close>)[1]
      apply (rule known(1))
      apply (rename_tac y, case_tac y; simp add: receive_blocked_def quiet)
      apply (rule bound[simplified], assumption)
     apply (rule waiting)
     apply (use waits_for_signal[OF inv] parts(1) in blast)
    apply (rule quiet)
    done
qed

lemma signalled_messages:
  assumes "signalled b m m'"
  shows "messages m' = messages m"
    and "waits_at m x p \<Longrightarrow> \<not> waits_at m' x p \<Longrightarrow> badge_held m' x = Some b"
    and "state_in m t \<in> {Some Structures_A.Restart, Some Structures_A.Running} \<Longrightarrow> state_in m' t = state_in m t"
    and "in_queue m' x \<longleftrightarrow> in_queue m x"
proof -
  consider "m' = m" | f e g y z e' where "m = (f, e, g)" "m' = (f(y \<mapsto> Structures_A.Running), e', g(y \<mapsto> b))"
      "f y = Some z" "(\<exists>ep d. z = BlockedOnReceive ep d) \<or> (\<exists>n. z = BlockedOnNotification n)"
      "\<And>p q. e' p = Some (SendEP q) \<longleftrightarrow> e p = Some (SendEP q)" "\<not> in_queue (f, e, g) y"
    using assms unfolding signalled_def by blast
  then have "messages m' = messages m \<and> (waits_at m x p \<longrightarrow> \<not> waits_at m' x p \<longrightarrow> badge_held m' x = Some b)
    \<and> (state_in m t \<in> {Some Structures_A.Restart, Some Structures_A.Running} \<longrightarrow> state_in m' t = state_in m t)
    \<and> (in_queue m' x \<longleftrightarrow> in_queue m x)"
  proof cases
    case 2
    have "messages m' = messages m"
      unfolding 2(1,2) same_senders(1)[OF 2(5), where g'=g] by (rule messages_state[OF 2(6)])
    then show ?thesis using 2(3-5) unfolding 2(1,2) by (auto split: if_splits)
  qed simp
  then show "messages m' = messages m" "waits_at m x p \<Longrightarrow> \<not> waits_at m' x p \<Longrightarrow> badge_held m' x = Some b"
    "state_in m t \<in> {Some Structures_A.Restart, Some Structures_A.Running} \<Longrightarrow> state_in m' t = state_in m t"
    "in_queue m' x \<longleftrightarrow> in_queue m x" by blast+
qed

lemma signal_half:
  assumes H: "H (NotificationCap n b R)" "AllowWrite \<in> R"
  shows "\<lbrace>\<lambda>s. mail s = m \<and> invs s \<and> state_in m t \<in> {Some Structures_A.Restart, Some Structures_A.Running}\<rbrace>
    send_signal n b \<lbrace>\<lambda>_ s. half H t m (mail s)\<rbrace>"
proof (rule validI, elim conjE)
  fix s r s' assume m: "mail s = m" and inv: "invs s" and t: "state_in m t \<in> {Some Structures_A.Restart, Some Structures_A.Running}"
    and step: "(r, s') \<in> fst (send_signal n b s)"
  have e: "signalled b m (mail s')" by (rule use_valid[OF step send_signal_effect]) (simp add: m inv)
  have "\<not> in_queue m t" using not_queued[of "states s" "endpoints s" "badges s"] queues_from_invs[OF inv] t m by (auto simp: mail_def)
  then show "half H t m (mail s')"
    unfolding half_def woken_def using signalled_messages[OF e] H by blast
qed

section \<open>Receiving\<close>

text \<open>What \<open>t\<close> does to its own badge register, and to its own state while it is in no queue, is free.\<close>

lemma own_badge: "effect H t (f, e, g) (f, e, g(t := v)) \<longleftrightarrow> True"
  unfolding effect_def woken_def by auto

lemma own_state:
  assumes "\<not> in_queue (f, e, g) t" "\<And>p q. e' p = Some (SendEP q) \<longleftrightarrow> e p = Some (SendEP q)"
  shows "effect H t (f, e, g) (f(t := v), e', g)"
proof -
  have "messages (f(t := v), e', g) = messages (f, e, g)"
    unfolding same_senders(1)[OF assms(2), where g'=g] by (rule messages_state[OF assms(1)])
  moreover have "woken H t (f, e, g) (f(t := v), e', g)"
    unfolding woken_def by (intro allI impI, elim conjE) simp
  ultimately show ?thesis by (simp add: effect_def)
qed

lemma messages_take:
  assumes ok: "queues_ok (f, e, g)" and q: "e ep = Some (SendEP (x # xs))"
    and e': "e' = e(ep \<mapsto> (case xs of [] \<Rightarrow> IdleEP | _ \<Rightarrow> SendEP xs))"
  shows "messages (f(x := v), e', g') = (messages (f, e, g))(ep := tl (messages (f, e, g) ep))"
proof
  fix p
  have x: "\<exists>d. f x = Some (BlockedOnSend ep d)" "x \<notin> set xs" using ok q by fastforce+
  show "messages (f(x := v), e', g') p = ((messages (f, e, g))(ep := tl (messages (f, e, g) ep))) p"
  proof (cases "p = ep")
    case True
    then show ?thesis using q x(2) by (auto simp: e' split: list.splits)
  next
    case False
    have "x \<notin> set q'" if "e p = Some (SendEP q')" for q' using ok that x(1) False by fastforce
    then show ?thesis using False by (auto simp: e' split: option.splits endpoint.splits)
  qed
qed

lemma receive_effect:
  assumes H: "H (EndpointCap ep b R)" "AllowRead \<in> R"
  shows "\<lbrace>\<lambda>s. mail s = m \<and> queues_ok m \<and> state_in m t \<in> {Some Structures_A.Restart, Some Structures_A.Running}\<rbrace>
    receive_ipc t (EndpointCap ep b R) blocking \<lbrace>\<lambda>_ s. effect H t m (mail s)\<rbrace>"
proof (rule pointwise, elim conjE)
  fix s0 assume m: "mail s0 = m" and ok0: "queues_ok m" and t0: "state_in m t \<in> {Some Structures_A.Restart, Some Structures_A.Running}"
  obtain f e g where fe: "m = (f, e, g)" by (cases m)
  have parts: "states s0 = f" "endpoints s0 = e" "badges s0 = g" using m fe by (auto simp: mail_def)
  have t: "f t = Some Structures_A.Restart \<or> f t = Some Structures_A.Running" using t0 by (auto simp: fe)
  have ok: "queues_ok (f, e, g)" using ok0 fe by simp
  have free: "\<not> in_queue (f, e, g) t" by (rule not_queued[OF ok]) (use t in auto)
  have take: "effect H t m (f(x \<mapsto> y), e', g(t \<mapsto> sender_badge d))"
    if q: "e ep = Some (SendEP (x # xs))" and e': "e' = e(ep \<mapsto> (case xs of [] \<Rightarrow> IdleEP | _ \<Rightarrow> SendEP xs))"
      and x: "f x = Some (BlockedOnSend ep d)" for x xs e' d y
  proof -
    have "taken_by H t m (f(x \<mapsto> y), e', g(t \<mapsto> sender_badge d))"
      unfolding taken_by_def fe messages_take[OF ok q e'] using H q x
      by (intro exI[where x=ep] exI[where x=b] exI[where x=R]) auto
    moreover have "woken H t m (f(x \<mapsto> y), e', g(t \<mapsto> sender_badge d))"
      unfolding woken_def fe using x by auto
    ultimately show ?thesis by (simp add: effect_def)
  qed
  have complete: "\<lbrace>\<lambda>s. s = s0\<rbrace> complete_signal n t \<lbrace>\<lambda>_ s. effect H t m (mail s)\<rbrace>" for n
    unfolding complete_signal_def
    by (wpsimp wp: badge_set get_simple_ko_wp) (simp add: parts fe own_badge)
  have wait: "\<lbrace>\<lambda>s. s = s0\<rbrace> do set_thread_state t (BlockedOnReceive ep d); set_simple_ko kernel_object.Endpoint ep (RecvEP q) od
      \<lbrace>\<lambda>_ s. effect H t m (mail s)\<rbrace>" if "\<And>q. e ep \<noteq> Some (SendEP q)" for d q
    apply (rule hoare_weaken_pre, wp state_parts endpoint_mail)
    apply (simp only: parts fe)
    apply (rule own_state[OF free], use that in auto)
    done
  show "\<lbrace>\<lambda>s. s = s0\<rbrace> receive_ipc t (EndpointCap ep b R) blocking \<lbrace>\<lambda>_ s. effect H t m (mail s)\<rbrace>"
    unfolding receive_ipc_def
    apply simp
    apply (rule bind_wp_fwd[where Q'="\<lambda>k s. s = s0 \<and> e ep = Some k"])
     apply (wpsimp wp: get_simple_ko_wp)
     apply (use parts(2) in \<open>auto simp: endpoints_def obj_at_def\<close>)[1]
    apply (rename_tac k)
    apply (rule_tac Q'="\<lambda>_ s. s = s0 \<and> e ep = Some k" in bind_wp_fwd, wpsimp)
    apply (rename_tac nt)
    apply (rule_tac Q'="\<lambda>_ s. s = s0 \<and> e ep = Some k" in bind_wp_fwd, (case_tac nt; wpsimp wp: get_simple_ko_wp))
    apply (rename_tac nn)
    apply (rule known(1))
    apply (rule hoare_if, rule complete)
    apply (case_tac k; simp)
      apply (cases blocking; simp)
       apply (rule wait[unfolded K_bind_def], simp)
      apply (rule hoare_weaken_pre, unfold do_nbrecv_failed_transfer_def, wp badge_set)
      apply (simp add: parts fe own_badge)
      apply (rename_tac q)
     apply (subgoal_tac "q \<noteq> []")
      prefer 2 using ok apply fastforce
     apply (case_tac q; simp)
     apply (rename_tac x xs)
     apply (subgoal_tac "\<exists>d. f x = Some (BlockedOnSend ep d)")
      prefer 2 using ok apply fastforce
     apply (elim exE, rename_tac d)
     apply (rule_tac Q'="\<lambda>_ s. mail s = (f, e(ep \<mapsto> (case xs of [] \<Rightarrow> IdleEP | _ \<Rightarrow> SendEP xs)), g)" in bind_wp_fwd)
      apply (rule hoare_weaken_pre, rule endpoint_mail, simp add: parts fun_upd_def split: list.split)
     apply (rule_tac Q'="\<lambda>y s. mail s = (f, e(ep \<mapsto> (case xs of [] \<Rightarrow> IdleEP | _ \<Rightarrow> SendEP xs)), g) \<and> y = BlockedOnSend ep d" in bind_wp_fwd)
      apply (wpsimp wp: gts_wp)
      apply (auto simp: states_st mail_def)[1]
     apply (rule hoare_gen_asm_conj)
     apply (simp split del: if_split)
     apply (rule_tac Q'="\<lambda>_ s. mail s = (f, e(ep \<mapsto> (case xs of [] \<Rightarrow> IdleEP | _ \<Rightarrow> SendEP xs)), g(t \<mapsto> sender_badge d))" in bind_wp_fwd)
      apply (rule hoare_weaken_pre, rule transfer_mail, simp add: mail_def fun_upd_def)
     apply (case_tac "sender_is_call d"; simp only: if_True if_False)
      apply (case_tac "sender_can_grant d \<or> sender_can_grant_reply d"; simp only: if_True if_False)
       apply (rule hoare_weaken_pre, wp caller_mail, simp only: mail_def prod.inject, elim conjE, (simp only:)?, rule take, assumption, rule refl, assumption)
      apply (rule hoare_weaken_pre, wp state_mail, simp only: mail_def prod.inject, elim conjE, (simp only:)?, rule take, assumption, rule refl, assumption)
     apply (rule hoare_weaken_pre, wp state_mail, simp only: mail_def prod.inject, elim conjE, (simp only:)?, rule take, assumption, rule refl, assumption)
    apply (cases blocking; simp)
     apply (rule wait[unfolded K_bind_def], simp)
    apply (rule hoare_weaken_pre, wp badge_set)
    apply (simp add: parts fe own_badge)
    done
qed

lemma receive_signal_effect:
  "\<lbrace>\<lambda>s. mail s = m \<and> queues_ok m \<and> state_in m t \<in> {Some Structures_A.Restart, Some Structures_A.Running}\<rbrace>
    receive_signal t (NotificationCap n b R) blocking \<lbrace>\<lambda>_ s. effect H t m (mail s)\<rbrace>"
proof (rule pointwise, elim conjE)
  fix s0 assume m: "mail s0 = m" and ok0: "queues_ok m" and t0: "state_in m t \<in> {Some Structures_A.Restart, Some Structures_A.Running}"
  obtain f e g where fe: "m = (f, e, g)" by (cases m)
  have parts: "states s0 = f" "endpoints s0 = e" "badges s0 = g" using m fe by (auto simp: mail_def)
  have free: "\<not> in_queue (f, e, g) t" by (rule not_queued) (use ok0 t0 fe in auto)
  have st: "effect H t m (f(t \<mapsto> y), e, g)" for y unfolding fe by (rule own_state[OF free refl])
  show "\<lbrace>\<lambda>s. s = s0\<rbrace> receive_signal t (NotificationCap n b R) blocking \<lbrace>\<lambda>_ s. effect H t m (mail s)\<rbrace>"
    unfolding receive_signal_def do_nbrecv_failed_transfer_def
    by (wpsimp wp: state_mail badge_set get_simple_ko_wp) (auto simp: parts st, auto simp: fe own_badge)
qed

section \<open>Replying\<close>

text \<open>
  An answer goes to a thread that waits for one, and that thread is in no queue. So the messages
  stay as they are, and so do the threads that wait for one.
\<close>

definition calm_mail :: "obj_ref \<Rightarrow> mail \<Rightarrow> mail \<Rightarrow> bool" where
  "calm_mail t m m' \<longleftrightarrow> messages m' = messages m \<and> (\<forall>x p. waits_at m' x p = waits_at m x p) \<and> state_in m' t = state_in m t"

lemma delete_reply_mail:
  "\<lbrace>\<lambda>s. P (mail s) \<and> (\<exists>r m R. caps_of_state s slot = Some (ReplyCap r m R) \<or> caps_of_state s slot = Some NullCap)\<rbrace>
   cap_delete_one slot \<lbrace>\<lambda>_ s. P (mail s)\<rbrace>"
  unfolding cap_delete_one_def
  apply (rule bind_wp[OF _ get_cap_sp])
  apply (rule_tac S="\<exists>r m R. cap = ReplyCap r m R \<or> cap = NullCap" in hoare_gen_asm_spec)
   apply (clarsimp simp: cte_wp_at_caps_of_state)
  apply (elim exE disjE; simp)
   apply (wpsimp simp: is_final_cap_def)+
  done

lemma answered_mail:
  assumes "\<not> in_queue (f, e, g) r" "\<And>ep d. f r \<noteq> Some (BlockedOnReceive ep d)" "r \<noteq> t"
    and "but_badge r s = (f(r \<mapsto> y), e, g')" "\<And>ep d. y \<noteq> BlockedOnReceive ep d"
  shows "calm_mail t (f, e, g) (mail s)"
proof -
  obtain g'' where s: "mail s = (f(r \<mapsto> y), e, g'')" using assms(4) by (simp add: mail_def but_badge_def)
  have "messages (mail s) = messages (f, e, g)" unfolding s using messages_state[of f e g'' r "Some y" g] assms(1) by simp
  then show ?thesis unfolding calm_mail_def s using assms(2,3,5) by auto
qed

lemma reply_calm:
  "\<lbrace>\<lambda>s. mail s = m \<and> queues_ok m \<and> state_in m t \<in> {Some Structures_A.Restart, Some Structures_A.Running} \<and> (\<exists>R. caps_of_state s slot = Some (ReplyCap r False R))\<rbrace>
   do_reply_transfer q r slot False \<lbrace>\<lambda>_ s. calm_mail t m (mail s)\<rbrace>"
proof (rule pointwise, elim conjE)
  let ?reply = "\<lambda>s :: det_state. \<exists>r m R. caps_of_state s slot = Some (ReplyCap r m R) \<or> caps_of_state s slot = Some NullCap"
  fix s0 assume m: "mail s0 = m" and ok0: "queues_ok m" and t0: "state_in m t \<in> {Some Structures_A.Restart, Some Structures_A.Running}"
    and cap: "\<exists>R. caps_of_state s0 slot = Some (ReplyCap r False R)"
  obtain f e g where fe: "m = (f, e, g)" by (cases m)
  have parts: "states s0 = f" "endpoints s0 = e" "badges s0 = g" using m fe by (auto simp: mail_def)
  have t: "f t = Some Structures_A.Restart \<or> f t = Some Structures_A.Running" using t0 by (auto simp: fe)
  have ok: "queues_ok (f, e, g)" using ok0 fe by simp
  have caps: "do_ipc_transfer q None 0 False r \<lbrace>?reply\<rbrace>"
    using transfer_view[where Q="\<lambda>(caps, _). \<exists>r m R. caps slot = Some (ReplyCap r m R) \<or> caps slot = Some NullCap", of q None 0 r]
    by (simp add: view_def)
  have fault: "handle_fault_reply k r l w \<lbrace>\<lambda>s. P (but_badge r s)\<rbrace>" for k l w P
    by (cases k; wpsimp wp: writing_mail(1) simp: AARCH64_A.handle_arch_fault_reply_def)
  have reset: "thread_set (tcb_fault_update k) r \<lbrace>\<lambda>s. P (but_badge r s)\<rbrace>" for k P by (rule mail_but_badge) wp
  have delete: "\<lbrace>\<lambda>s. P (but_badge r s) \<and> ?reply s\<rbrace> cap_delete_one slot \<lbrace>\<lambda>_ s. P (but_badge r s)\<rbrace>" for P
    using delete_reply_mail[where P="\<lambda>(f, e, b). P (f, e, b(r := None))"] by (simp add: mail_def but_badge_def)
  have turn: "\<lbrace>\<lambda>s. but_badge r s = (f, e, g(r := None))\<rbrace> set_thread_state r y
      \<lbrace>\<lambda>_ s. but_badge r s = (f(r \<mapsto> y), e, g(r := None))\<rbrace>" for y
    by (rule hoare_weaken_pre, rule state_mail[where P="\<lambda>(f', e', b). (f', e', b(r := None)) = (f(r \<mapsto> y), e, g(r := None))", unfolded mail_def prod.case, folded but_badge_def])
       (auto simp: but_badge_def)
  have switch: "possible_switch_to x \<lbrace>\<lambda>s. P (but_badge r s)\<rbrace>" for x P by (rule mail_but_badge) wp
  have give: "\<lbrace>\<lambda>s. s = s0\<rbrace> do_ipc_transfer q None 0 False r \<lbrace>\<lambda>_ s. but_badge r s = (f, e, g(r := None)) \<and> ?reply s\<rbrace>"
    apply (rule hoare_weaken_pre)
     apply (rule hoare_vcg_conj_lift[OF _ caps])
     apply (rule hoare_strengthen_post, rule transfer_mail[where P="\<lambda>m. m = (f, e, g(r \<mapsto> 0))"])
     apply (simp add: mail_def but_badge_def)
    using cap by (auto simp: parts)
  show "\<lbrace>\<lambda>s. s = s0\<rbrace> do_reply_transfer q r slot False \<lbrace>\<lambda>_ s. calm_mail t m (mail s)\<rbrace>"
  proof (cases "f r = Some BlockedOnReply")
    case False
    then show ?thesis unfolding do_reply_transfer_def
      apply -
      apply (rule bind_wp[OF _ gts_sp])
      apply (rule bind_wp[OF _ assert_sp])
      apply (rule hoare_assume_pre)
      apply (auto simp: st_tcb_at_def obj_at_def states_def get_tcb_def parts(1)[symmetric])
      done
  next
    case True
    have r: "r \<noteq> t" "\<And>ep d. f r \<noteq> Some (BlockedOnReceive ep d)" "\<not> in_queue (f, e, g) r"
      using True t not_queued[OF ok, of r] by auto
    have end': "calm_mail t m (mail s)" if "but_badge r s = (f(r \<mapsto> y), e, g(r := None))" "\<And>ep d. y \<noteq> BlockedOnReceive ep d" for s y
      unfolding fe by (rule answered_mail[OF r(3,2,1) that])
    show ?thesis
      unfolding do_reply_transfer_def
      apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. s = s0"], wpsimp)
      apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. s = s0"], wpsimp)
      apply (simp only: K_bind_def)
      apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. s = s0"], wpsimp wp: thread_get_wp')
      apply (rename_tac k, case_tac k; simp only: option.case)
       apply (rule hoare_strengthen_post[where Q'="\<lambda>_ s. but_badge r s = (f(r \<mapsto> Structures_A.Running), e, g(r := None))"])
        apply (rule bind_wp_fwd, rule give)
        apply (wp switch turn delete)
        apply simp
       apply (rule end', assumption, simp)
      apply (rule hoare_strengthen_post[where Q'="\<lambda>_ s. \<exists>y \<in> {Structures_A.Restart, Structures_A.Inactive}. but_badge r s = (f(r \<mapsto> y), e, g(r := None))"])
       apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. but_badge r s = (f, e, g(r := None))"])
        apply (rule hoare_weaken_pre, rule delete)
        using cap apply (auto simp: but_badge_def parts)[1]
       apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. but_badge r s = (f, e, g(r := None))"], wpsimp)
       apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. but_badge r s = (f, e, g(r := None))"], wpsimp)
       apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. but_badge r s = (f, e, g(r := None))"], wpsimp)
       apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. but_badge r s = (f, e, g(r := None))"], rule fault)
       apply (rename_tac restart)
       apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. but_badge r s = (f, e, g(r := None))"], rule reset)
       apply (rule_tac Q'="\<lambda>_ s. but_badge r s = (f(r \<mapsto> (if restart then Structures_A.Restart else Structures_A.Inactive)), e, g(r := None))" in bind_wp_fwd)
        apply (rule turn)
       apply (rule_tac Q'="\<lambda>_ s. but_badge r s = (f(r \<mapsto> (if restart then Structures_A.Restart else Structures_A.Inactive)), e, g(r := None))" in hoare_strengthen_post)
        apply (wpsimp wp: switch)
       apply auto[1]
      apply (auto intro: end')
      done
  qed
qed

lemma handle_reply_calm:
  "\<lbrace>\<lambda>s. s = st \<and> queues_ok (mail st) \<and> state_in (mail st) (cur_thread st) \<in> {Some Structures_A.Restart, Some Structures_A.Running} \<and> may_answer st\<rbrace>
   handle_reply \<lbrace>\<lambda>_ s. calm_mail (cur_thread st) (mail st) (mail s)\<rbrace>"
  unfolding handle_reply_def
  apply (rule bind_wp_fwd[where Q'="\<lambda>t s. s = st \<and> t = cur_thread st \<and> queues_ok (mail st)
      \<and> state_in (mail st) (cur_thread st) \<in> {Some Structures_A.Restart, Some Structures_A.Running} \<and> may_answer st"], wpsimp)
  apply (rule bind_wp[OF _ get_cap_sp])
  apply (case_tac caller_cap; simp; (solves \<open>wpsimp simp: calm_mail_def\<close>)?)
  apply (rename_tac caller master R)
  apply (case_tac master; simp)
  apply (rule_tac S="AllowGrant \<notin> R" in hoare_gen_asm_spec)
   apply (auto simp: may_answer_def cte_wp_at_caps_of_state)[1]
  apply simp
  apply (rule hoare_weaken_pre, rule reply_calm)
  apply (auto simp: cte_wp_at_caps_of_state)
  done

section \<open>Faults\<close>

lemma fault_half:
  assumes flat: "\<And>c. can_use st t c \<Longrightarrow> \<not> is_cnode_cap c"
    and ok: "queues_ok (mail st)" "state_in (mail st) t \<in> {Some Structures_A.Restart, Some Structures_A.Running}"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_fault t k \<lbrace>\<lambda>_ s. half (can_use st t) t (mail st) (mail s)\<rbrace>"
proof -
  let ?H = "can_use st t" and ?m = "mail st"
  obtain f e g where fe: "mail st = (f, e, g)" by (cases "mail st")
  have parts: "states st = f" "endpoints st = e" "badges st = g" using fe by (auto simp: mail_def)
  have free: "\<not> in_queue (f, e, g) t" by (rule not_queued) (use ok fe in auto)
  have send: "\<lbrace>\<lambda>s. s = st\<rbrace> do thread_set (tcb_fault_update h) t; send_ipc True True b gp True t ep od
      \<lbrace>\<lambda>_ s. half ?H t ?m (mail s)\<rbrace>" if "?H (EndpointCap ep b R)" "AllowWrite \<in> R" "may_answer_to R" for ep b R h gp
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. mail s = ?m"], wpsimp)
    apply (simp only: K_bind_def)
    apply (rule hoare_weaken_pre, rule send_half[where H="?H", OF that(1,2)], rule that(3))
    using ok by simp
  have double: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_double_fault t x y \<lbrace>\<lambda>_ s. half ?H t ?m (mail s)\<rbrace>" for x y
    unfolding handle_double_fault_def
    apply (wpsimp wp: state_mail)
    unfolding fe parts half_def woken_def using messages_state[OF free] by auto
  have "\<lbrace>\<lambda>s. s = st\<rbrace> send_fault_ipc t k \<lbrace>\<lambda>_ s. half ?H t ?m (mail s)\<rbrace>, \<lbrace>\<lambda>_ s. s = st\<rbrace>"
    unfolding send_fault_ipc_def Let_def cap_fault_on_failure_def fun_app_def
    apply (rule bindE_wp_fwd[where Q'="\<lambda>_ s. s = st"], wpsimp wp: thread_get_wp')
    apply (rule bindE_wp_fwd[where Q'="\<lambda>c s. s = st \<and> ?H c"])
     apply (rule handleE'_wp[where F="\<lambda>_ s. s = st"])
      apply wpsimp
     apply (rule own_lookup(1)[OF flat], assumption)
    apply (rule known(2))
    apply (rename_tac cap, case_tac cap; simp split del: if_split; (solves wpsimp)?)
    apply (split if_split, intro conjI impI)
     apply (simp add: liftE_validE)
     apply (rule send[unfolded K_bind_def], assumption, simp, blast)
    apply wpsimp
    done
  then show ?thesis
    unfolding handle_fault_def
    apply -
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. s = st"], wpsimp)
    apply (rule bind_wp_fwd, rule catch_wp[OF double], assumption)
    apply wpsimp
    done
qed

section \<open>One request of a domain\<close>

context Arch begin

lemma vm_fault_mail:
  "\<lbrace>\<lambda>s. mail s = m \<and> view s = v\<rbrace> handle_vm_fault t f \<lbrace>\<lambda>_ s. mail s = m \<and> view s = v\<rbrace>, \<lbrace>\<lambda>_ s. mail s = m \<and> view s = v\<rbrace>"
proof -
  have machine: "do_machine_op x \<lbrace>\<lambda>s. mail s = m \<and> view s = v\<rbrace>" for x by (rule hoare_vcg_conj_lift; wp)
  have read: "as_user t getRestartPC \<lbrace>\<lambda>s. mail s = m \<and> view s = v\<rbrace>" by (rule as_user_inv, rule getRestartPC_inv)
  show ?thesis unfolding handle_vm_fault_def by (cases f; wpsimp wp: machine read)
qed

lemma hypervisor_fault_mail:
  assumes fault: "\<And>g. \<lbrace>\<lambda>s. mail s = m \<and> view s = v\<rbrace> handle_fault t g \<lbrace>\<lambda>_. R\<rbrace>"
  shows "\<lbrace>\<lambda>s. mail s = m \<and> view s = v\<rbrace> handle_hypervisor_fault t f \<lbrace>\<lambda>_. R\<rbrace>"
proof (cases f)
  case (ARMVCPUFault hsr)
  have machine: "do_machine_op x \<lbrace>\<lambda>s. mail s = m \<and> view s = v\<rbrace>" for x by (rule hoare_vcg_conj_lift; wp)
  have "\<lbrace>\<lambda>s. mail s = m \<and> view s = v\<rbrace> do_machine_op getESR >>= (\<lambda>esr. handle_fault t (g esr)) \<lbrace>\<lambda>_. R\<rbrace>" for g
    by (rule bind_wp_fwd, rule machine, rule fault)
  then show ?thesis unfolding ARMVCPUFault by (simp add: fault)
qed

end

lemma calm_effect: "calm_mail t m0 m \<Longrightarrow> effect H t m m' \<Longrightarrow> effect H t m0 m'"
  unfolding calm_mail_def effect_def sent_def taken_by_def woken_def by simp

lemma effect_mono: "effect H t m m' \<Longrightarrow> (\<And>c. H c \<Longrightarrow> H' c) \<Longrightarrow> effect H' t m m'"
  unfolding effect_def sent_def taken_by_def woken_def by blast

lemma own_view: "view s = view s' \<Longrightarrow> can_use s = can_use s'"
  by (simp add: can_use_def view_def fun_eq_iff)

lemma caller_slot:
  assumes "invs s" "tcb_at t s"
  shows "\<exists>r m R. caps_of_state s (t, tcb_cnode_index 3) = Some (ReplyCap r m R)
    \<or> caps_of_state s (t, tcb_cnode_index 3) = Some NullCap"
proof -
  obtain tcb where tcb: "kheap s t = Some (TCB tcb)" using assms(2) by (auto simp: obj_at_def is_tcb split: kernel_object.splits)
  obtain c where c: "caps_of_state s (t, tcb_cnode_index 3) = Some c"
    using tcb_at_cte_at[OF assms(2), of "tcb_cnode_index 3"] by (auto simp: cte_wp_at_caps_of_state tcb_cap_cases_def)
  from tcb_cap_valid_caps_of_stateD[OF c invs_valid_objs[OF assms(1)]] have "is_reply_cap c \<or> c = NullCap"
    using assms(2) tcb by (cases "tcb_state tcb") (auto simp: tcb_cap_valid_def tcb_cap_cases_def pred_tcb_at_def obj_at_def is_tcb)
  then show ?thesis using c by (auto simp: is_cap_simps)
qed

lemma forget_mail:
  "\<lbrace>\<lambda>s. P (mail s) \<and> invs s \<and> tcb_at t s\<rbrace> delete_caller_cap t \<lbrace>\<lambda>_ s. P (mail s)\<rbrace>"
  unfolding delete_caller_cap_def
  by (rule hoare_weaken_pre, rule delete_reply_mail) (use caller_slot in blast)

lemma active_state: "ct_active s \<Longrightarrow> state_in (mail s) (cur_thread s) \<in> {Some Structures_A.Restart, Some Structures_A.Running}"
  by (auto simp: ct_in_state_def st_tcb_at_def obj_at_def mail_def states_def get_tcb_def)

lemma waits_effect:
  assumes flat: "\<And>c. can_use st (cur_thread st) c \<Longrightarrow> \<not> is_cnode_cap c" and inv: "invs st"
    and t: "state_in (mail st) (cur_thread st) \<in> {Some Structures_A.Restart, Some Structures_A.Running}"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_recv blocking \<lbrace>\<lambda>_ s. effect (can_use st (cur_thread st)) (cur_thread st) (mail st) (mail s)\<rbrace>"
proof -
  let ?t = "cur_thread st" and ?H = "can_use st (cur_thread st)" and ?m = "mail st"
  let ?good = "\<lambda>s. effect ?H ?t ?m (mail s)"
  note ok = queues_from_invs[OF inv]
  have fault: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_fault ?t f \<lbrace>\<lambda>_. ?good\<rbrace>" for f
    by (rule hoare_strengthen_post, rule fault_half[OF flat ok t], assumption, erule half_effect)
  have wait: "\<lbrace>\<lambda>s. s = st\<rbrace> delete_caller_cap ?t >>= (\<lambda>_. receive_ipc ?t (EndpointCap ep b R) blocking) \<lbrace>\<lambda>_. ?good\<rbrace>"
    if "?H (EndpointCap ep b R)" "AllowRead \<in> R" for ep b R
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. mail s = ?m"])
     apply (rule hoare_weaken_pre, rule forget_mail)
     apply (simp add: inv tcb_at_invs)
    apply (rule hoare_weaken_pre, rule receive_effect[where H="?H", OF that])
    using ok t by simp
  have signal: "\<lbrace>\<lambda>s. s = st\<rbrace> receive_signal ?t (NotificationCap n b R) blocking \<lbrace>\<lambda>_. ?good\<rbrace>" for n b R
    by (rule hoare_weaken_pre, rule receive_signal_effect) (use ok t in simp)
  show ?thesis
    unfolding handle_recv_def Let_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>t s. s = st \<and> t = ?t"], wpsimp)
    apply (rename_tac t, case_tac "t \<noteq> ?t", simp, simp only: not_not simp_thms)
    apply (rule bind_wp_fwd[where Q'="\<lambda>ptr s. s = st"], wpsimp wp: user_getreg_inv)
    apply (rule catch_wp[where E="\<lambda>_ s. s = st"], rule fault)
    apply (subst fun_app_def, unfold cap_fault_on_failure_def)
    apply (rule handleE'_wp[where F="\<lambda>_ s. s = st"], wpsimp)
    apply (rule bindE_wp_fwd, rule own_lookup(1)[OF flat], assumption)
    apply (rule known(2))
    apply (rename_tac cap, case_tac cap; simp split del: if_split; (solves wpsimp)?)
     apply (rename_tac R, case_tac "AllowRead \<in> R"; simp)
      apply (rule wait, assumption, assumption)
     apply wpsimp
    apply (wpsimp wp: signal get_simple_ko_wp)
    done
qed

context
  fixes st :: det_state and aag :: "'a PAS" and C :: "'a set"
  assumes st: "einvs st" "ct_active st" "schact_is_rct st" and answer: "may_answer st"
    and plain: "plain_thread aag C (cur_thread st) (view st)"
begin

private abbreviation (input) "me \<equiv> cur_thread st"
private abbreviation (input) "H \<equiv> can_use st (cur_thread st)"
private abbreviation (input) "good s \<equiv> effect H me (mail st) (mail s)"
private abbreviation (input) "good_half s \<equiv> half H me (mail st) (mail s)"

lemma request_facts:
  "invs st" "queues_ok (mail st)" "state_in (mail st) me \<in> {Some Structures_A.Restart, Some Structures_A.Running}"
  "\<not> in_queue (mail st) me" "\<And>c. H c \<Longrightarrow> \<not> is_cnode_cap c"
proof -
  show inv: "invs st" using st by simp
  show ok: "queues_ok (mail st)" by (rule queues_from_invs[OF inv])
  show t: "state_in (mail st) me \<in> {Some Structures_A.Restart, Some Structures_A.Running}" by (rule active_state[OF st(2)])
  show "\<not> in_queue (mail st) me" using not_queued[of "states st" "endpoints st" "badges st"] ok t by (auto simp: mail_def)
  show "\<And>c. H c \<Longrightarrow> \<not> is_cnode_cap c" by (rule plain_flat[OF plain])
qed

lemma invokes_half:
  "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking \<lbrace>\<lambda>_. good_half\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof -
  obtain f e g where fe: "mail st = (f, e, g)" by (cases "mail st")
  let ?m = "(f(me \<mapsto> Structures_A.Restart), e, g)"
  let ?R = "\<lambda>s. mail s = ?m \<and> cur_thread s = me"
  note facts = request_facts[unfolded fe]
  have homed: "good_half s" if "half H me ?m (mail s)" for s
    unfolding fe by (rule half_from[OF facts(4) that])
  show ?thesis
  proof (rule invocation_lift_current[where P=good_half and R="?R", OF _ st])
    show "good_half st" by (rule half_refl[OF request_facts(4)])
    show "finds_capabilities st \<or> (\<forall>f. \<lbrace>\<lambda>s. s = st\<rbrace> handle_fault me f \<lbrace>\<lambda>_. good_half\<rbrace>)"
      using fault_half[OF request_facts(5,2,3)] by blast
    show "\<lbrace>\<lambda>s. good_half s \<and> st_tcb_at ((=) Structures_A.Restart) me s\<rbrace> set_thread_state me Structures_A.Running \<lbrace>\<lambda>_. good_half\<rbrace>"
      by (rule hoare_weaken_pre, rule state_mail) (auto simp: states_st mail_def intro: half_running)
    show "\<lbrace>\<lambda>s. good_half s \<and> invs s\<rbrace> reply_from_kernel me x \<lbrace>\<lambda>_. good_half\<rbrace>" for x
    proof (rule validI, elim conjE)
      fix s r s' assume h: "good_half s" and step: "(r, s') \<in> fst (reply_from_kernel me x s)"
      have "reply_from_kernel me x \<lbrace>\<lambda>s'. but_badge me s' = but_badge me s\<rbrace>"
        unfolding reply_from_kernel_def by (wpsimp wp: writing_mail simp: split_def)
      from use_valid[OF step this refl] obtain b where "mail s' = (states s, endpoints s, (badges s)(me := b))"
        by (auto simp: but_badge_def mail_def) (metis fun_upd_triv fun_upd_upd)
      then show "good_half s'" using h half_badge[of H me "mail st" "states s" "endpoints s" "badges s" b] by (simp add: mail_def)
    qed
    show "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state me Structures_A.Restart \<lbrace>\<lambda>_. ?R\<rbrace>"
      by (rule hoare_weaken_pre, rule hoare_vcg_conj_lift[OF state_mail set_thread_state_ct]) (use fe in \<open>auto simp: mail_def\<close>)
    show "\<lbrace>\<lambda>s. einvs s \<and> simple_sched_action s \<and> valid_invocation i s \<and> ?R s\<rbrace>
        perform_invocation blocking calling i \<lbrace>\<lambda>_ s. good_half s \<and> invs s\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>" if "asks st i" for i
    proof (rule hoare_weaken_preE, rule with_invariants[where P="\<lambda>s. (einvs s \<and> simple_sched_action s \<and> valid_invocation i s \<and> ?R s) \<and> ct_active s"])
      have here: "state_in ?m me \<in> {Some Structures_A.Restart, Some Structures_A.Running}" by simp
      show "\<lbrace>\<lambda>s. (einvs s \<and> simple_sched_action s \<and> valid_invocation i s \<and> ?R s) \<and> ct_active s\<rbrace>
          perform_invocation blocking calling i \<lbrace>\<lambda>_. good_half\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
        using own_asks[OF plain that]
      proof (elim disjE exE conjE)
        fix ep b R assume i: "i = InvokeEndpoint ep b False (AllowGrantReply \<in> R)" and own: "H (EndpointCap ep b R)" "AllowWrite \<in> R"
        have send: "\<lbrace>\<lambda>s. mail s = ?m \<and> queues_ok ?m\<rbrace> send_ipc blocking calling b False (AllowGrantReply \<in> R) me ep \<lbrace>\<lambda>_. good_half\<rbrace>"
          by (rule hoare_strengthen_post[OF hoare_weaken_pre[OF send_half[where H=H and t=me and m="?m", OF own]]]) (use here in \<open>auto intro: homed\<close>)
        show ?thesis unfolding i
          apply simp
          apply (rule bind_wp_fwd[where Q'="\<lambda>t s. t = me \<and> mail s = ?m \<and> queues_ok ?m"])
           apply (wpsimp simp_del: queues_ok.simps, metis queues_from_invs)
          apply (rename_tac t, case_tac "t = me"; simp del: queues_ok.simps)
          apply (rule bind_wp_fwd, rule send)
          apply wpsimp
          done
      next
        fix n b R assume i: "i = InvokeNotification n b" and own: "H (NotificationCap n b R)" "AllowWrite \<in> R"
        have send: "\<lbrace>\<lambda>s. mail s = ?m \<and> invs s\<rbrace> send_signal n b \<lbrace>\<lambda>_. good_half\<rbrace>"
          by (rule hoare_strengthen_post[OF hoare_weaken_pre[OF signal_half[where H=H and t=me and m="?m", OF own]]]) (use here in \<open>auto intro: homed\<close>)
        show ?thesis unfolding i
          apply simp
          apply (rule bindE_wp_fwd[where Q'="\<lambda>_. good_half"])
           apply (simp only: liftE_validE)
           apply (rule hoare_weaken_pre, rule send, simp)
          apply wpsimp
          done
      qed
    qed (auto simp: ct_in_state_def mail_def states_st dest!: arg_cong[where f="\<lambda>m. fst m me"])
  qed
qed

lemma event_effect:
  assumes "ev \<noteq> event.Interrupt"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. good\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof -
  note facts = request_facts
  have fault: "\<lbrace>\<lambda>s. mail s = mail st \<and> view s = view st\<rbrace> handle_fault me f \<lbrace>\<lambda>_. good\<rbrace>" for f
  proof (rule pointwise, elim conjE)
    fix s0 assume s0: "mail s0 = mail st" "view s0 = view st"
    show "\<lbrace>\<lambda>s. s = s0\<rbrace> handle_fault me f \<lbrace>\<lambda>_. good\<rbrace>"
      using fault_half[of s0 me f] facts(2,3,5) unfolding own_view[OF s0(2)] s0(1)
      by (auto elim!: hoare_strengthen_post intro: half_effect)
  qed
  have first: "\<lbrace>\<lambda>s. s = st\<rbrace> gets cur_thread >>= g \<lbrace>\<lambda>_. good\<rbrace>"
    if "\<lbrace>\<lambda>s. mail s = mail st \<and> view s = view st\<rbrace> g me \<lbrace>\<lambda>_. good\<rbrace>" for g :: "obj_ref \<Rightarrow> (det_state, unit) nondet_monad"
    apply (rule bind_wp_fwd[where Q'="\<lambda>t s. s = st \<and> t = me"], wpsimp)
    apply (rule known(1), simp)
    apply (rule hoare_weaken_pre, rule that)
    by simp
  have unchanged: "good s" if "mail s = mail st" for s
    unfolding that by (rule half_effect[OF half_refl[OF facts(4)]])
  show ?thesis
  proof (cases ev)
    case (SyscallEvent call)
    have asks: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking \<lbrace>\<lambda>_. good\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>" for calling blocking
      by (rule hoare_strengthen_postE[OF invokes_half]) (auto intro: half_effect)
    note waits = waits_effect[OF facts(5,1,3)]
    note calm = handle_reply_calm[of st]
    have answers: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_reply \<lbrace>\<lambda>_. good\<rbrace>"
    proof (rule hoare_strengthen_post, rule hoare_weaken_pre, rule calm)
      fix s assume "calm_mail me (mail st) (mail s)"
      moreover have "effect H me (mail s) (mail s)" by (simp add: effect_def woken_def)
      ultimately show "good s" by (rule calm_effect)
    qed (use facts(2,3) answer in simp)
    have both: "\<lbrace>\<lambda>s. s = st\<rbrace> do handle_reply; handle_recv True od \<lbrace>\<lambda>_. good\<rbrace>"
    proof -
      have reply: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_reply \<lbrace>\<lambda>_ s. (calm_mail me (mail st) (mail s) \<and> untouched st me (me, tcb_cnode_index 3) s) \<and> invs s\<rbrace>"
        by (rule hoare_weaken_pre, rule hoare_vcg_conj_lift[OF hoare_vcg_conj_lift[OF calm handle_reply_untouched[OF st(2) answer]] hr_invs])
           (use facts st(2) answer in auto)
      have recv: "\<lbrace>\<lambda>s. (calm_mail me (mail st) (mail s) \<and> untouched st me (me, tcb_cnode_index 3) s) \<and> invs s\<rbrace> handle_recv True \<lbrace>\<lambda>_. good\<rbrace>"
      proof (rule pointwise, elim conjE)
        fix s1 assume s1: "calm_mail me (mail st) (mail s1)" "untouched st me (me, tcb_cnode_index 3) s1" "invs s1"
        have cur: "cur_thread s1 = me" using s1(2) by (simp add: untouched_def)
        have caps: "caps_of_state s1 p = caps_of_state st p" if "p \<noteq> (me, tcb_cnode_index 3)" for p
          using s1(2) that by (cases p) (simp add: untouched_def)
        have table: "caps_of_state s1 (me, tcb_cnode_index 0) = caps_of_state st (me, tcb_cnode_index 0)"
          by (rule caps) (simp add: tcb_cnode_index_def to_bl_1)
        have own: "H c" if "can_use s1 me c" for c
        proof -
          from that obtain q n b i where q: "caps_of_state s1 (me, tcb_cnode_index 0) = Some (CNodeCap q n b)" "caps_of_state s1 (q, i) = Some c"
            unfolding can_use_def by blast
          have "\<not> tcb_at q s1" by (rule cnode_not_thread[OF s1(3) q(1)])
          moreover have "tcb_at me s1" using tcb_at_invs[OF s1(3)] cur by simp
          ultimately have "(q, i) \<noteq> (me, tcb_cnode_index 3)" by auto
          then show ?thesis using q caps table unfolding can_use_def by metis
        qed
        have t: "state_in (mail s1) me \<in> {Some Structures_A.Restart, Some Structures_A.Running}"
          using s1(1) facts(3) by (simp add: calm_mail_def)
        show "\<lbrace>\<lambda>s. s = s1\<rbrace> handle_recv True \<lbrace>\<lambda>_. good\<rbrace>"
          by (rule hoare_strengthen_post, rule waits_effect[of s1, unfolded cur, OF facts(5)[OF own] s1(3) t], assumption)
             (rule calm_effect[OF s1(1)], erule effect_mono, erule own)
      qed
      show ?thesis by (rule bind_wp_fwd, rule reply, simp only: K_bind_def, rule recv)
    qed
    have yield: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_yield \<lbrace>\<lambda>_. good\<rbrace>"
      unfolding handle_yield_def
    proof (rule hoare_strengthen_post[where Q'="\<lambda>_ s. mail s = mail st"])
      show "\<lbrace>\<lambda>s. s = st\<rbrace> do thread \<leftarrow> gets cur_thread; tcb_sched_action tcb_sched_dequeue thread;
          tcb_sched_action tcb_sched_append thread; reschedule_required od \<lbrace>\<lambda>_ s. mail s = mail st\<rbrace>"
        by (rule hoare_weaken_pre, (wp steady_mail(2,3)[where P="\<lambda>m. m = mail st"])+, simp)
    qed (rule unchanged)
    show ?thesis
      unfolding SyscallEvent
      by (cases call; simp add: handle_send_def handle_call_def asks)
         ((rule waits answers yield both[unfolded K_bind_def]; simp)+)
  next
    case Interrupt
    then show ?thesis using assms by simp
  next
    case (UnknownSyscall n)
    then show ?thesis by simp (rule first, wp fault)
  next
    case (UserLevelFault a b)
    then show ?thesis by simp (rule first, wp fault)
  next
    case (VMFaultEvent f)
    let ?P = "\<lambda>s. mail s = mail st \<and> view s = view st"
    have machine: "do_machine_op x \<lbrace>?P\<rbrace>" for x by (rule hoare_vcg_conj_lift; wp)
    have "\<lbrace>?P\<rbrace> AARCH64_A.handle_vm_fault me f \<lbrace>\<lambda>_. ?P\<rbrace>, \<lbrace>\<lambda>_. ?P\<rbrace>"
      by (rule Arch.vm_fault_mail)
    then have "\<lbrace>?P\<rbrace> AARCH64_A.handle_vm_fault me f \<lbrace>\<lambda>_. good\<rbrace>, \<lbrace>\<lambda>_. ?P\<rbrace>" by (rule hoare_strengthen_postE; simp add: unchanged)
    then have "\<lbrace>?P\<rbrace> AARCH64_A.handle_vm_fault me f <catch> handle_fault me \<lbrace>\<lambda>_. good\<rbrace>" by (rule catch_wp[OF fault])
    then have "\<lbrace>?P\<rbrace> do AARCH64_A.handle_vm_fault me f <catch> handle_fault me; return () od \<lbrace>\<lambda>_. good\<rbrace>"
      by (rule bind_wp_fwd) wp
    then show ?thesis unfolding VMFaultEvent by simp (rule first, simp)
  next
    case (HypervisorEvent f)
    have "\<lbrace>\<lambda>s. mail s = mail st \<and> view s = view st\<rbrace> AARCH64_A.handle_hypervisor_fault me f \<lbrace>\<lambda>_. good\<rbrace>"
      by (rule Arch.hypervisor_fault_mail[OF fault])
    then show ?thesis unfolding HypervisorEvent by simp (rule first, simp)
  qed
qed

end

section \<open>One whole kernel entry of a domain\<close>

context Arch begin

lemma arch_thread_set_endpoints: "arch_thread_set f r \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>"
  unfolding arch_thread_set_def by (wpsimp wp: set_tcb_endpoints)

lemma set_vcpu_endpoints: "set_vcpu v c \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>"
  unfolding set_vcpu_def
  apply (wpsimp wp: set_object_wp_strong)
  apply (erule rsubst[where P=P])
  apply (auto simp: endpoints_def obj_at_def a_type_def fun_eq_iff split: kernel_object.splits if_splits)
  done

lemma set_asid_pool_endpoints: "set_asid_pool p ap \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>"
  unfolding set_asid_pool_def
  apply (wpsimp wp: set_object_wp_strong get_object_wp)
  apply (erule rsubst[where P=P])
  apply (auto simp: endpoints_def obj_at_def a_type_def fun_eq_iff in_omonad split: kernel_object.splits if_splits)
  done

lemma switch_fpu_endpoints: "switch_local_fpu_owner x \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>"
  unfolding switch_local_fpu_owner_def set_arm_current_fpu_owner_def save_fpu_state_def load_fpu_state_def maybeM_def
  by (wpsimp wp: arch_thread_set_endpoints)

lemma registers_apart: "X0 \<noteq> NextIP" by simp

crunch arch_prepare_next_domain, arch_switch_to_thread, arch_switch_to_idle_thread, arch_activate_idle_thread
  for its_endpoints: "\<lambda>s. P (endpoints s)"
  (wp: crunch_wps switch_fpu_endpoints set_vcpu_endpoints set_asid_pool_endpoints
   simp: crunch_simps)

end

crunch Schedule_A.schedule
  for its_endpoints: "\<lambda>s. P (endpoints s)"
  (wp: crunch_wps dxo_wp_weak Arch.arch_prepare_next_domain_its_endpoints Arch.arch_switch_to_thread_its_endpoints
     Arch.arch_switch_to_idle_thread_its_endpoints simp: crunch_simps get_tcb_queue_def)

lemma schedule_mail: "Schedule_A.schedule \<lbrace>\<lambda>s. P (mail s)\<rbrace>"
  by (rule mail_lift; wp schedule_its_endpoints schedule_its_registers)

lemma next_pc_badge: "as_user r (AARCH64.setNextPC pc) \<lbrace>\<lambda>s. P (badges s)\<rbrace>"
  unfolding as_user_def
  apply (wpsimp wp: set_object_wp simp: split_def)
  apply (erule rsubst[where P=P])
  apply (auto simp: fun_eq_iff badges_def registers_in_def get_tcb_def AARCH64.setNextPC_def AARCH64_A.badge_register_def AARCH64.badgeRegister_def Arch.registers_apart AARCH64.setRegister_def AARCH64_A.arch_tcb_get_registers_def
      AARCH64_A.arch_tcb_context_set_def AARCH64_A.arch_tcb_context_get_def select_f_def in_monad
      modify_def get_def put_def bind_def AARCH64.user_context.sel split: AARCH64.user_context.splits)
  done

text \<open>Until \<open>activate_thread\<close> ends, a thread that is to go on is in \<open>Restart\<close>. After that it runs.\<close>

definition turned :: "mail \<Rightarrow> mail \<Rightarrow> bool" where
  "turned m m' \<longleftrightarrow> messages m' = messages m \<and> (\<forall>x p. waits_at m' x p = waits_at m x p) \<and> badge_held m' = badge_held m"

lemma activate_endpoints: "activate_thread \<lbrace>\<lambda>s. P (endpoints s)\<rbrace>"
  unfolding activate_thread_def by (wpsimp wp: Arch.arch_activate_idle_thread_its_endpoints gts_wp)

lemma activate_badges: "activate_thread \<lbrace>\<lambda>s. P (badges s)\<rbrace>"
  unfolding activate_thread_def
  apply (rule bind_wp[OF _ gets_sp])
  apply (rule bind_wp[OF _ gts_sp])
  apply (rule hoare_weaken_pre[where P'="\<lambda>s. P (badges s)"])
   apply (rename_tac r x, case_tac x; simp)
          apply (wpsimp wp: next_pc_badge as_user_inv[OF Arch.restart_pc_inv] badges_lift[OF set_thread_state_registers]
              simp: AARCH64_A.arch_activate_idle_thread_def)+
  done

lemma activate_turned: "\<lbrace>\<lambda>s. mail s = m\<rbrace> activate_thread \<lbrace>\<lambda>_ s. turned m (mail s)\<rbrace>"
proof (rule validI)
  fix s r s' assume m: "mail s = m" and step: "(r, s') \<in> fst (activate_thread s)"
  have e: "endpoints s' = endpoints s"
    using use_valid[OF step activate_endpoints[where P="\<lambda>e. e = endpoints s"]] by simp
  have b: "badges s' = badges s"
    using use_valid[OF step activate_badges[where P="\<lambda>b. b = badges s"]] by simp
  have f: "same_but_for_turns (states s) (states s')" by (rule use_valid[OF step activate_states refl])
  have eq: "states s' t = states s t \<or> states s t = Some Structures_A.Restart \<and> states s' t = Some Structures_A.Running" for t
    using f unfolding same_but_for_turns_def by blast
  have one: "(case states s' x of Some (BlockedOnSend r d) \<Rightarrow> (sender_badge d, x, waits_answer d) | _ \<Rightarrow> (0, x, False))
      = (case states s x of Some (BlockedOnSend r d) \<Rightarrow> (sender_badge d, x, waits_answer d) | _ \<Rightarrow> (0, x, False))" for x
    using eq[of x] by (elim disjE conjE) simp_all
  show "turned m (mail s')"
    unfolding m[symmetric] turned_def mail_def messages.simps waits_at.simps badge_held.simps e b one fun_eq_iff
    using eq by (metis option.inject thread_state.distinct(27) thread_state.simps)
qed

lemma turned_effect: "effect H t m m1 \<Longrightarrow> turned m1 m' \<Longrightarrow> effect H t m m'"
  unfolding turned_def effect_def sent_def taken_by_def woken_def by simp

context
  fixes st :: det_state and aag :: "'a PAS" and C :: "'a set"
  assumes st: "einvs st" "ct_active st" "schact_is_rct st" and answer: "may_answer st"
    and plain: "plain_thread aag C (cur_thread st) (view st)"
begin

theorem request_effect:
  assumes "ev \<noteq> event.Interrupt" and step: "(r, s) \<in> fst (call_kernel ev st)"
  shows "effect (can_use st (cur_thread st)) (cur_thread st) (mail st) (mail s)"
proof -
  let ?good = "\<lambda>s. effect (can_use st (cur_thread st)) (cur_thread st) (mail st) (mail s)"
  have "\<lbrace>\<lambda>s. s = st\<rbrace> call_kernel ev \<lbrace>\<lambda>_. ?good\<rbrace>"
    unfolding call_kernel_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. ?good"])
     apply (rule validE_valid, rule handleE_wp[where F="\<lambda>_ _. False"], simp)
     apply (rule event_effect[OF st answer plain assms(1)])
    apply (simp only: K_bind_def)
    apply (rule bind_wp_fwd, rule schedule_mail)
    apply (rule pointwise)
    apply (rule hoare_strengthen_post, rule hoare_weaken_pre, rule activate_turned, simp)
    apply (rule turned_effect; assumption)
    done
  from use_valid[OF step this] show ?thesis by simp
qed

end

section \<open>Interrupts and changes of thread\<close>

lemma signal_view:
  "\<lbrace>\<lambda>s. Q (view s) \<and> mail s = m \<and> invs s\<rbrace> send_signal n b \<lbrace>\<lambda>_ s. Q (view s) \<and> signalled b m (mail s)\<rbrace>"
proof -
  have "\<lbrace>\<lambda>s. Q (view s)\<rbrace> send_signal n b \<lbrace>\<lambda>_ s. Q (view s)\<rbrace>"
    unfolding send_signal_def cancel_ipc_def
    by (wpsimp wp: gts_wp get_simple_ko_wp hoare_pre_cont[where f="reply_cancel_ipc x" for x] hoare_pre_cont[where f="cancel_signal x y" for x y]
        simp: receive_blocked_def) (auto simp: st_tcb_at_def obj_at_def)
  from hoare_vcg_conj_lift[OF this send_signal_effect[of m n b]] show ?thesis by (rule hoare_weaken_pre) auto
qed

text \<open>
  \<open>silent H m m'\<close> says that no message came or went, and that a thread that has stopped waiting for
  one has been woken by a signal through a capability from \<open>H\<close>. An interrupt signals through the
  capability in the kernel's slot for it (\<open>irq_cap\<close>).
\<close>

definition silent :: "(cap \<Rightarrow> bool) \<Rightarrow> mail \<Rightarrow> mail \<Rightarrow> bool" where
  "silent H m m' \<longleftrightarrow> messages m' = messages m
     \<and> (\<forall>x p. waits_at m x p \<and> \<not> waits_at m' x p \<longrightarrow>
          (\<exists>n b R. H (NotificationCap n b R) \<and> AllowWrite \<in> R \<and> badge_held m' x = Some b))"

definition irq_cap :: "det_state \<Rightarrow> cap \<Rightarrow> bool" where
  "irq_cap s c \<longleftrightarrow> (\<exists>irq. caps_of_state s (interrupt_irq_node s irq, []) = Some c)"

lemma silent_refl: "silent H m m" by (simp add: silent_def)

lemma signalled_silent: "signalled b m m' \<Longrightarrow> H (NotificationCap n b R) \<Longrightarrow> AllowWrite \<in> R \<Longrightarrow> silent H m m'"
  unfolding silent_def using signalled_messages(1,2) by blast

lemma slice_mail: "thread_set_time_slice t k \<lbrace>\<lambda>s. P (mail s)\<rbrace>"
  unfolding thread_set_time_slice_def
  by (rule mail_lift; wpsimp wp: thread_set_registers states_lift thread_set_no_change_tcb_state)

lemma tick_mail: "timer_tick \<lbrace>\<lambda>s. P (mail s)\<rbrace>"
  unfolding timer_tick_def dec_domain_time_def
  by (wpsimp wp: slice_mail gts_wp thread_get_wp' hoare_drop_imps split_del: if_split)

lemma interrupt_event_silent:
  "\<lbrace>\<lambda>s. mail s = m \<and> view s = v \<and> invs s \<and> no_vcpu_active (arch_state s) \<and> irq_cap s = H\<rbrace> maybe_handle_interrupt
   \<lbrace>\<lambda>_ s. silent H m (mail s) \<and> view s = v\<rbrace>"
proof -
  let ?P = "\<lambda>s. (mail s = m \<and> view s = v) \<and> (invs s \<and> no_vcpu_active (arch_state s)) \<and> irq_cap s = H"
  let ?Q = "\<lambda>s. silent H m (mail s) \<and> view s = v"
  have machine: "do_machine_op f \<lbrace>?Q\<rbrace>" for f by (rule hoare_vcg_conj_lift; wp)
  have signal: "\<lbrace>\<lambda>s. ?P s \<and> (\<exists>n R. H (NotificationCap n b R) \<and> AllowWrite \<in> R)\<rbrace> send_signal p b \<lbrace>\<lambda>_. ?Q\<rbrace>" for p b
  proof (rule hoare_gen_asm_spec[where S="\<exists>n R. H (NotificationCap n b R) \<and> AllowWrite \<in> R"], simp)
    assume "\<exists>n R. H (NotificationCap n b R) \<and> AllowWrite \<in> R"
    then show "\<lbrace>\<lambda>s. ?P s \<and> (\<exists>n R. H (NotificationCap n b R) \<and> AllowWrite \<in> R)\<rbrace> send_signal p b \<lbrace>\<lambda>_. ?Q\<rbrace>"
      by (intro hoare_strengthen_post[OF hoare_weaken_pre[OF signal_view[where Q="\<lambda>w. w = v" and m=m]]]) (auto intro: signalled_silent)
  qed
  have tick: "\<lbrace>?P\<rbrace> timer_tick \<lbrace>\<lambda>_. ?Q\<rbrace>"
    by (rule hoare_strengthen_post[where Q'="\<lambda>_ s. mail s = m \<and> view s = v"], rule hoare_weaken_pre, rule hoare_vcg_conj_lift[OF tick_mail timer_tick_view])
       (auto simp: silent_refl)
  have reserved: "\<lbrace>?P\<rbrace> AARCH64_A.handle_reserved_irq irq \<lbrace>\<lambda>_. ?Q\<rbrace>" for irq
    by (rule hoare_strengthen_post, rule hoare_weaken_pre, rule Arch.reserved_no_change[where P="\<lambda>s. mail s = m \<and> view s = v"])
       (auto simp: silent_refl)
  have slot: "\<exists>n R. irq_cap s (NotificationCap n (cap_ep_badge cap) R) \<and> AllowWrite \<in> R"
    if "caps_of_state s (interrupt_irq_node s irq, []) = Some cap" "is_ntfn_cap cap" "AllowSend \<in> cap_rights cap" for s irq cap
    using that unfolding irq_cap_def by (cases cap) auto
  have irq: "\<lbrace>?P\<rbrace> handle_interrupt irq \<lbrace>\<lambda>_. ?Q\<rbrace>" for irq
    unfolding handle_interrupt_def AARCH64_A.arch_mask_irq_signal_def
    apply (wpsimp wp: signal tick reserved machine get_cap_wp simp: get_irq_slot_def get_irq_state_def)
    apply (auto simp: silent_refl cte_wp_at_caps_of_state intro: slot)
    done
  have first: "\<lbrace>?P\<rbrace> do_machine_op getActiveIRQ \<lbrace>\<lambda>_. ?P\<rbrace>"
  proof -
    have irq: "do_machine_op getActiveIRQ \<lbrace>\<lambda>s. irq_cap s = H\<rbrace>"
      unfolding irq_cap_def by (rule hoare_lift_Pf[where f=interrupt_irq_node]) wpsimp+
    have "do_machine_op getActiveIRQ \<lbrace>\<lambda>s. mail s = m \<and> view s = v\<rbrace>"
      "\<lbrace>\<lambda>s. invs s \<and> no_vcpu_active (arch_state s)\<rbrace> do_machine_op getActiveIRQ \<lbrace>\<lambda>_ s. invs s \<and> no_vcpu_active (arch_state s)\<rbrace>"
      by (rule hoare_vcg_conj_lift; wp) wpsimp
    then show ?thesis by (intro hoare_vcg_conj_lift[OF _ hoare_vcg_conj_lift] irq) 
  qed
  show ?thesis
    unfolding maybe_handle_interrupt_def AARCH64_A.handle_spurious_irq_def
    apply (rule hoare_weaken_pre)
     apply (rule bind_wp_fwd, rule first)
     apply (rename_tac found, case_tac found; simp only: option.case)
      apply (wpsimp simp: silent_refl)
     apply (rule irq)
    apply simp
    done
qed

lemma turned_silent: "silent H m m1 \<Longrightarrow> turned m1 m' \<Longrightarrow> silent H m m'"
  unfolding turned_def silent_def by simp

text \<open>
  An interrupt can end a time slice, wake a thread that waited for a signal, and let another thread
  have the processor. It changes no capability and no message.
\<close>

theorem interrupt_silent:
  assumes st: "invs st" "no_vcpu_active (arch_state st)" and step: "(r, s) \<in> fst (call_kernel event.Interrupt st)"
  shows "silent (irq_cap st) (mail st) (mail s)" "view s = view st"
proof -
  let ?good = "\<lambda>s. silent (irq_cap st) (mail st) (mail s) \<and> view s = view st"
  have event: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event event.Interrupt \<lbrace>\<lambda>_. ?good\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    by simp (rule hoare_weaken_pre, rule interrupt_event_silent, simp add: st)
  have "\<lbrace>\<lambda>s. s = st\<rbrace> call_kernel event.Interrupt \<lbrace>\<lambda>_. ?good\<rbrace>"
    unfolding call_kernel_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. ?good"])
     apply (rule validE_valid, rule handleE_wp[where F="\<lambda>_ _. False"], simp)
     apply (rule event)
    apply (simp only: K_bind_def)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. ?good"])
     apply (rule hoare_vcg_conj_lift[OF schedule_mail schedule_view])
    apply (rule pointwise, elim conjE)
    apply (rule hoare_strengthen_post, rule hoare_weaken_pre, rule hoare_vcg_conj_lift[OF activate_turned activate_view[where Q="\<lambda>w. w = view st"]], simp)
    apply (auto intro: turned_silent)
    done
  from use_valid[OF step this] show "silent (irq_cap st) (mail st) (mail s)" "view s = view st" by blast+
qed

section \<open>What a domain can read\<close>

text \<open>
  A program gets what \<open>do_user_op\<close> hands to it. \<open>reads_from t s\<close> are the physical addresses that the
  page tables of the thread \<open>t\<close> let it read.
\<close>

definition reads_from :: "obj_ref \<Rightarrow> det_state \<Rightarrow> machine_word set" where
  "reads_from t s = {pa. \<exists>va. AARCH64.ptable_lift t s va = Some pa \<and> AllowRead \<in> AARCH64.ptable_rights t s va}"

definition same_sight :: "det_state \<Rightarrow> det_state \<Rightarrow> bool" where
  "same_sight s1 s2 \<longleftrightarrow> cur_thread s1 = cur_thread s2
     \<and> AARCH64.ptable_lift (cur_thread s1) s1 = AARCH64.ptable_lift (cur_thread s1) s2
     \<and> AARCH64.ptable_rights (cur_thread s1) s1 = AARCH64.ptable_rights (cur_thread s1) s2
     \<and> (\<forall>pa \<in> reads_from (cur_thread s1) s1. user_mem s1 (ptrFromPAddr pa) = user_mem s2 (ptrFromPAddr pa)
          \<and> device_state (machine_state s1) (ptrFromPAddr pa) = device_state (machine_state s2) (ptrFromPAddr pa))"

lemma program_results:
  "(\<exists>s'. ((ev, tc'), s') \<in> fst (do_user_op uop tc s)) \<longleftrightarrow>
     (\<exists>um ds. (ev, tc', um, ds) \<in> fst (uop (cur_thread s)
        (restrict_map (AARCH64.ptable_lift (cur_thread s) s) {pa. AARCH64.ptable_rights (cur_thread s) s pa \<noteq> {}})
        (AARCH64.ptable_rights (cur_thread s) s)
        (tc, (user_mem s \<circ> ptrFromPAddr) |` reads_from (cur_thread s) s,
         (device_state (machine_state s) \<circ> ptrFromPAddr) |` reads_from (cur_thread s) s)))"
  unfolding do_user_op_def reads_from_def
  by (auto simp: in_monad select_def do_machine_op_def user_memory_update_def device_memory_update_def
        gets_def get_def put_def modify_def bind_def return_def select_f_def simpler_modify_def split_def)
     (blast | (rule exI, rule bexI[rotated], assumption, simp))+

text \<open>
  So if two states differ only in memory that the program has no page to read, it can do the same
  in both: the same event and the same registers are possible. It cannot tell them apart.
\<close>

theorem reads_only_its_pages:
  assumes same: "same_sight s1 s2"
  shows "(\<exists>s'. ((ev, tc'), s') \<in> fst (do_user_op uop tc s1)) \<longleftrightarrow> (\<exists>s'. ((ev, tc'), s') \<in> fst (do_user_op uop tc s2))"
proof -
  let ?t = "cur_thread s1"
  have t: "cur_thread s2 = ?t" and lift: "AARCH64.ptable_lift ?t s2 = AARCH64.ptable_lift ?t s1"
    and rights: "AARCH64.ptable_rights ?t s2 = AARCH64.ptable_rights ?t s1"
    using same unfolding same_sight_def by metis+
  have from': "reads_from ?t s2 = reads_from ?t s1" by (simp add: reads_from_def lift rights)
  have mem: "(user_mem s2 \<circ> ptrFromPAddr) |` reads_from ?t s1 = (user_mem s1 \<circ> ptrFromPAddr) |` reads_from ?t s1"
    "(device_state (machine_state s2) \<circ> ptrFromPAddr) |` reads_from ?t s1
      = (device_state (machine_state s1) \<circ> ptrFromPAddr) |` reads_from ?t s1"
    using same by (auto simp: same_sight_def restrict_map_def fun_eq_iff)
  show ?thesis unfolding program_results t lift rights from' mem ..
qed

section \<open>Rights that no request adds\<close>

text \<open>
  l4v bounds what a kernel entry can add to the authority by the policy, and the policy adds
  little to what the parties hold. \<open>lacks A x y s\<close> says that \<open>x\<close> has none of the rights in \<open>A\<close> over
  \<open>y\<close>. To send needs \<open>SyncSend\<close>, and the policy gives that to who has \<open>Call\<close>, so those go together.
\<close>

definition lacks :: "'a PAS \<Rightarrow> Types.auth set \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> det_state \<Rightarrow> bool" where
  "lacks aag A x y s \<longleftrightarrow> (\<forall>a \<in> A. (x, a, y) \<notin> authority aag s)"

abbreviation sending :: "Types.auth set" where "sending \<equiv> {Types.SyncSend, Types.Call}"

lemma policy_lacks:
  assumes A: "A = {Types.Read} \<or> A = sending" and "authority aag s \<subseteq> state_policy (running aag u) st"
    and "lacks aag A x y st" "\<not> (x = u \<and> y = u)"
  shows "lacks aag A x y s"
  unfolding lacks_def
proof (intro ballI notI)
  fix a assume a: "a \<in> A" "(x, a, y) \<in> authority aag s"
  let ?h = "held_by_parties (running aag u) st"
  have p: "(x, copied a, y) \<in> policy ?h (range (pasIRQAbs (running aag u))) (pasSubject (running aag u))"
    using assms(2) a(2) by (auto simp: state_policy_def in_from_copy)
  have "\<exists>a' \<in> A. (x, copied a', y) \<in> ?h"
    using p
  proof (cases rule: policy.cases)
    case send
    then have "(x, copied Types.Call, y) \<in> policy ?h (range (pasIRQAbs (running aag u))) (pasSubject (running aag u))" by simp
    from policy_adds_little[OF this] have "(x, copied Types.Call, y) \<in> ?h" using assms(4) by auto
    moreover have "Types.Call \<in> A" using A a(1) send by (auto simp: copied.simps)
    ultimately show ?thesis by blast
  qed (use A a(1) assms(4) in auto)
  then show False using A assms(3) unfolding in_held_by_parties authority_running lacks_def by auto
qed

lemma machine_authority: "only_machine s s' \<Longrightarrow> authority aag s' = authority aag s"
  unfolding only_machine_def by (auto simp: authority_def state_objs_to_policy_def)

lemma step_lacks:
  assumes A: "A = {Types.Read} \<or> A = sending"
    and step: "(g, g') \<in> untrusted_step aag U" and go: "may_go_on aag U g"
    and l: "lacks aag A x y (snd (fst g))" "\<not> (x = y \<and> x \<in> U)"
  shows "lacks aag A x y (snd (fst g'))"
proof -
  obtain tc s m e tc' s' m' e' where g: "g = ((tc, s), m, e)" "g' = ((tc', s'), m', e')"
    by (metis prod.exhaust)
  have ok: "may_run aag U s" and l': "lacks aag A x y s" using go l(1) g by simp_all
  from step[unfolded g] go[unfolded g] show ?thesis
  proof (cases rule: step_cases)
    case (enter u ev s1 r r1)
    have u: "\<not> (x = u \<and> y = u)" using enter(1) l(2) by auto
    have "pas_refined (for_state (running aag u) s) s1"
      by (rule use_valid[OF enter(2) save_registers_refined may_run_refined[OF ok enter(1)]])
    from policy_lacks[OF A refined_authority[OF this] l' u] have "lacks aag A x y s1" .
    from policy_lacks[OF A refined_authority[OF entry_refined[OF enter(1,4,5,3)]] this u] show ?thesis unfolding g by simp
  next
    case (compute u uop r)
    have "only_machine s s'" by (rule use_valid[OF compute(4) program_only_machine]) (rule only_machine_refl)
    from machine_authority[OF this, of aag] show ?thesis using l' unfolding g by (simp add: lacks_def)
  next
    case (interrupt r)
    have "only_machine s s'" by (rule use_valid[OF interrupt(1) irq_only_machine]) (rule only_machine_refl)
    from machine_authority[OF this, of aag] show ?thesis using l' unfolding g by (simp add: lacks_def)
  qed
qed

theorem run_lacks:
  assumes A: "A = {Types.Read} \<or> A = sending"
    and run: "(g, g') \<in> (untrusted_step aag U)\<^sup>*" and go: "may_go_on aag U g"
    and l: "lacks aag A x y (snd (fst g))" "\<not> (x = y \<and> x \<in> U)"
  shows "lacks aag A x y (snd (fst g'))"
  using run
proof (induction rule: rtrancl_induct)
  case (step g1 g2)
  then show ?case using step_lacks[OF A _ run_keeps_rules[OF _ go] _ l(2)] by blast
qed (rule l)

text \<open>
  Every address that a thread of an untrusted party can read belongs to that party, or the party
  has the right to read there. With \<open>run_lacks\<close> this holds until the monitor has its turn.
\<close>

theorem read_needs_right:
  assumes run: "may_run aag U s" "u \<in> U" and u: "pasObjectAbs aag t = u" and pa: "pa \<in> reads_from t s"
  shows "pasObjectAbs aag (ptrFromPAddr pa) = u \<or> \<not> lacks aag {Types.Read} u (pasObjectAbs aag (ptrFromPAddr pa)) s"
proof (rule ccontr)
  assume no: "\<not> (pasObjectAbs aag (ptrFromPAddr pa) = u \<or> \<not> lacks aag {Types.Read} u (pasObjectAbs aag (ptrFromPAddr pa)) s)"
  obtain va where va: "AARCH64.ptable_lift t s va = Some pa" "AllowRead \<in> AARCH64.ptable_rights t s va"
    using pa unfolding reads_from_def by blast
  have r: "pas_refined (for_state (running aag u) s) s" by (rule may_run_refined[OF run])
  have "invs s" using run(1) by (simp add: may_run_def)
  from AARCH64.user_op_access[OF this r _ va(1), of Types.Read]
  have "(u, Types.Read, pasObjectAbs aag (ptrFromPAddr pa)) \<in> state_policy (running aag u) s"
    using u va(2) by (auto simp: AARCH64.vspace_cap_rights_to_auth_def)
  then have "(u, copied Types.Read, pasObjectAbs aag (ptrFromPAddr pa)) \<in> policy (held_by_parties (running aag u) s)
      (range (pasIRQAbs (running aag u))) (pasSubject (running aag u))"
    by (simp add: state_policy_def in_from_copy)
  then have "(u, copied Types.Read, pasObjectAbs aag (ptrFromPAddr pa)) \<in> held_by_parties (running aag u) s"
    using no by (cases rule: policy.cases) auto
  then show False using no unfolding in_held_by_parties authority_running lacks_def by auto
qed

section \<open>Who can send to an endpoint\<close>

lemma send_cap_right:
  assumes "caps_of_state s (q, i) = Some (EndpointCap ep b R)" "AllowWrite \<in> R"
  shows "(pasObjectAbs aag q, Types.SyncSend, pasObjectAbs aag ep) \<in> authority aag s"
  by (rule held[OF assms(1)]) (use assms(2) in \<open>auto simp: cap_auth_conferred_def cap_rights_to_auth_def\<close>)

text \<open>An untrusted party that lacks the right holds no such capability, and has no message there.\<close>

theorem no_right_no_cap:
  assumes run: "may_run aag U s" "pasObjectAbs aag t \<in> U"
    and l: "lacks aag sending (pasObjectAbs aag t) (pasObjectAbs aag ep) s"
  shows "can_use s t (EndpointCap ep b R) \<Longrightarrow> AllowWrite \<notin> R"
proof
  assume own: "can_use s t (EndpointCap ep b R)" and w: "AllowWrite \<in> R"
  obtain q n g i where q: "caps_of_state s (t, tcb_cnode_index 0) = Some (CNodeCap q n g)" "caps_of_state s (q, i) = Some (EndpointCap ep b R)"
    using own unfolding can_use_def by blast
  have "(pasObjectAbs aag t, Types.Control, pasObjectAbs aag q) \<in> authority aag s"
    by (rule held[OF q(1)]) (auto simp: cap_auth_conferred_def)
  moreover have "state_keeps_rules (running aag (pasObjectAbs aag t)) s" using run by (simp add: may_run_def)
  ultimately have "pasObjectAbs aag q = pasObjectAbs aag t"
    unfolding state_keeps_rules_iff authority_running running_simps by blast
  with send_cap_right[OF q(2) w, of aag] l show False by (simp add: lacks_def)
qed

theorem no_right_no_message:
  assumes inv: "invs s" and l: "lacks aag sending (pasObjectAbs aag x) (pasObjectAbs aag ep) s"
  shows "(b, x, c) \<notin> set (messages (mail s) ep)"
proof
  assume m: "(b, x, c) \<in> set (messages (mail s) ep)"
  have ok: "queues_ok (mail s)" by (rule queues_from_invs[OF inv])
  obtain d where "states s x = Some (BlockedOnSend ep d)"
  proof -
    obtain q where q: "endpoints s ep = Some (SendEP q)" "x \<in> set q"
      using m unfolding mail_def by (cases "endpoints s ep") (auto split: option.splits endpoint.splits thread_state.splits)
    with ok that show ?thesis unfolding mail_def queues_ok.simps by blast
  qed
  then have "(ep, Types.SyncSend) \<in> thread_st_auth s x"
    by (auto simp: thread_st_auth_def tcb_states_of_state_def states_def)
  then have "(x, Types.SyncSend, ep) \<in> state_objs_to_policy s"
    unfolding state_objs_to_policy_def by (rule sbta_ts)
  then have "(pasObjectAbs aag x, Types.SyncSend, pasObjectAbs aag ep) \<in> authority aag s"
    unfolding authority_def auth_graph_map_def by blast
  then show False using l by (simp add: lacks_def)
qed

section \<open>No other way in\<close>

text \<open>
  Between two calls of the monitor that change a slot, no slot of a domain that gets grants is
  filled: not in any of its CNodes, and not the one with its CSpace. Its capabilities can only go
  away. So it copies nothing, and nobody passes anything on to it.
\<close>

lemma plan_kept: "on_plan aag U use cn bits mt s
    \<Longrightarrow> kept aag C {} (needed use cn bits) (taken aag U use cn bits s) s s"
  using kept_start[OF _ refl, of aag U use cn bits mt s C] unfolding kept_view_def view_def by (auto simp: may_become_def)

lemma kept_slot:
  "kept aag C M N S st s \<Longrightarrow> watched (\<lambda>p. tcb_at p st) slot
    \<Longrightarrow> may_become aag C M N slot (caps_of_state st slot) (caps_of_state s slot)"
  unfolding kept_view_def view_def by simp

lemma same_view_caps: "view s = view st \<Longrightarrow> caps_of_state s = caps_of_state st \<and> (\<lambda>p. tcb_at p s) = (\<lambda>p. tcb_at p st)"
  by (simp add: view_def)

lemma domain_slot_step:
  assumes step: "(g, g') \<in> other_step aag U use mt" and go: "may_go_on aag U g"
    and plan: "on_plan aag U use cn bits mt (snd (fst g))" and some: "U \<noteq> {}"
    and x: "x \<in> domain_cnodes use cn bits (snd (fst g))" and mine: "pasObjectAbs aag (fst slot) = pasObjectAbs aag x"
    and w: "watched (\<lambda>p. tcb_at p (snd (fst g))) slot"
  shows "\<exists>C. may_become aag C {} (needed use cn bits) slot (caps_of_state (snd (fst g)) slot) (caps_of_state (snd (fst g')) slot)"
proof -
  obtain tc s m e tc' s' m' e' where g: "g = ((tc, s), m, e)" "g' = ((tc', s'), m', e')" by (metis prod.exhaust)
  let ?N = "needed use cn bits"
  let ?ok = "\<lambda>s1. \<exists>C. may_become aag C {} ?N slot (caps_of_state s1 slot) (caps_of_state s' slot)"
  have ok: "may_run aag U s" and plan': "on_plan aag U use cn bits mt s" and x': "x \<in> domain_cnodes use cn bits s"
    and w': "watched (\<lambda>p. tcb_at p s) slot" using go plan x w g by simp_all
  have same: "?ok s" if "only_machine s s'"
    using same_view_caps[OF machine_view_same[OF that]] by (simp add: may_become_def)
  have saved: "caps_of_state s1 = caps_of_state s" "x \<in> domain_cnodes use cn bits s1" "watched (\<lambda>p. tcb_at p s1) slot"
    if "view s1 = view s" for s1
    using same_view_caps[OF that] x' w' by (simp_all add: domain_cnodes_def)
  from step have "?ok s"
  proof
    assume "(g, g') \<in> untrusted_step aag U"
    from this[unfolded g] go[unfolded g(1)] show ?thesis
    proof (cases rule: step_cases)
      case (enter u ev s1 r r1)
      note v = saved[OF saved_view[OF enter(2)]]
      note p = saved_on_plan[OF plan' ok enter(1,2)]
      have running: "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s1" using enter(5) by (simp add: enters_def)
      have inv: "invs s1" using enter(4) by (simp add: may_run_def)
      have k: "?ok s1" if "kept aag C {} ?N S s1 s'" for C S using kept_slot[OF that v(3)] by blast
      have "?ok s1"
      proof (cases "ct_running s1")
        case False
        then have i: "ct_idle s1" "ev = event.Interrupt" using enter(4) running by (auto simp: may_run_def)
        have "no_vcpu_active (arch_state s1)"
          by (rule idle_no_vcpu[OF inv _ i(1)]) (use enter(4) in \<open>simp add: may_run_def\<close>)
        from quiet_keeps[OF enter(1,4) p enter(3) running plan_kept[OF p] i(2) this] show ?thesis by (rule k)
      next
        case True
        then have t: "pasObjectAbs aag (cur_thread s1) = u" using enter(5) by (simp add: enters_def)
        show ?thesis
        proof (cases "u = pasObjectAbs aag x")
          case True
          from domain_keeps[OF enter(1,4) p enter(3) running plan_kept[OF p] v(2) \<open>ct_running s1\<close> t[unfolded True]]
          show ?thesis by (rule k)
        next
          case False
          note after = after_untrusted[OF enter(1,4) p enter(3) running enter(5)]
          have "\<not> is_subject (for_state (running aag u) s1) (fst slot)" using False mine by simp
          from object_kept_caps[OF objects_kept[OF after(3) this], where i="snd slot" and aag=aag and C="{}" and M="{}" and N="?N"] v(3) inv after(1)
          show ?thesis by (auto simp: invs_valid_objs)
        qed
      qed
      then show ?thesis unfolding v(1) .
    next
      case (compute u uop r)
      show ?thesis by (rule same, rule use_valid[OF compute(4) program_only_machine]) (rule only_machine_refl)
    next
      case (interrupt r)
      show ?thesis by (rule same, rule use_valid[OF interrupt(1) irq_only_machine]) (rule only_machine_refl)
    qed
  next
    assume "(g, g') \<in> quiet_step aag use mt"
    then obtain uop where uop: "(((tc, s), m, e), ((tc', s'), m', e')) \<in> Step (ADT_A uop) ()"
      and mt: "ct_running s \<Longrightarrow> cur_thread s = mt"
      and entry: "\<And>ev r s1. m = KernelMode \<Longrightarrow> e = Some ev \<Longrightarrow> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)
            \<Longrightarrow> no_vcpu_active (arch_state s1)
              \<and> (ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1 \<and> \<not> changes_slots c))"
      unfolding quiet_step_def g by auto
    obtain u where u: "u \<in> U" using some by blast
    from uop go[unfolded g(1)] show ?thesis
    proof (cases rule: step_shape)
      case (enter ev r1 s1 r)
      note now = entry[OF enter(1,2,4)]
      note s1 = saved_may_run[OF ok u enter(4)] saved_on_plan[OF plan' ok u enter(4)]
      have run: "may_run aag U s1" "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s1" "ct_running s1 \<Longrightarrow> cur_thread s1 = mt"
        using enter(3) s1(1) mt by auto
      note v = saved[OF saved_view[OF enter(4)]]
      from quiet_entry_kept[OF u run(1) s1(2) enter(5) run(2) plan_kept[OF s1(2)] run(3) conjunct1[OF now] conjunct2[OF now]]
      have "?ok s1" using kept_slot[OF _ v(3)] by blast
      then show ?thesis unfolding v(1) .
    next
      case machine
      show ?thesis by (rule same[OF machine(1)])
    qed
  qed
  then show ?thesis by (simp add: g)
qed

lemma go_facts:
  assumes "may_go_on aag U g" shows "may_run aag U (snd (fst g))" "invs (snd (fst g))"
  using assms by (cases "(aag, U, g)" rule: may_go_on.cases; auto simp: may_run_def)+

text \<open>The CNode that a thread of the domain starts its look-ups from belongs to the domain.\<close>

lemma own_cnode_party:
  assumes run: "may_run aag U s" and t: "pasObjectAbs aag t \<in> U"
    and root: "caps_of_state s (t, tcb_cnode_index 0) = Some (CNodeCap q n g)"
  shows "pasObjectAbs aag q = pasObjectAbs aag t"
proof -
  have "(pasObjectAbs aag t, Types.Control, pasObjectAbs aag q) \<in> authority aag s"
    by (rule held[OF root]) (auto simp: cap_auth_conferred_def)
  moreover have "state_keeps_rules (running aag (pasObjectAbs aag t)) s" using run t by (simp add: may_run_def)
  ultimately show ?thesis unfolding state_keeps_rules_iff authority_running running_simps by blast
qed

lemma other_step_planned:
  "(g, g') \<in> other_step aag U use mt \<Longrightarrow> (g, g') \<in> untrusted_step aag U \<union> planned_step aag use mt"
  using quiet_step_planned by blast

theorem domain_gains_nothing:
  assumes run: "(g, g') \<in> (other_step aag U use mt)\<^sup>*" and go: "may_go_on aag U g"
    and plan: "on_plan aag U use cn bits mt (snd (fst g))" and some: "U \<noteq> {}"
    and x: "x \<in> domain_cnodes use cn bits (snd (fst g))" and t: "pasObjectAbs aag t = pasObjectAbs aag x"
    and c: "can_use (snd (fst g')) t c" "c \<noteq> NullCap"
  shows "can_use (snd (fst g)) t c"
proof -
  have "may_go_on aag U h \<and> on_plan aag U use cn bits mt (snd (fst h)) \<and> x \<in> domain_cnodes use cn bits (snd (fst h))
      \<and> (\<forall>c. can_use (snd (fst h)) t c \<and> c \<noteq> NullCap \<longrightarrow> can_use (snd (fst g)) t c)"
    if "(g, h) \<in> (other_step aag U use mt)\<^sup>*" for h
    using that
  proof (induction rule: rtrancl_induct)
    case base
    show ?case using go plan x by blast
  next
    case (step h h')
    let ?s = "snd (fst h)" and ?s' = "snd (fst h')"
    from step.IH have h: "may_go_on aag U h" "on_plan aag U use cn bits mt ?s" "x \<in> domain_cnodes use cn bits ?s"
      and before: "\<And>c. can_use ?s t c \<Longrightarrow> c \<noteq> NullCap \<Longrightarrow> can_use (snd (fst g)) t c" by blast+
    note one = other_step_planned[OF step.hyps(2)]
    have next': "may_go_on aag U h' \<and> on_plan aag U use cn bits mt ?s'"
      by (rule planned_run_keeps_plan[OF _ h(1,2) some]) (use one in blast)
    have x': "x \<in> domain_cnodes use cn bits ?s'"
      using h(3) step_nodes(2)[OF one h(1,2) some] unfolding domain_cnodes_def by blast
    have u: "pasObjectAbs aag x \<in> U" and only: "only_channels aag (channels aag U ?s) (pasObjectAbs aag x) ?s"
      using h(2,3) unfolding on_plan_def by blast+
    note slot = domain_slot_step[OF step.hyps(2) h(1,2) some h(3)]
    have "can_use ?s t c" if own: "can_use ?s' t c" and c: "c \<noteq> NullCap" for c
    proof -
      obtain q n b i where q: "caps_of_state ?s' (t, tcb_cnode_index 0) = Some (CNodeCap q n b)" "caps_of_state ?s' (q, i) = Some c"
        using own unfolding can_use_def by blast
      obtain C where "may_become aag C {} (needed use cn bits) (t, tcb_cnode_index 0)
          (caps_of_state ?s (t, tcb_cnode_index 0)) (caps_of_state ?s' (t, tcb_cnode_index 0))"
        using slot[of "(t, tcb_cnode_index 0)"] t by (auto simp: watched_def)
      then have root: "caps_of_state ?s (t, tcb_cnode_index 0) = Some (CNodeCap q n b)"
        using q(1) unfolding may_become_def by (auto simp: same_frame_def)
      have mine: "pasObjectAbs aag q = pasObjectAbs aag x"
        using own_cnode_party[OF go_facts(1)[OF h(1)] _ root] t u by simp
      have no: "\<not> tcb_at q ?s" by (rule cnode_not_thread[OF go_facts(2)[OF h(1)] root])
      obtain C' where b: "may_become aag C' {} (needed use cn bits) (q, i) (caps_of_state ?s (q, i)) (caps_of_state ?s' (q, i))"
        using slot[of "(q, i)"] mine no by (auto simp: watched_def)
      have "caps_of_state ?s (q, i) = Some c"
      proof (rule ccontr)
        assume "caps_of_state ?s (q, i) \<noteq> Some c"
        then obtain d where d: "caps_of_state ?s (q, i) = Some d" "same_frame d c" using b q(2) c unfolding may_become_def by auto
        have "plain_cap aag (channels aag U ?s) d" using only mine no d(1) unfolding only_channels_def by blast
        then show False using d(2) by (auto simp: same_frame_def)
      qed
      then show ?thesis using root unfolding can_use_def by blast
    qed
    then show ?case using next' x' before by blast
  qed
  from this[OF run] show ?thesis using c by blast
qed

section \<open>What a domain's request does, in a run\<close>

lemma saved_mail:
  assumes "(r, s1) \<in> fst (save_registers tc t s)"
  shows "states s1 = states s" "endpoints s1 = endpoints s"
proof -
  have "save_registers tc t \<lbrace>\<lambda>s. P (states s)\<rbrace>" for P by (rule states_lift) (wpsimp wp: thread_set_no_change_tcb_state)
  from use_valid[OF assms this refl] show "states s1 = states s" .
  show "endpoints s1 = endpoints s" by (rule use_valid[OF assms thread_set_endpoints refl])
qed

lemma plain_domain:
  assumes u: "x \<in> domain_cnodes use cn bits st" "pasObjectAbs aag (cur_thread st) = pasObjectAbs aag x"
    and run: "may_run aag U st" "ct_running st" and plan: "on_plan aag U use cn bits mt st"
  shows "plain_thread aag (channels aag U st) (cur_thread st) (view st)" and "may_answer st"
proof -
  let ?C = "channels aag U st" and ?t = "cur_thread st"
  have d: "pasObjectAbs aag x \<in> U" "only_channels aag ?C (pasObjectAbs aag x) st" "one_thread aag (pasObjectAbs aag x) st"
    using plan u(1) unfolding on_plan_def by blast+
  have inv: "invs st" using run(1) by (simp add: may_run_def)
  show "plain_thread aag ?C ?t (view st)"
    unfolding plain_own can_use_def
  proof (intro allI impI, elim exE conjE)
    fix c q n g i assume c: "caps_of_state st (?t, tcb_cnode_index 0) = Some (CNodeCap q n g)" "caps_of_state st (q, i) = Some c"
    have "pasObjectAbs aag q = pasObjectAbs aag x" using own_cnode_party[OF run(1) _ c(1)] u(2) d(1) by simp
    then show "plain_cap aag ?C c" using d(2) c(2) cnode_not_thread[OF inv c(1)] unfolding only_channels_def by blast
  qed
  have rules: "authority aag st \<subseteq> harmless U ?C" using rules_harmless[OF d(1)] run(1) by (auto simp: may_run_def)
  have "alone aag st" using d(3) u(2) inv unfolding alone_def one_thread_def by (metis tcb_at_invs)
  then show "may_answer st" using answer_allowed[OF rules _ inv active_from_running[OF run(2)]] by blast
qed

text \<open>
  A thread of a domain that gets grants enters the kernel. Whatever it asks for, one of three things
  happens to the messages. Nothing, or it adds one message with the badge of one of its own
  capabilities that has the write right, or it takes the first message at an endpoint for which it
  has the read right. The state \<open>m\<close> is \<open>s\<close> with the registers that the kernel has just saved.
\<close>

theorem domain_request:
  assumes step: "(((tc, s), KernelMode, Some ev), g') \<in> untrusted_step aag U" and go: "may_go_on aag U ((tc, s), KernelMode, Some ev)"
    and plan: "on_plan aag U use cn bits mt s"
    and x: "x \<in> domain_cnodes use cn bits s" "pasObjectAbs aag (cur_thread s) = pasObjectAbs aag x" and ev: "ev \<noteq> event.Interrupt"
  shows "\<exists>m. messages m = messages (mail s) \<and> waits_at m = waits_at (mail s)
     \<and> effect (can_use s (cur_thread s)) (cur_thread s) m (mail (snd (fst g')))"
proof -
  obtain tc' s' m' e' where g: "g' = ((tc', s'), m', e')" by (metis prod.exhaust)
  have ok: "may_run aag U s" "ct_running s" using go ev by simp_all
  have u: "pasObjectAbs aag x \<in> U" using plan x(1) unfolding on_plan_def by blast
  obtain uop where "(((tc, s), KernelMode, Some ev), ((tc', s'), m', e')) \<in> Step (ADT_A uop) ()"
    using step unfolding untrusted_step_def g by auto
  from this go have "\<exists>m. messages m = messages (mail s) \<and> waits_at m = waits_at (mail s)
     \<and> effect (can_use s (cur_thread s)) (cur_thread s) m (mail s')"
  proof (cases rule: step_shape)
    case (enter ev' r1 s1 r)
    have ev': "ev' = ev" using enter(2) by simp
    note s1 = saved_may_run[OF ok(1) u enter(4)] saved_on_plan[OF plan ok(1) u enter(4)]
    have run: "may_run aag U s1" "ct_running s1" "cur_thread s1 = cur_thread s" using s1(1) ok(2) by auto
    have caps: "caps_of_state s1 = caps_of_state s" using same_view_caps[OF saved_view[OF enter(4)]] by simp
    have x1: "x \<in> domain_cnodes use cn bits s1" "pasObjectAbs aag (cur_thread s1) = pasObjectAbs aag x"
      using x caps run(3) by (simp_all add: domain_cnodes_def)
    note d = plain_domain[OF x1 run(1,2) s1(2)]
    have e: "einvs s1" "schact_is_rct s1" using run(1) by (simp_all add: may_run_def)
    from request_effect[OF e(1) active_from_running[OF run(2)] e(2) d(2,1) ev enter(5)[unfolded ev']]
    have "effect (can_use s (cur_thread s)) (cur_thread s) (mail s1) (mail s')"
      using caps by (simp add: can_use_def[abs_def] run(3))
    moreover have "messages (mail s1) = messages (mail s)" "waits_at (mail s1) = waits_at (mail s)"
      using saved_mail[OF enter(4)] by (auto simp: mail_def intro!: ext)
    ultimately show ?thesis by blast
  next
    case machine
    then have "mail s' = mail s" unfolding only_machine_def by (auto intro: same_heap(2))
    then show ?thesis by (intro exI[of _ "mail s"]) (simp add: effect_def woken_def)
  qed
  then show ?thesis by (simp add: g)
qed

section \<open>Only the supervisor can send to the monitor\<close>

text \<open>
  \<open>y\<close> is the endpoint on which the monitor takes its requests, and \<open>L\<close> are all parties but the
  supervisor. The monitor itself is one of them: it holds that endpoint only to receive. Since it can
  give only what it has, nobody in \<open>L\<close> gets the right to send there, however often the monitor
  installs, narrows or takes back a grant.
\<close>

lemma saved_lacks:
  assumes A: "A = {Types.Read} \<or> A = sending" and ok: "may_run aag U s" "u \<in> U"
    and s1: "(r, s1) \<in> fst (save_registers tc t s)" and "lacks aag A x y s" "\<not> (x = u \<and> y = u)"
  shows "lacks aag A x y s1"
proof -
  have "pas_refined (for_state (running aag u) s) s1"
    by (rule use_valid[OF s1 save_registers_refined may_run_refined[OF ok]])
  from policy_lacks[OF A refined_authority[OF this] assms(5,6)] show ?thesis .
qed

lemma planned_step_lacks:
  assumes step: "(g, g') \<in> planned_step aag use mt" and go: "may_go_on aag U g"
    and plan: "on_plan aag U use cn bits mt (snd (fst g))" and some: "U \<noteq> {}"
    and l: "\<And>x. x \<in> L \<Longrightarrow> lacks aag sending x y (snd (fst g))" and L: "pasObjectAbs aag cn \<in> L" "y \<notin> L" and x: "x \<in> L"
  shows "lacks aag sending x y (snd (fst g'))"
proof -
  obtain tc s k e tc' s' k' e' where g: "g = ((tc, s), k, e)" "g' = ((tc', s'), k', e')" by (metis prod.exhaust)
  obtain u where u: "u \<in> U" using some by blast
  have ok: "may_run aag U s" and plan': "on_plan aag U use cn bits mt s" and l': "\<And>x. x \<in> L \<Longrightarrow> lacks aag sending x y s"
    using go plan l g by simp_all
  obtain uop where uop: "(((tc, s), k, e), ((tc', s'), k', e')) \<in> Step (ADT_A uop) ()"
    and mt: "ct_running s \<Longrightarrow> cur_thread s = mt"
    and entry: "\<And>ev r s1. k = KernelMode \<Longrightarrow> e = Some ev \<Longrightarrow> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)
          \<Longrightarrow> no_vcpu_active (arch_state s1)
            \<and> (ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1))"
    using step unfolding planned_step_def g by auto
  from uop go[unfolded g(1)] have "lacks aag sending x y s'"
  proof (cases rule: step_shape)
    case (enter ev r1 s1 r)
    note now = entry[OF enter(1,2,4)]
    note saved = saved_may_run[OF ok u enter(4)] saved_on_plan[OF plan' ok u enter(4)]
    have run: "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s1" "ct_running s1 \<Longrightarrow> cur_thread s1 = mt" using enter(3) saved(1) mt by auto
    have run1: "may_run aag U s1" using saved(1) by blast
    have l1: "\<And>x. x \<in> L \<Longrightarrow> lacks aag sending x y s1" by (rule saved_lacks[OF _ ok u enter(4) l']) (use L(2) in auto)
    note facts = u run1 saved(2) enter(5) run conjunct1[OF now] conjunct2[OF now]
    let ?V = "L \<times> {Types.SyncSend} \<times> {y}"
    have "keeps_out ?V x a y" if "(x, a, y) \<in> authority aag s'" for a
      by (rule monitor_entry_within[OF facts _ _ _ _ that]) (use l1 L in \<open>auto simp: lacks_def\<close>)
    from this[of Types.SyncSend] this[of Types.Call] show ?thesis using x by (auto simp: lacks_def)
  next
    case machine
    from machine_authority[OF machine(1), of aag] show ?thesis using l'[OF x] by (simp add: lacks_def)
  qed
  then show ?thesis by (simp add: g)
qed

theorem only_the_supervisor_sends:
  assumes run: "(g, g') \<in> (untrusted_step aag U \<union> planned_step aag use mt)\<^sup>*" and go: "may_go_on aag U g"
    and plan: "on_plan aag U use cn bits mt (snd (fst g))" and some: "U \<noteq> {}"
    and l: "\<And>x. x \<in> L \<Longrightarrow> lacks aag sending x (pasObjectAbs aag control) (snd (fst g))"
    and L: "pasObjectAbs aag cn \<in> L" "pasObjectAbs aag control \<notin> L"
    and t: "pasObjectAbs aag t \<in> L" "pasObjectAbs aag t \<in> U"
  shows "can_use (snd (fst g')) t (EndpointCap control b R) \<Longrightarrow> AllowWrite \<notin> R"
    and "(b, t, call) \<notin> set (messages (mail (snd (fst g'))) control)"
proof -
  let ?y = "pasObjectAbs aag control"
  have "may_go_on aag U g' \<and> on_plan aag U use cn bits mt (snd (fst g')) \<and> (\<forall>x \<in> L. lacks aag sending x ?y (snd (fst g')))"
    using run
  proof (induction rule: rtrancl_induct)
    case base
    show ?case using go plan l by blast
  next
    case (step h h')
    from step.IH have h: "may_go_on aag U h" "on_plan aag U use cn bits mt (snd (fst h))"
      and before: "\<And>x. x \<in> L \<Longrightarrow> lacks aag sending x ?y (snd (fst h))" by blast+
    have next': "may_go_on aag U h' \<and> on_plan aag U use cn bits mt (snd (fst h'))"
      by (rule planned_run_keeps_plan[OF _ h some]) (use step.hyps(2) in blast)
    have "lacks aag sending x ?y (snd (fst h'))" if x: "x \<in> L" for x
      using step.hyps(2)
    proof
      assume s: "(h, h') \<in> untrusted_step aag U"
      show ?thesis by (rule step_lacks[OF _ s h(1) before[OF x]]) (use x L(2) in auto)
    next
      assume s: "(h, h') \<in> planned_step aag use mt"
      show ?thesis by (rule planned_step_lacks[OF s h some before L x])
    qed
    then show ?case using next' by blast
  qed
  then have now: "may_run aag U (snd (fst g'))" "invs (snd (fst g'))" "lacks aag sending (pasObjectAbs aag t) ?y (snd (fst g'))"
    using go_facts[of aag U g'] t(1) by blast+
  show "can_use (snd (fst g')) t (EndpointCap control b R) \<Longrightarrow> AllowWrite \<notin> R" by (rule no_right_no_cap[OF now(1) t(2) now(3)])
  show "(b, t, call) \<notin> set (messages (mail (snd (fst g'))) control)" by (rule no_right_no_message[OF now(2,3)])
qed

section \<open>Interrupts and changes of thread leave memory alone\<close>

text \<open>
  \<open>calm\<close> in \<open>Agentic_Monitor_Bounds.thy\<close> says this of one address outside the message buffers. An
  interrupt writes to those either, since a signal passes on its badge in a register.
\<close>

definition still :: "(obj_ref \<Rightarrow> 8 word) \<Rightarrow> det_state \<Rightarrow> bool" where
  "still m s \<longleftrightarrow> underlying_memory (machine_state s) = m"

lemma still_updates [simp]:
  "still m (s\<lparr>kheap := k\<rparr>) = still m s" "still m (cdt_update a s) = still m s" "still m (is_original_cap_update b s) = still m s"
  "still m (cur_thread_update c s) = still m s" "still m (scheduler_action_update d s) = still m s"
  "still m (ready_queues_update e s) = still m s" "still m (arch_state_update f s) = still m s"
  "still m (domain_time_update g s) = still m s" "still m (domain_index_update h s) = still m s" "still m (cur_domain_update i s) = still m s"
  "still m (work_units_completed_update j s) = still m s" "still m (cdt_list_update k' s) = still m s"
  "still m (trans_state l s) = still m s" "still m (interrupt_states_update n s) = still m s"
  by (simp_all add: still_def)

lemma machine_still [wp]:
  assumes "\<And>P. f \<lbrace>\<lambda>ms. P (underlying_memory ms)\<rbrace>"
  shows "do_machine_op f \<lbrace>still m\<rbrace>"
  unfolding do_machine_op_def
  apply wpsimp
  apply (rename_tac s x ms)
  apply (drule_tac P1="\<lambda>um. um = underlying_memory (machine_state s)" in use_valid[OF _ assms])
   apply (rule refl)
  apply (simp add: still_def)
  done

lemma object_still [wp]: "set_object x ko \<lbrace>still m\<rbrace>"
  unfolding set_object_def by (wpsimp wp: get_object_wp)

crunch set_thread_state, as_user, set_simple_ko, set_bound_notification, thread_set, thread_set_time_slice, set_cap
  for still[wp]: "still m"
  (wp: crunch_wps dxo_wp_weak simp: crunch_simps)

lemma post_deletion_still [wp]: "AARCH64_A.arch_post_cap_deletion c \<lbrace>still m\<rbrace>"
  unfolding AARCH64_A.arch_post_cap_deletion_def by wp

lemma list_still [wp]: "empty_slot_ext a b \<lbrace>still m\<rbrace>"
  unfolding empty_slot_ext_def update_cdt_list_def set_cdt_list_def by wpsimp

crunch possible_switch_to, tcb_sched_action, reschedule_required, empty_slot
  for still[wp]: "still m"
  (wp: crunch_wps dxo_wp_weak simp: crunch_simps)

crunch cancel_all_ipc, cancel_all_signals, unbind_maybe_notification, fast_finalise, cap_delete_one, cancel_ipc, send_signal
  for still[wp]: "still m"
  (wp: crunch_wps mapM_x_wp' dxo_wp_weak simp: crunch_simps)

context Arch begin

crunch arch_prepare_next_domain, arch_switch_to_thread, arch_switch_to_idle_thread, arch_activate_idle_thread
  for still[wp]: "still m"
  (wp: crunch_wps simp: crunch_simps)

end

lemmas arch_still [wp] = Arch.arch_prepare_next_domain_still Arch.arch_switch_to_thread_still
  Arch.arch_switch_to_idle_thread_still Arch.arch_activate_idle_thread_still

crunch Schedule_A.schedule, activate_thread, timer_tick
  for still[wp]: "still m"
  (wp: crunch_wps dxo_wp_weak simp: crunch_simps)

lemma interrupt_still:
  "\<lbrace>\<lambda>s. still m s \<and> no_vcpu_active (arch_state s)\<rbrace> maybe_handle_interrupt \<lbrace>\<lambda>_. still m\<rbrace>"
proof -
  let ?P = "\<lambda>s. still m s \<and> no_vcpu_active (arch_state s)"
  have "\<lbrace>?P\<rbrace> handle_interrupt irq \<lbrace>\<lambda>_. still m\<rbrace>" for irq
    unfolding handle_interrupt_def AARCH64_A.arch_mask_irq_signal_def
    by (wpsimp wp: Arch.reserved_no_change get_cap_wp simp: get_irq_slot_def get_irq_state_def)
  moreover have "\<lbrace>?P\<rbrace> do_machine_op getActiveIRQ \<lbrace>\<lambda>_. ?P\<rbrace>"
    by (wpsimp wp: getActiveIRQ_inv dmo_wp simp: still_def)
  ultimately show ?thesis
    unfolding maybe_handle_interrupt_def AARCH64_A.handle_spurious_irq_def
    apply -
    apply (rule bind_wp_fwd, assumption)
    apply (rename_tac found, case_tac found; simp)
    apply wpsimp
    done
qed

theorem interrupt_keeps_memory:
  fixes st :: det_state
  assumes "no_vcpu_active (arch_state st)" and step: "(r, s) \<in> fst (call_kernel event.Interrupt st)"
  shows "underlying_memory (machine_state s) = underlying_memory (machine_state st)"
proof -
  let ?m = "underlying_memory (machine_state st)"
  have event: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event event.Interrupt \<lbrace>\<lambda>_. still ?m\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    by simp (rule hoare_weaken_pre, rule interrupt_still, simp add: assms(1) still_def)
  have "\<lbrace>\<lambda>s. s = st\<rbrace> call_kernel event.Interrupt \<lbrace>\<lambda>_. still ?m\<rbrace>"
    unfolding call_kernel_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. still ?m"])
     apply (rule validE_valid, rule handleE_wp[where F="\<lambda>_ _. False"], simp)
     apply (rule event)
    apply (simp only: K_bind_def)
    apply wp
    done
  from use_valid[OF step this] show ?thesis by (simp add: still_def)
qed

section \<open>The conditions can hold\<close>

context Arch begin

text \<open>
  In the example state the agent plays both parts: it is a domain that gets grants, and it is the
  only one that can send to the monitor. Everyone else, the monitor included, lacks that right.
\<close>

lemma who_can_ask:
  assumes "(x, a, Requests) \<in> authority example agent_at_work" "a \<in> sending"
  shows "x = Agent"
proof -
  have "belongs_to r = Agent" if "(r, a, q) \<in> state_objs_to_policy agent_at_work" and q: "belongs_to q = Requests" for r q
    using that(1) unfolding state_objs_to_policy_def
  proof (cases rule: state_bits_to_policy.cases)
    case (sbta_caps ptr cap)
    have "q = endpoint" using q by (simp add: belongs_to_def split: if_split_asm)
    then show ?thesis using sbta_caps every_cap[of ptr cap] assms(2)
      by (auto simp: cap_defs cap_auth_conferred_def arch_cap_auth_conferred_def cap_rights_to_auth_def
          reply_cap_rights_to_auth_def split: if_split_asm dest: page_auth)
  next
    case sbta_ts
    then obtain tcb where "kheap agent_at_work r = Some (TCB tcb)" "(q, a) \<in> tcb_st_to_auth (tcb_state tcb)"
      using ts_auth by blast
    then show ?thesis using assms(2)
      by (auto simp: agent_tcb_def monitor_tcb_def default_tcb_def init_idle_tcb_def
          dest!: init_kheap_TCB elim!: heap_cases objects_cases)
  next
    case (sbta_vref u v)
    then show ?thesis using vrefs_auth assms(2) by fastforce
  qed (use assms(2) in auto)
  moreover have "(x, a, Requests) \<notin> state_asids_to_policy example agent_at_work"
    using assms(2) unfolding state_asids_to_policy_arch_def
    by (auto elim!: state_asids_to_policy_aux.cases dest: vrefs_auth)
  moreover have "(x, a, Requests) \<notin> state_irqs_to_policy example agent_at_work"
    using irqs_auth[of x a Requests example agent_at_work] assms(2) by auto
  ultimately show ?thesis using assms(1) by (auto simp: authority_def auth_graph_map_def)
qed

theorem domains_witness:
  "may_go_on example {Agent} ((tc, agent_at_work), UserMode, None)
   \<and> on_plan example {Agent} example_use monitor_cnode 4 monitor_thread agent_at_work
   \<and> agent_cnode \<in> domain_cnodes example_use monitor_cnode 4 agent_at_work
   \<and> pasObjectAbs example (cur_thread agent_at_work) = pasObjectAbs example agent_cnode
   \<and> can_use agent_at_work agent_thread (EndpointCap endpoint 7 {AllowWrite, AllowGrantReply})
   \<and> (\<forall>x \<in> {Monitor, Channel, Nobody}. lacks example sending x (pasObjectAbs example endpoint) agent_at_work)
   \<and> pasObjectAbs example monitor_cnode \<in> {Monitor, Channel, Nobody} \<and> pasObjectAbs example endpoint \<notin> {Monitor, Channel, Nobody}"
proof -
  have "agent_cnode \<in> domain_cnodes example_use monitor_cnode 4 agent_at_work"
    by (auto simp: domain_cnodes_def example_use_def example_places monitor_slots intro!: exI[of _ "4 :: cptr"])
  moreover have "can_use agent_at_work agent_thread (EndpointCap endpoint 7 {AllowWrite, AllowGrantReply})"
    unfolding can_use_def using has_caps by blast
  moreover have "lacks example sending x Requests agent_at_work" if "x \<noteq> Agent" for x
    unfolding lacks_def using who_can_ask that by blast
  ultimately show ?thesis using planned_run_witness[of tc] by auto
qed

end

end
