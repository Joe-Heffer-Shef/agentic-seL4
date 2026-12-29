(*
 * Every message that waits for a tool is one that the core knows of, because each comes from a grant that the
 * core made. The steps of a domain change what the core knows of messages only as domain_changes in
 * Agentic_Kernel_View.thy says, and Agentic_C_Domains.thy in proofs/refinement shows that a domain in
 * the C proof makes the same changes.
 *)

theory Agentic_Domain_Shows
  imports Agentic_Domains Agentic_Kernel_Shows
begin

section \<open>A thread that waits to send\<close>

text \<open>
  \<open>queued s x e d r\<close>: the thread \<open>x\<close> waits to send at the endpoint \<open>e\<close>, with the badge in \<open>d\<close>, and its
  registers are \<open>r\<close>. The kernel has no copy of a message that waits. It reads the registers when a
  server takes the message, so they must not change before that.
\<close>

definition queued :: "det_state \<Rightarrow> obj_ref \<Rightarrow> obj_ref \<Rightarrow> sender_payload \<Rightarrow> (register \<Rightarrow> machine_word) \<Rightarrow> bool" where
  "queued s x e d r \<longleftrightarrow> states s x = Some (BlockedOnSend e d) \<and> registers_in x s = Some r"

text \<open>\<open>keeps_queued x Q\<close>: if \<open>x\<close> waits to send, then \<open>Q\<close> holds of its message.\<close>

definition queued_only :: "obj_ref \<Rightarrow> (obj_ref \<Rightarrow> sender_payload \<Rightarrow> (register \<Rightarrow> machine_word) option \<Rightarrow> bool) \<Rightarrow> det_state \<Rightarrow> bool" where
  "queued_only x Q s \<longleftrightarrow> (\<forall>e d. states s x = Some (BlockedOnSend e d) \<longrightarrow> Q e d (registers_in x s))"

lemma queued_lift:
  assumes "\<And>P. f \<lbrace>\<lambda>s. P (states s)\<rbrace>" "\<And>P. f \<lbrace>\<lambda>s. P (registers_in x s)\<rbrace>"
  shows "f \<lbrace>queued_only x Q\<rbrace>"
proof (rule validI)
  fix s r s' assume q: "queued_only x Q s" and step: "(r, s') \<in> fst (f s)"
  have "states s' = states s" by (rule use_valid[OF step assms(1) refl])
  moreover have "registers_in x s' = registers_in x s" by (rule use_valid[OF step assms(2) refl])
  ultimately show "queued_only x Q s'" using q by (simp add: queued_only_def)
qed

section \<open>What another party can do to it\<close>

lemma object_queued:
  assumes "integrity_obj_atomic aag activate subjects l ko ko'" "l \<notin> subjects"
    and "ko' = Some (TCB tcb')" "tcb_state tcb' = BlockedOnSend e d"
  shows "\<exists>tcb. ko = Some (TCB tcb) \<and> tcb_state tcb = BlockedOnSend e d
    \<and> AARCH64_A.arch_tcb_get_registers (tcb_arch tcb) = AARCH64_A.arch_tcb_get_registers (tcb_arch tcb')"
  using assms by (cases rule: integrity_obj_atomic.cases) (auto elim!: AARCH64.arch_integrity_obj_atomic.cases)

lemma queued_heap:
  "queued s x e d r \<longleftrightarrow> (\<exists>tcb. kheap s x = Some (TCB tcb) \<and> tcb_state tcb = BlockedOnSend e d
     \<and> AARCH64_A.arch_tcb_get_registers (tcb_arch tcb) = r)"
  by (auto simp: queued_def states_def registers_in_def get_tcb_def split: option.splits kernel_object.splits)

lemma others_queued:
  assumes "integrity aag X st s" "\<not> is_subject aag x" "queued s x e d r"
  shows "queued st x e d r"
proof -
  have "integrity_obj aag (pasMayActivate aag) {pasSubject aag} (pasObjectAbs aag x) (kheap st x) (kheap s x)"
    using assms(1) unfolding integrity_subjects_def by blast
  then have "\<forall>tcb'. kheap s x = Some (TCB tcb') \<and> tcb_state tcb' = BlockedOnSend e d \<longrightarrow>
      (\<exists>tcb. kheap st x = Some (TCB tcb) \<and> tcb_state tcb = BlockedOnSend e d
        \<and> AARCH64_A.arch_tcb_get_registers (tcb_arch tcb) = AARCH64_A.arch_tcb_get_registers (tcb_arch tcb'))"
    unfolding integrity_obj_def
  proof (induction rule: rtranclp_induct)
    case (step y z)
    then show ?case using object_queued[OF step.hyps(2)] assms(2) by (metis singletonD)
  qed blast
  then show ?thesis using assms(3) unfolding queued_heap by metis
qed

lemma machine_queued: "only_machine st s \<Longrightarrow> queued s x e d r = queued st x e d r"
  unfolding only_machine_def queued_heap by auto

lemma saved_queued:
  assumes "(r0, s1) \<in> fst (save_registers tc (cur_thread s) s)" "ct_running s \<or> ct_idle s"
  shows "queued s1 x e d r = queued s x e d r"
proof -
  obtain tcb where t: "kheap s (cur_thread s) = Some (TCB tcb)"
    "s1 = s\<lparr>kheap := (kheap s)(cur_thread s \<mapsto> TCB (tcb\<lparr>tcb_arch := arch_tcb_context_set tc (tcb_arch tcb)\<rparr>))\<rparr>"
    using registers_saved[OF assms(1)] by blast
  have "tcb_state tcb \<noteq> BlockedOnSend e d" using assms(2) t(1) by (auto simp: ct_in_state_def pred_tcb_at_def obj_at_def)
  then show ?thesis unfolding queued_heap t(2) using t(1) by auto
qed

section \<open>An interrupt\<close>

lemma state_queued [wp]:
  "\<lbrace>\<lambda>s. queued_only x Q s \<and> (t = x \<longrightarrow> (\<forall>e d. y \<noteq> BlockedOnSend e d))\<rbrace> set_thread_state t y \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
proof (rule validI, elim conjE)
  fix s r s' assume q: "queued_only x Q s" "t = x \<longrightarrow> (\<forall>e d. y \<noteq> BlockedOnSend e d)" and step: "(r, s') \<in> fst (set_thread_state t y s)"
  have "states s' = (states s)(t \<mapsto> y)" by (rule use_valid[OF step set_state]) simp
  moreover have "registers_in x s' = registers_in x s" by (rule use_valid[OF step set_thread_state_registers refl])
  ultimately show "queued_only x Q s'" using q by (auto simp: queued_only_def split: if_splits)
qed

lemma user_queued:
  "\<lbrace>\<lambda>s. queued_only x Q s \<and> (t = x \<longrightarrow> (\<forall>e d. states s x \<noteq> Some (BlockedOnSend e d)))\<rbrace> as_user t f \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
proof (rule validI, elim conjE)
  fix s r s' assume q: "queued_only x Q s" "t = x \<longrightarrow> (\<forall>e d. states s x \<noteq> Some (BlockedOnSend e d))" and step: "(r, s') \<in> fst (as_user t f s)"
  have "as_user t f \<lbrace>\<lambda>s. P (states s)\<rbrace>" for P by wp
  from use_valid[OF step this refl] have s: "states s' = states s" .
  show "queued_only x Q s'"
  proof (cases "t = x")
    case False
    then have "registers_in x s' = registers_in x s" by (intro use_valid[OF step as_user_registers refl]) simp
    then show ?thesis using q s by (simp add: queued_only_def)
  qed (use q s in \<open>simp add: queued_only_def\<close>)
qed

lemma same_queued [wp]:
  "do_machine_op f \<lbrace>queued_only x Q\<rbrace>" "set_simple_ko C p v \<lbrace>queued_only x Q\<rbrace>" "possible_switch_to t \<lbrace>queued_only x Q\<rbrace>"
    apply (rule queued_lift; wp memory_registers)
   apply (rule queued_lift; wp set_object_ref_registers)
  apply (rule queued_lift; wp schedule_registers)
  done

lemma wake_queued:
  assumes "\<And>e d. y \<noteq> BlockedOnSend e d"
  shows "\<lbrace>queued_only x Q\<rbrace> do set_thread_state t y; as_user t f; possible_switch_to t od \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
proof -
  let ?awake = "\<lambda>s. t = x \<longrightarrow> (\<forall>e d. states s x \<noteq> Some (BlockedOnSend e d))"
  have a: "\<lbrace>queued_only x Q\<rbrace> set_thread_state t y \<lbrace>\<lambda>_ s. queued_only x Q s \<and> ?awake s\<rbrace>"
  proof (rule validI)
    fix s r s' assume q: "queued_only x Q s" and step: "(r, s') \<in> fst (set_thread_state t y s)"
    have "queued_only x Q s'" by (rule use_valid[OF step state_queued]) (simp add: q assms)
    moreover have "states s' = (states s)(t \<mapsto> y)" by (rule use_valid[OF step set_state]) simp
    ultimately show "queued_only x Q s' \<and> ?awake s'" using assms by simp
  qed
  show ?thesis
    apply (rule bind_wp_fwd, rule a)
    apply (simp only: K_bind_def)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. queued_only x Q"])
     apply (rule user_queued)
    apply wp
    done
qed

lemma cancel_receive_queued:
  "\<lbrace>\<lambda>s. queued_only x Q s \<and> st_tcb_at receive_blocked t s\<rbrace> cancel_ipc t \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
  unfolding cancel_ipc_def
  apply (rule bind_wp[OF _ gts_sp])
  apply (rule_tac S="receive_blocked state" in hoare_gen_asm_spec)
   apply (auto simp: st_tcb_at_def obj_at_def)[1]
  apply (case_tac state; simp add: receive_blocked_def)
  apply (wpsimp simp: blocked_cancel_ipc_def get_blocking_object_def get_ep_queue_def wp: get_simple_ko_wp)
  done

lemma signal_queued: "\<lbrace>\<lambda>s. queued_only x Q s\<rbrace> send_signal n b \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
  unfolding send_signal_def
  apply (rule bind_wp[OF _ get_simple_ko_sp])
  apply (rename_tac e, case_tac "ntfn_obj e"; simp)
    apply (case_tac "ntfn_bound_tcb e"; simp)
     apply wpsimp
    apply (rename_tac t)
    apply (rule bind_wp[OF _ gts_sp])
    apply (rename_tac y, case_tac "receive_blocked y"; simp)
     apply (rule bind_wp_fwd[where Q'="\<lambda>_. queued_only x Q"])
      apply (rule hoare_weaken_pre, rule cancel_receive_queued)
      apply (auto simp: st_tcb_at_def obj_at_def)[1]
     apply (rule wake_queued[simplified K_bind_def], simp)
    apply wpsimp
   apply (simp add: update_waiting_ntfn_def)
   apply (rule bind_wp[OF _ assert_sp])
   apply (rule bind_wp_fwd[where Q'="\<lambda>_. queued_only x Q"], wpsimp)
   apply (rule wake_queued[simplified K_bind_def], simp)
  apply wpsimp
  done

lemma slice_queued: "thread_set_time_slice t k \<lbrace>queued_only x Q\<rbrace>"
  unfolding thread_set_time_slice_def
  by (rule queued_lift; wpsimp wp: thread_set_registers states_lift thread_set_no_change_tcb_state)

lemma sched_queued [wp]:
  "reschedule_required \<lbrace>queued_only x Q\<rbrace>" "tcb_sched_action g t \<lbrace>queued_only x Q\<rbrace>"
  by (rule queued_lift; (rule states_lift)?; wp sched_registers)+

lemma domain_time_queued [simp]: "queued_only x Q (domain_time_update h s) = queued_only x Q s"
  by (simp add: queued_only_def states_def registers_in_def get_tcb_def)

lemma tick_queued: "timer_tick \<lbrace>queued_only x Q\<rbrace>"
  unfolding timer_tick_def dec_domain_time_def
  by (wpsimp wp: slice_queued gts_wp thread_get_wp' hoare_drop_imps split_del: if_split)

lemma interrupt_queued:
  "\<lbrace>\<lambda>s. queued_only x Q s \<and> invs s \<and> no_vcpu_active (arch_state s)\<rbrace> maybe_handle_interrupt \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
proof -
  let ?P = "\<lambda>s. queued_only x Q s \<and> invs s \<and> no_vcpu_active (arch_state s)"
  have "\<lbrace>?P\<rbrace> handle_interrupt irq \<lbrace>\<lambda>_. queued_only x Q\<rbrace>" for irq
    unfolding handle_interrupt_def AARCH64_A.arch_mask_irq_signal_def
    by (wpsimp wp: signal_queued tick_queued Arch.reserved_no_change[where P="queued_only x Q"] get_cap_wp
          simp: get_irq_slot_def get_irq_state_def)
  moreover have "\<lbrace>?P\<rbrace> do_machine_op getActiveIRQ \<lbrace>\<lambda>_. ?P\<rbrace>" by wpsimp
  ultimately show ?thesis
    unfolding maybe_handle_interrupt_def AARCH64_A.handle_spurious_irq_def
    apply -
    apply (rule bind_wp_fwd, assumption)
    apply (rename_tac found, case_tac found; simp)
    apply wpsimp
    done
qed

text \<open>The end of each entry of the kernel, which may let another thread run.\<close>

lemma activate_queued: "activate_thread \<lbrace>queued_only x Q\<rbrace>"
proof -
  have run: "\<lbrace>\<lambda>s. queued_only x Q s \<and> st_tcb_at ((=) Structures_A.Restart) t s\<rbrace>
      do pc \<leftarrow> as_user t AARCH64.getRestartPC; as_user t (AARCH64.setNextPC pc); set_thread_state t Structures_A.Running od \<lbrace>\<lambda>_. queued_only x Q\<rbrace>" for t
  proof -
    let ?awake = "\<lambda>s. t = x \<longrightarrow> (\<forall>e d. states s x \<noteq> Some (BlockedOnSend e d))"
    have s: "as_user t f \<lbrace>\<lambda>s. queued_only x Q s \<and> ?awake s\<rbrace>" for f :: "'z user_monad"
    proof (rule validI, elim conjE)
      fix s r s' assume q: "queued_only x Q s" "?awake s" and step: "(r, s') \<in> fst (as_user t f s)"
      have "as_user t f \<lbrace>\<lambda>s. P (states s)\<rbrace>" for P by wp
      from use_valid[OF step this refl] have "states s' = states s" .
      moreover have "queued_only x Q s'" by (rule use_valid[OF step user_queued]) (simp add: q)
      ultimately show "queued_only x Q s' \<and> ?awake s'" using q(2) by simp
    qed
    show ?thesis
      apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. queued_only x Q s \<and> ?awake s"])
       apply (rule hoare_weaken_pre, rule s)
       apply (auto simp: states_st)[1]
      apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. queued_only x Q s \<and> ?awake s"])
       apply (rule s)
      apply (simp only: K_bind_def)
      apply (rule hoare_weaken_pre, rule state_queued, simp)
      done
  qed
  have idle: "arch_activate_idle_thread t \<lbrace>queued_only x Q\<rbrace>" for t
    by (wpsimp simp: AARCH64_A.arch_activate_idle_thread_def)
  show ?thesis
    unfolding activate_thread_def
    apply (rule bind_wp[OF _ gets_sp], rule bind_wp[OF _ gts_sp])
    apply (rename_tac t y, case_tac y; simp)
      apply (wpsimp)[1]
     apply (rule hoare_weaken_pre, rule run[simplified K_bind_def])
     apply (auto simp: st_tcb_at_def obj_at_def)[1]
    apply (wpsimp wp: idle)
    done
qed

lemma schedule_queued: "Schedule_A.schedule \<lbrace>queued_only x Q\<rbrace>"
  by (rule queued_lift; wp schedule_its_registers)

theorem interrupt_keeps_queued:
  assumes st: "invs st" "no_vcpu_active (arch_state st)" and step: "(r0, s) \<in> fst (call_kernel event.Interrupt st)"
    and q: "queued s x e d r"
  shows "queued st x e d r"
proof -
  let ?Q = "\<lambda>e d r. \<exists>r'. r = Some r' \<and> queued st x e d r'"
  have start: "queued_only x ?Q st"
    using st(1) unfolding queued_only_def queued_def
    by (auto simp: states_def registers_in_def)
  have event: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event event.Interrupt \<lbrace>\<lambda>_. queued_only x ?Q\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    by simp (rule hoare_weaken_pre, rule interrupt_queued, simp add: st start)
  have "\<lbrace>\<lambda>s. s = st\<rbrace> call_kernel event.Interrupt \<lbrace>\<lambda>_. queued_only x ?Q\<rbrace>"
    unfolding call_kernel_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. queued_only x ?Q"])
     apply (rule validE_valid, rule handleE_wp[where F="\<lambda>_ _. False"], simp)
     apply (rule event)
    apply (simp only: K_bind_def)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. queued_only x ?Q"])
     apply (rule schedule_queued)
    apply (rule activate_queued)
    done
  from use_valid[OF step this refl] show ?thesis using q unfolding queued_only_def queued_def by auto
qed

section \<open>One step of an untrusted party\<close>

text \<open>
  After any step of an untrusted party, a thread that waits to send was already waiting with the
  same message, or it is the thread that has just asked the kernel for something.
\<close>

theorem queued_step:
  assumes step: "(((tc, s), m, ev), g') \<in> untrusted_step aag U" and go: "may_go_on aag U ((tc, s), m, ev)"
    and plan: "on_plan aag U use cn bits mt s" and vcpu: "no_vcpu_active (arch_state s)"
    and q: "queued (snd (fst g')) x e d r"
  shows "queued s x e d r
    \<or> ct_running s \<and> pasObjectAbs aag x = pasObjectAbs aag (cur_thread s) \<and> m = KernelMode \<and> (\<exists>ev'. ev = Some ev' \<and> ev' \<noteq> event.Interrupt)"
proof -
  obtain tc' s' m' e' where g: "g' = ((tc', s'), m', e')" by (metis prod.exhaust)
  have q': "queued s' x e d r" using q by (simp add: g)
  have ok: "may_run aag U s" using go by simp
  obtain uop u where uop: "(((tc, s), m, ev), ((tc', s'), m', e')) \<in> Step (ADT_A uop) ()"
      and u: "u \<in> U" "ct_running s \<longrightarrow> pasObjectAbs aag (cur_thread s) = u"
    using step unfolding untrusted_step_def g by auto
  from uop go show ?thesis
  proof (cases rule: step_shape)
    case (enter ev' r1 s1 r')
    note s1 = saved_may_run[OF ok u(1) enter(4)] saved_on_plan[OF plan ok u(1) enter(4)]
    have run: "may_run aag U s1" "ct_running s1 = ct_running s" "cur_thread s1 = cur_thread s" using s1(1) by auto
    have earlier: "queued s1 x e d r \<Longrightarrow> queued s x e d r"
      using saved_queued[OF enter(4)] ok by (simp add: may_run_def)
    show ?thesis
    proof (cases "ev' = event.Interrupt")
      case True
      have "arch_state s1 = arch_state s" using registers_saved[OF enter(4)] by auto
      then have "no_vcpu_active (arch_state s1)" using vcpu by simp
      from interrupt_keeps_queued[OF _ this enter(5)[unfolded True] q'] show ?thesis using earlier run(1) by (simp add: may_run_def)
    next
      case False
      then have r: "ct_running s" using enter(3) by simp
      show ?thesis
      proof (cases "pasObjectAbs aag x = u")
        case True
        then show ?thesis using r u(2) enter(1,2) False by simp
      next
        case other: False
        have en: "enters aag u ev' s1" using u(2) r run by (simp add: enters_def)
        have running: "ev' \<noteq> event.Interrupt \<longrightarrow> ct_running s1" using r run by simp
        have "\<not> is_subject (for_state (running aag u) s1) x" using other by simp
        from others_queued[OF after_untrusted(3)[OF u(1) run(1) s1(2) enter(5) running en] this q'] show ?thesis using earlier by blast
      qed
    qed
  next
    case machine
    from machine_queued[OF machine(1)] q' show ?thesis by blast
  qed
qed

lemma untrusted_go:
  assumes "(g, g') \<in> untrusted_step aag U" "may_go_on aag U g" "on_plan aag U use cn bits mt (snd (fst g))" "U \<noteq> {}"
  shows "may_go_on aag U g'" "on_plan aag U use cn bits mt (snd (fst g'))"
  using planned_run_keeps_plan[of g g' aag U use mt cn bits] assms by blast+

lemma queued_message:
  assumes inv: "invs s" and q: "queued s x e d r"
  shows "(sender_badge d, x, sender_is_call d) \<in> set (messages (mail s) e)"
proof -
  have "st_tcb_at ((=) (BlockedOnSend e d)) x s" using q by (auto simp: queued_def states_st)
  from sym_refs_st_tcb_atD[OF this invs_sym_refs[OF inv]] obtain ko where "ko_at ko e s" "(x, EPSend) \<in> refs_of ko"
    by (fastforce simp: obj_at_def)
  then obtain q' where e: "endpoints s e = Some (SendEP q')" "x \<in> set q'"
    by (cases ko) (auto simp: endpoints_def obj_at_def refs_of_def ep_q_refs_of_def ntfn_q_refs_of_def ntfn_bound_refs_def tcb_st_refs_of_def
        tcb_bound_refs_def split: endpoint.splits ntfn.splits thread_state.splits option.splits)
  let ?m = "\<lambda>x. case states s x of Some (BlockedOnSend _ d) \<Rightarrow> (sender_badge d, x, sender_is_call d) | _ \<Rightarrow> (0, x, False)"
  have "?m x \<in> ?m ` set q'" using e(2) by (rule imageI)
  then show ?thesis using e(1) q by (simp add: mail_def queued_def)
qed

lemma queued_before:
  assumes "invs s" "(b, x, c) \<in> set (messages (mail s) e)"
  shows "\<exists>d. states s x = Some (BlockedOnSend e d)"
proof -
  have ok: "queues_ok (mail s)" by (rule queues_from_invs[OF assms(1)])
  let ?m = "\<lambda>x. case states s x of Some (BlockedOnSend _ d) \<Rightarrow> (sender_badge d, x, sender_is_call d) | _ \<Rightarrow> (0, x, False)"
  have m: "messages (mail s) e = (case endpoints s e of Some (SendEP q) \<Rightarrow> map ?m q | _ \<Rightarrow> [])" by (simp add: mail_def)
  have who: "fst (snd (?m z)) = z" for z by (simp split: option.splits thread_state.splits)
  obtain q where q: "endpoints s e = Some (SendEP q)" "(b, x, c) \<in> ?m ` set q"
    using assms(2) unfolding m by (cases "endpoints s e"; simp; rename_tac p, case_tac p; auto)
  then obtain z where z: "z \<in> set q" "(b, x, c) = ?m z" by blast
  have "x = z" using who[of z] unfolding z(2)[symmetric] by simp
  then have "x \<in> set q" using z(1) by simp
  then show ?thesis using ok q(1) by (simp add: mail_def)
qed

text \<open>If it has just asked, and belongs to a domain that gets grants, it holds the capability for that endpoint and badge.\<close>

theorem domain_queued:
  assumes step: "(((tc, s), KernelMode, Some ev), g') \<in> untrusted_step aag U" and go: "may_go_on aag U ((tc, s), KernelMode, Some ev)"
    and plan: "on_plan aag U use cn bits mt s" and some: "U \<noteq> {}"
    and y: "y \<in> domain_cnodes use cn bits s" "pasObjectAbs aag (cur_thread s) = pasObjectAbs aag y" and ev: "ev \<noteq> event.Interrupt"
    and q: "queued (snd (fst g')) (cur_thread s) e d r"
  shows "\<exists>R. can_use s (cur_thread s) (EndpointCap e (sender_badge d) R) \<and> AllowWrite \<in> R"
proof -
  let ?t = "cur_thread s" and ?s' = "snd (fst g')"
  obtain m where m: "messages m = messages (mail s)" "effect (can_use s ?t) ?t m (mail ?s')"
    using domain_request[OF step go plan y ev] by blast
  have plan': "on_plan aag U use cn bits mt (snd (fst ((tc, s), KernelMode, Some ev)))" using plan by simp
  have inv: "invs s" "invs ?s'" using go_facts(2)[OF go] go_facts(2)[OF untrusted_go(1)[OF step go plan' some]] by simp_all
  have run: "ct_running s" using go ev by simp
  have new: "(sender_badge d, ?t, sender_is_call d) \<in> set (messages (mail ?s') e)" by (rule queued_message[OF inv(2) q])
  have old: "(b, ?t, c) \<notin> set (messages m e')" for b c e'
    using queued_before[OF inv(1), of b ?t c e'] run unfolding m(1)
    by (auto simp: ct_in_state_def st_tcb_at_def obj_at_def states_def get_tcb_def)
  from m(2) consider "messages (mail ?s') = messages m" | "sent (can_use s ?t) ?t m (mail ?s')" | "taken_by (can_use s ?t) ?t m (mail ?s')"
    unfolding effect_def by blast
  then show ?thesis
  proof cases
    case 1
    then show ?thesis using new old by simp
  next
    case 2
    then obtain ep b R call where s: "can_use s ?t (EndpointCap ep b R)" "AllowWrite \<in> R"
        "messages (mail ?s') = (messages m)(ep := messages m ep @ [(b, ?t, call)])"
      unfolding sent_def by blast
    have "e = ep \<and> sender_badge d = b" using new old[of _ _ e] unfolding s(3) by (auto split: if_splits)
    then show ?thesis using s(1,2) by blast
  next
    case 3
    then obtain ep where "messages (mail ?s') = (messages m)(ep := tl (messages m ep))" unfolding taken_by_def by blast
    then have "(sender_badge d, ?t, sender_is_call d) \<in> set (messages m e)"
      using new by (cases "messages m ep") (auto split: if_splits)
    then show ?thesis using old by blast
  qed
qed

section \<open>The threads of a domain\<close>

text \<open>No step of an untrusted party makes or removes a thread of a domain.\<close>

lemma domain_threads:
  assumes step: "(g, g') \<in> untrusted_step aag U" and go: "may_go_on aag U g"
    and plan: "on_plan aag U use cn bits mt (snd (fst g))"
    and x: "x \<in> domain_cnodes use cn bits (snd (fst g))" and mine: "pasObjectAbs aag q = pasObjectAbs aag x"
  shows "tcb_at q (snd (fst g')) = tcb_at q (snd (fst g))"
proof -
  obtain tc s m e tc' s' m' e' where g: "g = ((tc, s), m, e)" "g' = ((tc', s'), m', e')" by (metis prod.exhaust)
  let ?N = "needed use cn bits"
  have ok: "may_run aag U s" and plan': "on_plan aag U use cn bits mt s" and x': "x \<in> domain_cnodes use cn bits s"
    using go plan x g by simp_all
  have seen: "tcb_at q s1 = tcb_at q s" "caps_of_state s1 = caps_of_state s" if "view s1 = view s" for s1
    using that by (auto simp: view_def dest: fun_cong[where x=q])
  have "tcb_at q s' = tcb_at q s"
    using step[unfolded g] go[unfolded g(1)]
  proof (cases rule: step_cases)
    case (enter u ev s1 r r1)
    note v = seen[OF saved_view[OF enter(2)]]
    have x1: "x \<in> domain_cnodes use cn bits s1" using x' by (simp add: domain_cnodes_def v(2))
    note p = saved_on_plan[OF plan' ok enter(1,2)]
    have running: "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s1" using enter(5) by (simp add: enters_def)
    have inv: "invs s1" using enter(4) by (simp add: may_run_def)
    have k: "tcb_at q s' = tcb_at q s1" if "kept aag C {} ?N S s1 s'" for C S
      using that by (auto simp: kept_view_def view_def dest: fun_cong[where x=q])
    have "tcb_at q s' = tcb_at q s1"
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
        from domain_keeps[OF enter(1,4) p enter(3) running plan_kept[OF p] x1 \<open>ct_running s1\<close> t[unfolded True]]
        show ?thesis by (rule k)
      next
        case False
        note after = after_untrusted[OF enter(1,4) p enter(3) running enter(5)]
        have "\<not> is_subject (for_state (running aag u) s1) q" using False mine by simp
        from object_kept_threads[OF objects_kept[OF after(3) this]] show ?thesis by simp
      qed
    qed
    then show ?thesis unfolding v(1) .
  next
    case (compute u uop r)
    have "only_machine s s'" by (rule use_valid[OF compute(4) program_only_machine]) (rule only_machine_refl)
    from seen(1)[OF machine_view_same[OF this]] show ?thesis .
  next
    case (interrupt r)
    have "only_machine s s'" by (rule use_valid[OF interrupt(1) irq_only_machine]) (rule only_machine_refl)
    from seen(1)[OF machine_view_same[OF this]] show ?thesis .
  qed
  then show ?thesis by (simp add: g)
qed

section \<open>The messages that wait for a tool\<close>

context grant_slots_planned
begin

text \<open>
  \<open>named d\<close> is what the core calls the domain \<open>d\<close>. \<open>said\<close> reads the text of a message from the
  registers of the thread that sends it. It can be any function. A buffer that the message refers to is not part of
  it, because the server reads that later.

  Each message that waits at a tool's endpoint is one that the core knows: it waits in the queue \<open>q\<close>, or
  is a call in \<open>f\<close> that has no answer yet. The core may know of more, since seL4 forgets the message of a
  domain that the monitor suspends, and a server may have taken it.
\<close>

definition messages_shown :: "('d \<Rightarrow> string) \<Rightarrow> ((register \<Rightarrow> machine_word) \<Rightarrow> string) \<Rightarrow> det_state
    \<Rightarrow> (32 word \<Rightarrow> waiting) \<Rightarrow> (32 word \<Rightarrow> waiting) \<Rightarrow> bool" where
  "messages_shown named said s q f \<longleftrightarrow> (\<forall>x obj p r. obj \<in> tools \<and> queued s x (ep obj) p r \<longrightarrow>
     (\<exists>d. pasObjectAbs aag x = pasObjectAbs aag (cnode d) \<and> (unat (sender_badge p), named d, said r) \<in> set (q obj) \<union> set (f obj)))"

text \<open>
  Two facts about the start that no step here changes. A domain has a capability to send to a tool only in its slots for
  grants, and no other untrusted party can send to a tool.
\<close>

definition only_by_grant :: "det_state \<Rightarrow> bool" where
  "only_by_grant s \<longleftrightarrow> (\<forall>d q i obj b R. pasObjectAbs aag q = pasObjectAbs aag (cnode d) \<and> \<not> tcb_at q s \<and> obj \<in> tools
     \<and> caps_of_state s (q, i) = Some (EndpointCap (ep obj) b R) \<and> AllowWrite \<in> R \<longrightarrow> (q, i) \<in> call_slot ` keys \<union> send_slot ` keys)"

definition others_cannot_send :: "det_state \<Rightarrow> bool" where
  "others_cannot_send s \<longleftrightarrow> (\<forall>y \<in> U - range (\<lambda>d. pasObjectAbs aag (cnode d)). \<forall>obj \<in> tools.
     y \<noteq> pasObjectAbs aag (ep obj) \<and> lacks aag sending y (pasObjectAbs aag (ep obj)) s)"

text \<open>What an action of the domain \<open>d\<close> can add: one message, with a badge and an object that the core granted to it.\<close>

definition adds_message :: "'d \<Rightarrow> ('d key \<Rightarrow> grant option) \<Rightarrow> ('d \<Rightarrow> string) \<Rightarrow> (32 word \<Rightarrow> waiting) \<Rightarrow> (32 word \<Rightarrow> waiting)
    \<Rightarrow> (32 word \<Rightarrow> waiting) \<Rightarrow> (32 word \<Rightarrow> waiting) \<Rightarrow> bool" where
  "adds_message d caps named q f q' f' \<longleftrightarrow> (\<exists>sl obj r b txt. (d, sl) \<in> keys \<and> caps (d, sl) = Some (obj, r, b) \<and> b \<noteq> 0 \<and>
     (may_write r \<and> q' = q(obj := q obj @ [(unat b, named d, txt)]) \<and> f' = f
    \<or> may_call r \<and> f' = f(obj := f obj @ [(unat b, named d, txt)]) \<and> q' = q))"

lemma holder_node:
  assumes "in_place g middle caps" shows "cnode d \<in> domain_cnodes use cn bits (snd (fst g))"
  using here_plan(4)[OF assms] nodes[of d] unfolding nodes_held_def domain_cnodes_def by blast

lemma granted:
  assumes here: "in_place g middle caps" and slot: "l \<in> call_slot ` keys \<union> send_slot ` keys"
    and c: "caps_of_state (snd (fst g)) l = Some (EndpointCap e b R)"
  obtains d sl obj r v where "(d, sl) \<in> keys" "caps (d, sl) = Some (obj, r, v)" "fst l = cnode d" "e = ep obj" "b = ucast v"
    "may_write r \<or> may_call r" "v \<noteq> 0"
proof -
  obtain k where k: "k \<in> keys" "l = call_slot k \<or> l = send_slot k" using slot by blast
  have "shows_grant ep spares (needed use cn bits) (map_option own_slot (middle k)) (call_slot k) (send_slot k) (view (snd (fst g))) (caps k)"
    using here k(1) unfolding in_place_def matches_def by blast
  then obtain obj r v where "caps k = Some (obj, r, v)" "e = ep obj" "b = ucast v" "may_write r \<or> may_call r" "v \<noteq> 0"
    using c k(2) by (cases "middle k"; cases "caps k")
      (auto simp: seat_def view_def call_cap_def send_cap_def split: if_splits)
  moreover have "fst l = cnode (fst k)" using k(2) by (cases k) (auto simp: call_slot_def send_slot_def)
  ultimately show ?thesis using that[of "fst k" "snd k"] k(1) by simp
qed

theorem domain_step_shown:
  assumes step: "(g, g') \<in> untrusted_step aag U" and here: "in_place g middle caps" and vcpu: "no_vcpu_active (arch_state (snd (fst g)))"
    and one: "inj_on ep tools" and only: "\<forall>k obj r b. caps k = Some (obj, r, b) \<longrightarrow> obj \<in> tools"
    and shown: "messages_shown named said (snd (fst g)) q f" and slots: "only_by_grant (snd (fst g))" and others: "others_cannot_send (snd (fst g))"
  shows "\<exists>q' f'. messages_shown named said (snd (fst g')) q' f' \<and> (q' = q \<and> f' = f \<or> (\<exists>d. ct_running (snd (fst g))
      \<and> pasObjectAbs aag (cur_thread (snd (fst g))) = pasObjectAbs aag (cnode d) \<and> adds_message d caps named q f q' f'))"
    and "in_place g' middle caps" and "only_by_grant (snd (fst g'))" and "others_cannot_send (snd (fst g'))"
proof -
  let ?s = "snd (fst g)" and ?s' = "snd (fst g')"
  have other: "(g, g') \<in> other_step aag U use mt" using step by blast
  note go = here_plan(1)[OF here] and plan = here_plan(2)[OF here]
  note go' = untrusted_go(1)[OF step go plan some] and plan' = untrusted_go(2)[OF step go plan some]
  show "in_place g' middle caps" by (rule others_in_place[OF other here])
  show others': "others_cannot_send ?s'" unfolding others_cannot_send_def
  proof (intro ballI conjI)
    fix y obj assume y: "y \<in> U - range (\<lambda>d. pasObjectAbs aag (cnode d))" "obj \<in> tools"
    show n: "y \<noteq> pasObjectAbs aag (ep obj)" using others y unfolding others_cannot_send_def by blast
    show "lacks aag sending y (pasObjectAbs aag (ep obj)) ?s'"
      by (rule run_lacks[OF disjI2[OF refl] r_into_rtrancl[OF step] go]) (use others y n in \<open>auto simp: others_cannot_send_def\<close>)
  qed
  show "only_by_grant ?s'" unfolding only_by_grant_def
  proof (intro allI impI, elim conjE)
    fix d l i obj b R assume l: "pasObjectAbs aag l = pasObjectAbs aag (cnode d)" "\<not> tcb_at l ?s'" "obj \<in> tools"
      and c: "caps_of_state ?s' (l, i) = Some (EndpointCap (ep obj) b R)" "AllowWrite \<in> R"
    note node = holder_node[OF here, of d]
    have t: "\<not> tcb_at l ?s" using l(2) domain_threads[OF step go plan node l(1)] by simp
    obtain C where "may_become aag C {} (needed use cn bits) (l, i) (caps_of_state ?s (l, i)) (caps_of_state ?s' (l, i))"
      using domain_slot_step[OF other go plan some node, of "(l, i)"] l(1) t by (auto simp: watched_def)
    then have "caps_of_state ?s (l, i) = Some (EndpointCap (ep obj) b R)"
      unfolding may_become_def c(1) by (auto simp: same_frame_def)
    then show "(l, i) \<in> call_slot ` keys \<union> send_slot ` keys" using slots l(1,3) t c(2) unfolding only_by_grant_def by blast
  qed
  let ?t = "cur_thread (snd (fst g))"
  have known: "queued ?s x (ep obj) p r \<or> x = ?t \<and> ct_running ?s \<and> (\<exists>d sl r' v. (d, sl) \<in> keys \<and> caps (d, sl) = Some (obj, r', v)
      \<and> pasObjectAbs aag ?t = pasObjectAbs aag (cnode d) \<and> sender_badge p = ucast v \<and> v \<noteq> 0 \<and> (may_write r' \<or> may_call r'))"
    if obj: "obj \<in> tools" and q: "queued ?s' x (ep obj) p r" for x obj p r
  proof (cases "queued ?s x (ep obj) p r")
    case False
    obtain tc s m e where g: "g = ((tc, s), m, e)" by (metis prod.exhaust)
    from queued_step[OF step[unfolded g] go[unfolded g] plan[unfolded g fst_conv snd_conv] vcpu[unfolded g fst_conv snd_conv] q] False
    obtain ev where ev: "ct_running s" "pasObjectAbs aag x = pasObjectAbs aag ?t" "m = KernelMode" "e = Some ev" "ev \<noteq> event.Interrupt"
      by (auto simp: g)
    have t: "pasObjectAbs aag ?t \<in> U" using step ev(1) unfolding untrusted_step_def g by auto
    have m: "(sender_badge p, x, sender_is_call p) \<in> set (messages (mail ?s') (ep obj))"
      by (rule queued_message[OF go_facts(2)[OF go'] q])
    have "pasObjectAbs aag ?t \<in> range (\<lambda>d. pasObjectAbs aag (cnode d))"
    proof (rule ccontr)
      assume "pasObjectAbs aag ?t \<notin> range (\<lambda>d. pasObjectAbs aag (cnode d))"
      then have "lacks aag sending (pasObjectAbs aag x) (pasObjectAbs aag (ep obj)) ?s'"
        using others' t obj unfolding others_cannot_send_def ev(2) by blast
      from no_right_no_message[OF go_facts(2)[OF go'] this] m show False by blast
    qed
    then obtain d where d: "pasObjectAbs aag ?t = pasObjectAbs aag (cnode d)" by blast
    note node = holder_node[OF here, of d]
    have "tcb_at x ?s'" using q by (auto simp: queued_heap obj_at_def is_tcb)
    then have "tcb_at x ?s" using domain_threads[OF step go plan node] ev(2) d by simp
    moreover have "tcb_at ?t ?s" using go_facts(2)[OF go] by (simp add: invs_def cur_tcb_def)
    moreover have "one_thread aag (pasObjectAbs aag (cnode d)) ?s" using plan node unfolding on_plan_def by blast
    ultimately have x: "x = ?t" using ev(2) d unfolding one_thread_def by metis
    obtain R where R: "can_use ?s ?t (EndpointCap (ep obj) (sender_badge p) R)" "AllowWrite \<in> R"
      using domain_queued[OF step[unfolded g ev(3,4)] go[unfolded g ev(3,4)] plan[unfolded g fst_conv snd_conv] some
          node[unfolded g fst_conv snd_conv] _ ev(5)] d q unfolding x by (auto simp: g) blast
    obtain l n b i where l: "caps_of_state ?s (?t, tcb_cnode_index 0) = Some (CNodeCap l n b)"
        "caps_of_state ?s (l, i) = Some (EndpointCap (ep obj) (sender_badge p) R)"
      using R(1) unfolding can_use_def by blast
    have at: "pasObjectAbs aag l = pasObjectAbs aag ?t" "\<not> tcb_at l ?s"
      by (rule own_cnode_party[OF go_facts(1)[OF go] t l(1)], rule cnode_not_thread[OF go_facts(2)[OF go] l(1)])
    have place: "(l, i) \<in> call_slot ` keys \<union> send_slot ` keys"
      using slots at d obj l(2) R(2) unfolding only_by_grant_def by metis
    obtain d' sl obj' r' v where k: "(d', sl) \<in> keys" "caps (d', sl) = Some (obj', r', v)" "l = cnode d'"
        "ep obj = ep obj'" "sender_badge p = ucast v" "may_write r' \<or> may_call r'" "v \<noteq> 0"
      by (rule granted[OF here place l(2)]) (rule that, assumption+, simp_all)
    have "obj' \<in> tools" using only k(2) by blast
    then have "obj' = obj" using inj_onD[OF one k(4) obj] by simp
    then show ?thesis using x k at(1) ev(1) unfolding g fst_conv snd_conv by metis
  qed simp
  show "\<exists>q' f'. messages_shown named said ?s' q' f' \<and> (q' = q \<and> f' = f \<or> (\<exists>d. ct_running ?s
      \<and> pasObjectAbs aag ?t = pasObjectAbs aag (cnode d) \<and> adds_message d caps named q f q' f'))"
  proof (cases "\<exists>obj p r. obj \<in> tools \<and> queued ?s' ?t (ep obj) p r \<and> \<not> queued ?s ?t (ep obj) p r")
    case True
    then obtain obj p r where new: "obj \<in> tools" "queued ?s' ?t (ep obj) p r" "\<not> queued ?s ?t (ep obj) p r" by blast
    from known[OF new(1,2)] new(3) have run: "ct_running ?s" by blast
    from known[OF new(1,2)] new(3) obtain d sl r' v where k: "(d, sl) \<in> keys" "caps (d, sl) = Some (obj, r', v)"
        "pasObjectAbs aag ?t = pasObjectAbs aag (cnode d)" "sender_badge p = ucast v" "may_write r' \<or> may_call r'" "v \<noteq> 0" by blast
    let ?m = "(unat v, named d, said r)"
    define q' f' where "q' = (if may_write r' then q(obj := q obj @ [?m]) else q)" and "f' = (if may_write r' then f else f(obj := f obj @ [?m]))"
    have adds: "adds_message d caps named q f q' f'"
      using k(1,2,5,6) unfolding adds_message_def q'_def f'_def by (cases "may_write r'") (simp_all, blast+)
    have more: "set (q o') \<union> set (f o') \<subseteq> set (q' o') \<union> set (f' o')" "?m \<in> set (q' obj) \<union> set (f' obj)" for o'
      unfolding q'_def f'_def by auto
    have b: "unat (sender_badge p) = unat v" unfolding k(4) by (simp add: unat_ucast_up_simp)
    have "messages_shown named said ?s' q' f'" unfolding messages_shown_def
    proof (intro allI impI, elim conjE)
      fix x o' p' r2 assume a: "o' \<in> tools" "queued ?s' x (ep o') p' r2"
      show "\<exists>d. pasObjectAbs aag x = pasObjectAbs aag (cnode d) \<and> (unat (sender_badge p'), named d, said r2) \<in> set (q' o') \<union> set (f' o')"
      proof (cases "queued ?s x (ep o') p' r2")
        case True
        then show ?thesis using shown a(1) more(1)[of o'] unfolding messages_shown_def by blast
      next
        case False
        then have x: "x = ?t" using known[OF a] by blast
        have "ep o' = ep obj" "p' = p" "r2 = r" using a(2) new(2) unfolding x queued_def by auto
        moreover from this have "o' = obj" using one a(1) new(1) by (auto dest: inj_onD)
        ultimately show ?thesis using k(3) more(2) b unfolding x by metis
      qed
    qed
    then show ?thesis using adds run k(3) by blast
  next
    case False
    have "messages_shown named said ?s' q f"
      using shown known False unfolding messages_shown_def by metis
    then show ?thesis by blast
  qed
qed

end

section \<open>A step of a domain changes what the core knows as the C proof allows\<close>

text \<open>
  The rules of \<open>domain_changes\<close>, in the terms of the image: each domain has slots 1 to \<open>most\<close>. \<open>M\<close> says
  which objects are memory. Nothing here depends on it.
\<close>

context sel4_kernel
begin

definition sel4_rules :: "(32 word \<Rightarrow> bool) \<Rightarrow> 32 word domain_rules" where
  "sel4_rules M = \<lparr>r_tool = \<lambda>obj. obj \<in> tools, r_memory = M, r_writes = \<lambda>r. r AND 2 \<noteq> 0, r_calls = \<lambda>r. r AND 4 \<noteq> 0,
     r_slot = \<lambda>sl. 1 \<le> sl \<and> unat sl \<le> unat most, r_number = unat\<rparr>"

text \<open>What the state shows of the grants of tools and the messages, with what keeps the messages to the grants.\<close>

definition shows_messages :: "('d \<Rightarrow> string) \<Rightarrow> ((register \<Rightarrow> machine_word) \<Rightarrow> string) \<Rightarrow> 'd sel4 \<Rightarrow> 32 word shown \<Rightarrow> bool" where
  "shows_messages named said = (\<lambda>(g, middle) k. shows_tools (g, middle) (tool_grants k)
     \<and> messages_shown named said (snd (fst g)) (s_queue k) (s_inflight k)
     \<and> only_by_grant (snd (fst g)) \<and> others_cannot_send (snd (fst g)))"

theorem domain_changes_follow:
  assumes one: "inj_on ep tools" and step: "(g, g') \<in> untrusted_step aag U" and vcpu: "no_vcpu_active (arch_state (snd (fst g)))"
    and shown: "shows_messages named said (g, middle) k"
  shows "\<exists>k'. shows_messages named said (g', middle) k' \<and> (k' = k \<or> (\<exists>d. \<not> stopped (snd (fst g)) (thread d)
     \<and> domain_changes (sel4_rules M) (num d) (named d) k k'))"
proof -
  let ?s = "snd (fst g)" and ?s' = "snd (fst g')" and ?caps = "caps_in (tool_grants k)"
  have here: "in_place g middle ?caps" and held: "threads_held (caps_of_state ?s)"
    and numbered: "\<forall>n sl. tool_grants k n sl \<noteq> None \<longrightarrow> (\<exists>d. n = num d \<and> (d, sl) \<in> keys)"
    and now: "messages_shown named said ?s (s_queue k) (s_inflight k)" "only_by_grant ?s" "others_cannot_send ?s"
    using shown unfolding shows_messages_def shows_tools_def prod.case by blast+
  have only: "obj \<in> tools" "s_grants k (num d) sl = Some (obj, r, b)" if "?caps (d, sl) = Some (obj, r, b)" for d sl obj r b
    using that by (auto simp: caps_in_def grants_of_def split: option.splits if_splits)
  have only': "\<forall>l obj r b. ?caps l = Some (obj, r, b) \<longrightarrow> obj \<in> tools" using only(1) by (metis surj_pair)
  note after = domain_step_shown[OF step here vcpu one only' now]
  have run: "(g, g') \<in> (untrusted_step aag U \<union> planned_step aag use mt)\<^sup>*" using step by blast
  have kept: "shows_tools (g', middle) (tool_grants k)"
    unfolding shows_tools_def prod.case using after(2) threads_stay[OF run here held] numbered by blast
  from after(1) obtain q f where qf: "messages_shown named said ?s' q f"
    and how: "q = s_queue k \<and> f = s_inflight k \<or> (\<exists>d. ct_running ?s \<and> pasObjectAbs aag (cur_thread ?s) = pasObjectAbs aag (cnode d)
      \<and> adds_message d ?caps named (s_queue k) (s_inflight k) q f)" by blast
  let ?k = "k\<lparr>s_queue := q, s_inflight := f\<rparr>"
  have "shows_messages named said (g', middle) ?k" using qf kept after(3,4) unfolding shows_messages_def by simp
  moreover have "?k = k \<or> (\<exists>d. \<not> stopped ?s (thread d) \<and> domain_changes (sel4_rules M) (num d) (named d) k ?k)"
    using how
  proof (elim disjE exE conjE)
    assume "q = s_queue k" "f = s_inflight k"
    then show ?thesis by simp
  next
    fix d assume d: "ct_running ?s" "pasObjectAbs aag (cur_thread ?s) = pasObjectAbs aag (cnode d)"
      and adds: "adds_message d ?caps named (s_queue k) (s_inflight k) q f"
    have "\<not> stopped ?s (thread d)"
    proof
      assume st: "stopped ?s (thread d)"
      then have "tcb_at (thread d) ?s" "tcb_at (cur_thread ?s) ?s"
        using d(1) by (auto simp: stopped_st ct_in_state_def dest: st_tcb_at_tcb_at)
      moreover have "one_thread aag (pasObjectAbs aag (cnode d)) ?s"
        using here_plan(2)[OF here] holder_node[OF here, of d] unfolding on_plan_def by blast
      ultimately have "thread d = cur_thread ?s" using threads(2)[of d] d(2) unfolding one_thread_def by metis
      then show False using st d(1) by (auto simp: stopped_st ct_in_state_def st_tcb_at_def obj_at_def)
    qed
    moreover obtain sl obj r b t where a: "(d, sl) \<in> keys" "?caps (d, sl) = Some (obj, r, b)" "b \<noteq> 0"
        "may_write r \<and> q = (s_queue k)(obj := s_queue k obj @ [(unat b, named d, t)]) \<and> f = s_inflight k
       \<or> may_call r \<and> f = (s_inflight k)(obj := s_inflight k obj @ [(unat b, named d, t)]) \<and> q = s_queue k"
      using adds unfolding adds_message_def by blast
    note grant = only[OF a(2)]
    have slot: "r_slot (sel4_rules M) sl" using a(1) by (simp add: sel4_rules_def keys_def word_le_nat_alt)
    from a(4) have "domain_changes (sel4_rules M) (num d) (named d) k ?k"
    proof (elim disjE conjE)
      assume "may_write r" "q = (s_queue k)(obj := s_queue k obj @ [(unat b, named d, t)])" "f = s_inflight k"
      then show ?thesis using domain_sends[OF grant(2) slot, of "named d" t] grant(1) a(3) by (simp add: sel4_rules_def)
    next
      assume "may_call r" "f = (s_inflight k)(obj := s_inflight k obj @ [(unat b, named d, t)])" "q = s_queue k"
      then show ?thesis using domain_calls[OF grant(2) slot, of "named d" t] grant(1) a(3) by (simp add: sel4_rules_def)
    qed
    ultimately show ?thesis by blast
  qed
  ultimately show ?thesis by blast
qed

text \<open>
  So over any number of such steps, what the core knows of messages changes only by what a domain may do in the C proof.
\<close>

corollary domain_changes_run:
  assumes one: "inj_on ep tools" and run: "(g, g') \<in> {(h, h') \<in> untrusted_step aag U. no_vcpu_active (arch_state (snd (fst h)))}\<^sup>*"
    and shown: "shows_messages named said (g, middle) k"
  shows "\<exists>k'. shows_messages named said (g', middle) k' \<and> (\<lambda>k k'. \<exists>d. domain_changes (sel4_rules M) (num d) (named d) k k')\<^sup>*\<^sup>* k k'"
  using run
proof (induction rule: rtrancl_induct)
  case (step h h')
  then obtain k1 where k1: "shows_messages named said (h, middle) k1" "(\<lambda>k k'. \<exists>d. domain_changes (sel4_rules M) (num d) (named d) k k')\<^sup>*\<^sup>* k k1" by blast
  have "(h, h') \<in> untrusted_step aag U" "no_vcpu_active (arch_state (snd (fst h)))" using step.hyps(2) by blast+
  from domain_changes_follow[OF one this k1(1)] k1(2) show ?case by (blast intro: rtranclp.rtrancl_into_rtrancl)
qed (use shown in blast)

end

section \<open>The conditions can hold\<close>

context Arch
begin

text \<open>
  In the example the agent is about to run. It has no grant yet, nobody waits to send to the tool, and this is what the core knows. The agent's
  one capability to send is for another endpoint, so it is no exception to \<open>only_by_grant\<close>.
\<close>

theorem domain_changes_witness:
  fixes tc :: user_context
  defines "g \<equiv> ((tc, agent_at_work), UserMode, None)"
  shows "sel4_kernel.shows_messages example {Agent} example_use monitor_cnode 4 monitor_thread (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode)
      (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) (\<lambda>_. tool_endpoint) {0} 1 (\<lambda>_. 1) (\<lambda>_. 3) (\<lambda>_. agent_thread) (\<lambda>_. name) said (g, Map.empty)
      \<lparr>s_running = \<lambda>_. True, s_grants = \<lambda>_ _. None, s_access = \<lambda>_ _. 0, s_contents = \<lambda>_. '''', s_queue = \<lambda>_. [], s_inflight = \<lambda>_. []\<rparr>"
    and "inj_on (\<lambda>_ :: 32 word. tool_endpoint) {0}" and "no_vcpu_active (arch_state (snd (fst g)))"
proof -
  have planned: "sel4_kernel example {Agent} example_use (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode) (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) {0} 1
      (\<lambda>_. 1) (\<lambda>_. 3) (\<lambda>_. agent_thread)" by (rule sel4_kernel_witness(1))
  interpret ex: sel4_kernel example "{Agent}" example_use monitor_cnode 4 monitor_thread "\<lambda>_ :: unit. 4" "\<lambda>_. agent_cnode"
    "\<lambda>_. 1" "\<lambda>_. 2" "\<lambda>_. 6" "\<lambda>_. tool_endpoint" "{0}" 1 "\<lambda>_. 1" "\<lambda>_. 3" "\<lambda>_. agent_thread" "\<lambda>_ :: unit. UNIV" "\<lambda>_. {}"
    "\<lambda>_ _. True" "\<lambda>_ _. True" "\<lambda>_ _. True" "\<lambda>_ _ _. True" "\<lambda>_ (_ :: unit). True" by (rule planned)
  let ?c = "Suspend 3"
  have listed: "listed example_use ?c" by (rule example_calls)
  have there: "ex.in_place ((call_context ?c, monitor_at_work ?c), KernelMode, Some (call_event ?c)) Map.empty Map.empty"
    by (rule example_in_place[OF listed])
  have view: "view (monitor_at_work ?c) = view agent_at_work" by (rule same_view)
  have parts: "caps_of_state (monitor_at_work ?c) = caps_of_state agent_at_work" "cdt (monitor_at_work ?c) = cdt agent_at_work"
      "(\<lambda>p. tcb_at p (monitor_at_work ?c)) = (\<lambda>p. tcb_at p agent_at_work)"
    using view by (simp_all add: view_def links_def fun_eq_iff)
  have start: "may_go_on example {Agent} g" "on_plan example {Agent} example_use monitor_cnode 4 monitor_thread agent_at_work"
    using domains_witness[of tc] unfolding g_def by blast+
  have apart: "grants_apart example {Agent} example_use monitor_cnode 4 agent_at_work"
    using there parts fun_cong[OF parts(3)] unfolding ex.in_place_def grants_apart_def taken_def grant_slots_def changing_slot_def domain_cnodes_def by simp
  have place: "ex.in_place g Map.empty Map.empty"
    using there start apart unfolding ex.in_place_def by (simp add: g_def parts view)
  have held: "ex.threads_held (caps_of_state agent_at_work)" unfolding ex.threads_held_def by (simp add: example_places monitor_slots)
  have empty: "ex.caps_in (\<lambda>_ _. None) = Map.empty" by (auto simp: ex.caps_in_def fun_eq_iff)
  have none: "grants_of P (\<lambda>_ _. None) = (\<lambda>_ _. None)" for P :: "32 word \<Rightarrow> bool" by (simp add: grants_of_def fun_eq_iff)
  have quiet: "\<not> queued agent_at_work x e p r" for x e p r
    unfolding queued_heap by (auto simp: agent_tcb_def monitor_tcb_def default_tcb_def init_idle_tcb_def
        dest!: init_kheap_TCB elim!: heap_cases objects_cases)
  have "ex.only_by_grant agent_at_work" unfolding ex.only_by_grant_def
  proof (intro allI impI, elim conjE)
    fix d q i obj b R assume q: "pasObjectAbs example q = pasObjectAbs example agent_cnode"
      and c: "caps_of_state agent_at_work (q, i) = Some (EndpointCap tool_endpoint b R)"
    have "tool_endpoint \<noteq> endpoint" by (simp add: places)
    then have "q = monitor_cnode" using every_cap[OF c] by (simp add: cap_defs)
    then have False using q by simp
    then show "(q, i) \<in> ex.call_slot ` ex.keys \<union> ex.send_slot ` ex.keys" ..
  qed
  moreover have "ex.others_cannot_send agent_at_work" unfolding ex.others_cannot_send_def by simp
  ultimately show "ex.shows_messages (\<lambda>_. name) said (g, Map.empty)
      \<lparr>s_running = \<lambda>_. True, s_grants = \<lambda>_ _. None, s_access = \<lambda>_ _. 0, s_contents = \<lambda>_. '''', s_queue = \<lambda>_. [], s_inflight = \<lambda>_. []\<rparr>"
    using place held quiet by (simp add: ex.shows_messages_def ex.shows_tools_def ex.messages_shown_def none empty g_def)
  show "inj_on (\<lambda>_ :: 32 word. tool_endpoint) {0}" by simp
  show "no_vcpu_active (arch_state (snd (fst g)))"
    using monitor_entry_witness(1)[of event.Interrupt] by (simp add: g_def)
qed

end

end
