(*
 * Every message that waits for a tool is one that the core knows of, because each comes from a grant that the
 * core made. The steps of a domain change what the core knows of messages only as domain_changes in
 * Agentic_Kernel_View.thy says, and Agentic_C_Domains.thy in proofs/refinement shows that a domain in
 * the C proof makes the same changes. The monitor's own steps add no message, also when they give a grant or
 * take one back.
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

text \<open>\<open>queued_only x Q\<close>: if \<open>x\<close> waits to send, then \<open>Q\<close> holds of its message.\<close>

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
  shows "(sender_badge d, x, waits_answer d) \<in> set (messages (mail s) e)"
proof -
  have "st_tcb_at ((=) (BlockedOnSend e d)) x s" using q by (auto simp: queued_def states_st)
  from sym_refs_st_tcb_atD[OF this invs_sym_refs[OF inv]] obtain ko where "ko_at ko e s" "(x, EPSend) \<in> refs_of ko"
    by (fastforce simp: obj_at_def)
  then obtain q' where e: "endpoints s e = Some (SendEP q')" "x \<in> set q'"
    by (cases ko) (auto simp: endpoints_def obj_at_def refs_of_def ep_q_refs_of_def ntfn_q_refs_of_def ntfn_bound_refs_def tcb_st_refs_of_def
        tcb_bound_refs_def split: endpoint.splits ntfn.splits thread_state.splits option.splits)
  let ?m = "\<lambda>x. case states s x of Some (BlockedOnSend _ d) \<Rightarrow> (sender_badge d, x, waits_answer d) | _ \<Rightarrow> (0, x, False)"
  have "?m x \<in> ?m ` set q'" using e(2) by (rule imageI)
  then show ?thesis using e(1) q by (simp add: mail_def queued_def)
qed

lemma queued_before:
  assumes "invs s" "(b, x, c) \<in> set (messages (mail s) e)"
  shows "\<exists>d. states s x = Some (BlockedOnSend e d)"
proof -
  have ok: "queues_ok (mail s)" by (rule queues_from_invs[OF assms(1)])
  let ?m = "\<lambda>x. case states s x of Some (BlockedOnSend _ d) \<Rightarrow> (sender_badge d, x, waits_answer d) | _ \<Rightarrow> (0, x, False)"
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
  shows "\<exists>R. can_use s (cur_thread s) (EndpointCap e (sender_badge d) R) \<and> AllowWrite \<in> R \<and> (waits_answer d \<longrightarrow> may_answer_to R)"
proof -
  let ?t = "cur_thread s" and ?s' = "snd (fst g')"
  obtain m where m: "messages m = messages (mail s)" "effect (can_use s ?t) ?t m (mail ?s')"
    using domain_request[OF step go plan y ev] by blast
  have plan': "on_plan aag U use cn bits mt (snd (fst ((tc, s), KernelMode, Some ev)))" using plan by simp
  have inv: "invs s" "invs ?s'" using go_facts(2)[OF go] go_facts(2)[OF untrusted_go(1)[OF step go plan' some]] by simp_all
  have run: "ct_running s" using go ev by simp
  have new: "(sender_badge d, ?t, waits_answer d) \<in> set (messages (mail ?s') e)" by (rule queued_message[OF inv(2) q])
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
    then obtain ep b R call where s: "can_use s ?t (EndpointCap ep b R)" "AllowWrite \<in> R" "call \<longrightarrow> may_answer_to R"
        "messages (mail ?s') = (messages m)(ep := messages m ep @ [(b, ?t, call)])"
      unfolding sent_def by blast
    have "e = ep \<and> sender_badge d = b \<and> waits_answer d = call" using new old[of _ _ e] unfolding s(4) by (auto split: if_splits)
    then show ?thesis using s(1-3) by blast
  next
    case 3
    then obtain ep where "messages (mail ?s') = (messages m)(ep := tl (messages m ep))" unfolding taken_by_def by blast
    then have "(sender_badge d, ?t, waits_answer d) \<in> set (messages m e)"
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

  Each message that waits at a tool's endpoint is one that the core knows: it is in \<open>f\<close> if its sender waits for
  an answer. If not, it is there or in the queue \<open>q\<close>. A message in \<open>f\<close> without a waiting sender comes from a domain that may
  only call and sends one way. The core may know of more, since seL4 forgets the message of a
  domain that the monitor suspends, and a server may have taken it.
\<close>

definition messages_shown :: "('d \<Rightarrow> string) \<Rightarrow> ((register \<Rightarrow> machine_word) \<Rightarrow> string) \<Rightarrow> det_state
    \<Rightarrow> (32 word \<Rightarrow> waiting) \<Rightarrow> (32 word \<Rightarrow> waiting) \<Rightarrow> bool" where
  "messages_shown named said s q f \<longleftrightarrow> (\<forall>x obj p r. obj \<in> tools \<and> queued s x (ep obj) p r \<longrightarrow>
     (\<exists>d. pasObjectAbs aag x = pasObjectAbs aag (cnode d) \<and> ((unat (sender_badge p), named d, said r) \<in> set (f obj)
       \<or> \<not> waits_answer p \<and> (unat (sender_badge p), named d, said r) \<in> set (q obj))))"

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
    "may_write r \<or> may_call r" "v \<noteq> 0" "may_answer_to R \<longrightarrow> may_call r"
proof -
  obtain k where k: "k \<in> keys" "l = call_slot k \<or> l = send_slot k" using slot by blast
  have "shows_grant ep spares (needed use cn bits) (map_option own_slot (middle k)) (call_slot k) (send_slot k) (view (snd (fst g))) (caps k)"
    using here k(1) unfolding in_place_def matches_def by blast
  then obtain obj r v where "caps k = Some (obj, r, v)" "e = ep obj" "b = ucast v" "may_write r \<or> may_call r" "v \<noteq> 0" "may_answer_to R \<longrightarrow> may_call r"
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
      \<and> pasObjectAbs aag ?t = pasObjectAbs aag (cnode d) \<and> sender_badge p = ucast v \<and> v \<noteq> 0 \<and> (may_write r' \<or> may_call r') \<and> (waits_answer p \<longrightarrow> may_call r'))"
    if obj: "obj \<in> tools" and q: "queued ?s' x (ep obj) p r" for x obj p r
  proof (cases "queued ?s x (ep obj) p r")
    case False
    obtain tc s m e where g: "g = ((tc, s), m, e)" by (metis prod.exhaust)
    from queued_step[OF step[unfolded g] go[unfolded g] plan[unfolded g fst_conv snd_conv] vcpu[unfolded g fst_conv snd_conv] q] False
    obtain ev where ev: "ct_running s" "pasObjectAbs aag x = pasObjectAbs aag ?t" "m = KernelMode" "e = Some ev" "ev \<noteq> event.Interrupt"
      by (auto simp: g)
    have t: "pasObjectAbs aag ?t \<in> U" using step ev(1) unfolding untrusted_step_def g by auto
    have m: "(sender_badge p, x, waits_answer p) \<in> set (messages (mail ?s') (ep obj))"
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
    obtain R where R: "can_use ?s ?t (EndpointCap (ep obj) (sender_badge p) R)" "AllowWrite \<in> R" "waits_answer p \<longrightarrow> may_answer_to R"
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
        "ep obj = ep obj'" "sender_badge p = ucast v" "may_write r' \<or> may_call r'" "v \<noteq> 0" "may_answer_to R \<longrightarrow> may_call r'"
      by (rule granted[OF here place l(2)]) (rule that, assumption+, simp_all)
    have "obj' \<in> tools" using only k(2) by blast
    then have "obj' = obj" using inj_onD[OF one k(4) obj] by simp
    then show ?thesis using x k R(3) at(1) ev(1) unfolding g fst_conv snd_conv by metis
  qed simp
  show "\<exists>q' f'. messages_shown named said ?s' q' f' \<and> (q' = q \<and> f' = f \<or> (\<exists>d. ct_running ?s
      \<and> pasObjectAbs aag ?t = pasObjectAbs aag (cnode d) \<and> adds_message d caps named q f q' f'))"
  proof (cases "\<exists>obj p r. obj \<in> tools \<and> queued ?s' ?t (ep obj) p r \<and> \<not> queued ?s ?t (ep obj) p r")
    case True
    then obtain obj p r where new: "obj \<in> tools" "queued ?s' ?t (ep obj) p r" "\<not> queued ?s ?t (ep obj) p r" by blast
    from known[OF new(1,2)] new(3) have run: "ct_running ?s" by blast
    from known[OF new(1,2)] new(3) obtain d sl r' v where k: "(d, sl) \<in> keys" "caps (d, sl) = Some (obj, r', v)"
        "pasObjectAbs aag ?t = pasObjectAbs aag (cnode d)" "sender_badge p = ucast v" "may_write r' \<or> may_call r'" "v \<noteq> 0" "waits_answer p \<longrightarrow> may_call r'" by blast
    let ?one_way = "may_write r' \<and> \<not> waits_answer p"
    let ?m = "(unat v, named d, said r)"
    define q' f' where "q' = (if ?one_way then q(obj := q obj @ [?m]) else q)" and "f' = (if ?one_way then f else f(obj := f obj @ [?m]))"
    have adds: "adds_message d caps named q f q' f'"
      using k(1,2,5-7) unfolding adds_message_def q'_def f'_def by (cases ?one_way) (simp_all, blast+)
    have more: "set (q o') \<subseteq> set (q' o')" "set (f o') \<subseteq> set (f' o')" "?m \<in> set (f' obj) \<or> \<not> waits_answer p \<and> ?m \<in> set (q' obj)" for o'
      unfolding q'_def f'_def by auto
    have b: "unat (sender_badge p) = unat v" unfolding k(4) by (simp add: unat_ucast_up_simp)
    have "messages_shown named said ?s' q' f'" unfolding messages_shown_def
    proof (intro allI impI, elim conjE)
      fix x o' p' r2 assume a: "o' \<in> tools" "queued ?s' x (ep o') p' r2"
      show "\<exists>d. pasObjectAbs aag x = pasObjectAbs aag (cnode d) \<and> ((unat (sender_badge p'), named d, said r2) \<in> set (f' o')
          \<or> \<not> waits_answer p' \<and> (unat (sender_badge p'), named d, said r2) \<in> set (q' o'))"
      proof (cases "queued ?s x (ep o') p' r2")
        case True
        then show ?thesis using shown a(1) more(1,2)[of o'] unfolding messages_shown_def by blast
      next
        case False
        then have x: "x = ?t" using known[OF a] by blast
        have "ep o' = ep obj" "p' = p" "r2 = r" using a(2) new(2) unfolding x queued_def by auto
        moreover from this have "o' = obj" using one a(1) new(1) by (auto dest: inj_onD)
        ultimately show ?thesis using k(3) more(3) b unfolding x by metis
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
  shows "\<exists>k'. shows_messages named said (g', middle) k' \<and> (k' = k \<or> (\<exists>d. ct_running (snd (fst g)) \<and> cur_thread (snd (fst g)) = thread d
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
  moreover have "?k = k \<or> (\<exists>d. ct_running ?s \<and> cur_thread ?s = thread d \<and> domain_changes (sel4_rules M) (num d) (named d) k ?k)"
    using how
  proof (elim disjE exE conjE)
    assume "q = s_queue k" "f = s_inflight k"
    then show ?thesis by simp
  next
    fix d assume d: "ct_running ?s" "pasObjectAbs aag (cur_thread ?s) = pasObjectAbs aag (cnode d)"
      and adds: "adds_message d ?caps named (s_queue k) (s_inflight k) q f"
    have "tcb_at (thread d) ?s"
      using caps_of_state_valid[OF go_facts(2)[OF here_plan(1)[OF here]] held[unfolded threads_held_def, rule_format, of d]] by (simp add: valid_cap_def)
    moreover have "tcb_at (cur_thread ?s) ?s" using d(1) by (auto simp: ct_in_state_def dest: st_tcb_at_tcb_at)
    moreover have "one_thread aag (pasObjectAbs aag (cnode d)) ?s"
      using here_plan(2)[OF here] holder_node[OF here, of d] unfolding on_plan_def by blast
    ultimately have "cur_thread ?s = thread d" using threads(2)[of d] d(2) unfolding one_thread_def by metis
    then have "ct_running ?s \<and> cur_thread ?s = thread d" using d(1) by simp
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

section \<open>The monitor's own calls and a message that waits\<close>

text \<open>
  While the monitor runs, a waiting message can go away, because the monitor may suspend or resume the sender. No message changes,
  and none is added. The monitor sends no message to an endpoint itself.

  \<open>apart_queued t x Q\<close> adds that \<open>t\<close>, whose registers may change next, is not itself waiting to send.
\<close>

definition apart_queued :: "obj_ref \<Rightarrow> obj_ref \<Rightarrow> (obj_ref \<Rightarrow> sender_payload \<Rightarrow> (register \<Rightarrow> machine_word) option \<Rightarrow> bool) \<Rightarrow> det_state \<Rightarrow> bool" where
  "apart_queued t x Q s \<longleftrightarrow> queued_only x Q s \<and> (t = x \<longrightarrow> (\<forall>e d. states s x \<noteq> Some (BlockedOnSend e d)))"

lemma apart_lift:
  assumes "\<And>P. f \<lbrace>\<lambda>s. P (states s)\<rbrace>" "\<And>P. t \<noteq> x \<Longrightarrow> f \<lbrace>\<lambda>s. P (registers_in x s)\<rbrace>"
  shows "f \<lbrace>apart_queued t x Q\<rbrace>"
proof (rule validI)
  fix s r s' assume q: "apart_queued t x Q s" and step: "(r, s') \<in> fst (f s)"
  have s: "states s' = states s" by (rule use_valid[OF step assms(1) refl])
  show "apart_queued t x Q s'"
  proof (cases "t = x")
    case False
    then have "registers_in x s' = registers_in x s" by (intro use_valid[OF step assms(2) refl])
    then show ?thesis using q s by (simp add: apart_queued_def queued_only_def)
  qed (use q s in \<open>simp add: apart_queued_def queued_only_def\<close>)
qed

lemma apart_only: "apart_queued t x Q s \<Longrightarrow> queued_only x Q s" by (simp add: apart_queued_def)

lemma user_apart [wp]: "as_user t f \<lbrace>apart_queued t x Q\<rbrace>"
  by (rule apart_lift; wp as_user_registers; simp)

lemma state_apart:
  assumes "\<And>e d. y \<noteq> BlockedOnSend e d"
  shows "\<lbrace>queued_only x Q\<rbrace> set_thread_state t y \<lbrace>\<lambda>_. apart_queued t x Q\<rbrace>"
proof (rule validI)
  fix s r s' assume q: "queued_only x Q s" and step: "(r, s') \<in> fst (set_thread_state t y s)"
  have "queued_only x Q s'" by (rule use_valid[OF step state_queued]) (simp add: q assms)
  moreover have "states s' = (states s)(t \<mapsto> y)" by (rule use_valid[OF step set_state]) simp
  ultimately show "apart_queued t x Q s'" using assms by (simp add: apart_queued_def)
qed

lemma more_queued [wp]:
  "empty_slot slot NullCap \<lbrace>queued_only x Q\<rbrace>" "cap_insert c src dest \<lbrace>queued_only x Q\<rbrace>"
  "thread_set (tcb_fault_update g) t \<lbrace>queued_only x Q\<rbrace>"
  "set_bound_notification t n \<lbrace>queued_only x Q\<rbrace>"
  apply -
     apply (rule queued_lift; wp empty_registers)
    apply (rule queued_lift; wp insert_registers insert_states)
   apply (rule queued_lift; wp thread_set_registers states_lift thread_set_no_change_tcb_state; simp)
  apply (rule queued_lift; (rule states_lift_simple)?; wp bound_registers)
  done

lemma cancel_all_queued:
  "cancel_all_ipc ep \<lbrace>queued_only x Q\<rbrace>" "cancel_all_signals n \<lbrace>queued_only x Q\<rbrace>"
proof -
  have all: "mapM_x (\<lambda>t. do set_thread_state t Structures_A.Restart; tcb_sched_action tcb_sched_enqueue t od) q \<lbrace>queued_only x Q\<rbrace>" for q
    by (rule mapM_x_wp') wpsimp
  show "cancel_all_ipc ep \<lbrace>queued_only x Q\<rbrace>"
    unfolding cancel_all_ipc_def get_ep_queue_def by (wpsimp wp: all get_simple_ko_wp)
  show "cancel_all_signals n \<lbrace>queued_only x Q\<rbrace>"
    unfolding cancel_all_signals_def by (wpsimp wp: all get_simple_ko_wp)
qed

lemma waits_apart:
  assumes "\<And>e d. y \<noteq> BlockedOnSend e d"
  shows "set_thread_state u y \<lbrace>apart_queued t x Q\<rbrace>"
proof (rule validI)
  fix s r s' assume q: "apart_queued t x Q s" and step: "(r, s') \<in> fst (set_thread_state u y s)"
  have "queued_only x Q s'" by (rule use_valid[OF step state_queued]) (use q assms in \<open>simp add: apart_queued_def\<close>)
  moreover have "states s' = (states s)(u \<mapsto> y)" by (rule use_valid[OF step set_state]) simp
  ultimately show "apart_queued t x Q s'" using q assms by (simp add: apart_queued_def)
qed

text \<open>Deleting one capability can wake threads, but makes none wait.\<close>

lemma forget_apart: "cap_delete_one slot \<lbrace>apart_queued t x Q\<rbrace>"
proof -
  have wake: "set_thread_state u Structures_A.Restart \<lbrace>apart_queued t x Q\<rbrace>" for u by (rule waits_apart) simp
  have steady: "set_simple_ko C p v \<lbrace>apart_queued t x Q\<rbrace>" "tcb_sched_action g u \<lbrace>apart_queued t x Q\<rbrace>" "reschedule_required \<lbrace>apart_queued t x Q\<rbrace>"
      "empty_slot slot NullCap \<lbrace>apart_queued t x Q\<rbrace>" "set_bound_notification u n \<lbrace>apart_queued t x Q\<rbrace>" for C p v g u n
        apply (rule apart_lift; wp set_object_ref_registers)
       apply (rule apart_lift; wp sched_registers)
      apply (rule apart_lift; (rule states_lift)?; wp sched_registers)
     apply (rule apart_lift; wp empty_registers)
    apply (rule apart_lift; (rule states_lift_simple)?; wp bound_registers)
    done
  have all: "mapM_x (\<lambda>t. do set_thread_state t Structures_A.Restart; tcb_sched_action tcb_sched_enqueue t od) q \<lbrace>apart_queued t x Q\<rbrace>" for q
    by (rule mapM_x_wp') (wpsimp wp: wake steady)
  have cancel: "cancel_all_ipc ep \<lbrace>apart_queued t x Q\<rbrace>" "cancel_all_signals n \<lbrace>apart_queued t x Q\<rbrace>" for ep n
    unfolding cancel_all_ipc_def cancel_all_signals_def get_ep_queue_def by (wpsimp wp: all steady get_simple_ko_wp)+
  have unbind: "unbind_maybe_notification n \<lbrace>apart_queued t x Q\<rbrace>" for n
    unfolding unbind_maybe_notification_def by (wpsimp wp: steady get_simple_ko_wp)
  have fast: "fast_finalise cap final \<lbrace>apart_queued t x Q\<rbrace>" for cap final
    by (cases cap; simp; (wp cancel unbind | simp)+)
  show ?thesis unfolding cap_delete_one_def by (wpsimp wp: fast steady get_cap_wp simp: is_final_cap_def)
qed

lemma forget_queued [wp]: "cap_delete_one slot \<lbrace>queued_only x Q\<rbrace>"
proof -
  have fast: "fast_finalise cap final \<lbrace>queued_only x Q\<rbrace>" for cap final
    by (cases cap; wpsimp wp: cancel_all_queued get_simple_ko_wp simp: unbind_maybe_notification_def)
  show ?thesis unfolding cap_delete_one_def by (wpsimp wp: fast get_cap_wp simp: is_final_cap_def)
qed

lemma cancel_queued [wp]: "cancel_ipc t \<lbrace>queued_only x Q\<rbrace>"
  unfolding cancel_ipc_def blocked_cancel_ipc_def get_blocking_object_def get_ep_queue_def reply_cancel_ipc_def cancel_signal_def
  by (wpsimp wp: get_simple_ko_wp gts_wp hoare_drop_imps hoare_vcg_all_lift)

text \<open>A message to \<open>t\<close> changes no other thread's registers.\<close>

lemma transfer_apart: "do_ipc_transfer q ep b gp t \<lbrace>apart_queued t x Q\<rbrace>"
proof (rule apart_lift)
  show "do_ipc_transfer q ep b gp t \<lbrace>\<lambda>s. P (states s)\<rbrace>" for P
    by (rule hoare_strengthen_post[OF hoare_weaken_pre[OF transfer_mail[where P="\<lambda>(f, e, b). P f"]]]) (simp_all add: mail_def)
  fix P assume other: "t \<noteq> x"
  have store: "store_word_offs p i v \<lbrace>\<lambda>s. P (registers_in x s)\<rbrace>" for p i v
    unfolding store_word_offs_def by (wpsimp wp: memory_registers)
  have writes: "as_user t f \<lbrace>\<lambda>s. P (registers_in x s)\<rbrace>" "set_mrs t buf msg \<lbrace>\<lambda>s. P (registers_in x s)\<rbrace>"
      "copy_mrs q sbuf t buf n \<lbrace>\<lambda>s. P (registers_in x s)\<rbrace>" "set_message_info t mi \<lbrace>\<lambda>s. P (registers_in x s)\<rbrace>"
      for f :: "'z user_monad" and buf msg sbuf n mi
    by (wp as_user_registers writes_registers | simp add: set_message_info_def other other[symmetric])+
  have fault: "make_fault_msg f q \<lbrace>\<lambda>s. P (registers_in x s)\<rbrace>" for f by (rule make_fault_message_inv)
  have extra: "set_extra_badge buf v n \<lbrace>\<lambda>s. P (registers_in x s)\<rbrace>" for buf v n
    unfolding set_extra_badge_def by (rule store)
  show "do_ipc_transfer q ep b gp t \<lbrace>\<lambda>s. P (registers_in x s)\<rbrace>"
    unfolding do_ipc_transfer_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. P (registers_in x s)"], wp)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. P (registers_in x s)"], rule thread_get_inv)
    unfolding do_normal_transfer_def do_fault_transfer_def transfer_caps_def
    by (wp writes fault transfer_caps_loop_pres insert_registers extra thread_get_wp' hoare_drop_imps | wpc | simp split del: if_split)+
qed

lemma receive_queued:
  "\<lbrace>apart_queued t x Q\<rbrace> receive_ipc t (EndpointCap ep b R) blocking \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
proof -
  have caller: "setup_caller_cap q r g \<lbrace>queued_only x Q\<rbrace>" for q r g
    unfolding setup_caller_cap_def by wpsimp
  have simple: "set_simple_ko C p v \<lbrace>apart_queued t x Q\<rbrace>" for C p v
    by (rule apart_lift; wp set_object_ref_registers)
  have complete: "\<lbrace>apart_queued t x Q\<rbrace> complete_signal n t \<lbrace>\<lambda>_. queued_only x Q\<rbrace>" for n
    unfolding complete_signal_def
    by (wpsimp wp: get_simple_ko_wp hoare_strengthen_post[OF user_apart apart_only]) 
  have failed: "\<lbrace>apart_queued t x Q\<rbrace> do_nbrecv_failed_transfer t \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
    unfolding do_nbrecv_failed_transfer_def by (wpsimp wp: hoare_strengthen_post[OF user_apart apart_only])
  have move: "\<lbrace>apart_queued t x Q\<rbrace> do_ipc_transfer q p b gp t \<lbrace>\<lambda>_. queued_only x Q\<rbrace>" for q p b gp
    by (rule hoare_strengthen_post[OF transfer_apart apart_only])
  show ?thesis
    unfolding receive_ipc_def
    apply simp
    apply (rule bind_wp[OF _ get_simple_ko_sp])
    apply (rule bind_wp[OF _ gbn_sp])
    apply (rename_tac e ntfnptr)
    apply (rule_tac Q'="\<lambda>_. apart_queued t x Q" in bind_wp_fwd)
     apply (wpsimp wp: get_simple_ko_wp)
    apply (rename_tac ntfn)
    apply (rule hoare_if)
     apply (wpsimp wp: complete)
    apply (case_tac e; simp)
      apply (wpsimp wp: failed)
      apply (simp add: apart_only)
     apply (rename_tac q)
     apply (rule bind_wp[OF _ assert_sp])
     apply (rule bind_wp_fwd[where Q'="\<lambda>_. apart_queued t x Q"], rule hoare_weaken_pre, rule simple, simp)
     apply (rule bind_wp_fwd[where Q'="\<lambda>_. apart_queued t x Q"], wpsimp)
     apply (rule bind_wp_fwd[where Q'="\<lambda>_. apart_queued t x Q"], wpsimp)
     apply (rule bind_wp_fwd, rule move)
     apply (wpsimp wp: caller)
    apply (wpsimp wp: failed)
    apply (simp add: apart_only)
    done
qed

lemma reply_queued: "do_reply_transfer t r slot False \<lbrace>queued_only x Q\<rbrace>"
proof -
  have move: "\<lbrace>apart_queued r x Q\<rbrace> do_ipc_transfer q p b gp r \<lbrace>\<lambda>_. queued_only x Q\<rbrace>" for q p b gp
    by (rule hoare_strengthen_post[OF transfer_apart apart_only])
  have fault: "handle_fault_reply f r l m \<lbrace>apart_queued r x Q\<rbrace>" for f l m
    by (cases f; wpsimp simp: AARCH64_A.handle_arch_fault_reply_def)
  have clear: "thread_set (tcb_fault_update g) r \<lbrace>apart_queued r x Q\<rbrace>" for g
    by (rule apart_lift; wp thread_set_registers; simp)
  show ?thesis
    unfolding do_reply_transfer_def
    apply (rule bind_wp[OF _ gts_sp])
    apply (rule bind_wp[OF _ assert_sp])
    apply (rule hoare_weaken_pre[where P'="apart_queued r x Q"])
     prefer 2
     apply (clarsimp simp: apart_queued_def states_st)
    apply (simp only: K_bind_def)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. apart_queued r x Q"], rule thread_get_inv)
    apply (rename_tac f, case_tac f; simp)
     apply (rule bind_wp_fwd, rule move)
     apply wpsimp
    apply (rule bind_wp_fwd, rule forget_apart)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. apart_queued r x Q"], wpsimp)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. apart_queued r x Q"], wpsimp)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. apart_queued r x Q"], wpsimp)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. apart_queued r x Q"], rule fault)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. apart_queued r x Q"], rule clear)
    subgoal for f a y mi buf mrs restart by (cases restart; wpsimp; simp add: apart_only)
    done
qed

lemma suspend_queued: "suspend t \<lbrace>queued_only x Q\<rbrace>"
proof -
  have pc: "\<lbrace>apart_queued t x Q\<rbrace> update_restart_pc t \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
    unfolding update_restart_pc_def by (rule hoare_strengthen_post[OF user_apart apart_only])
  show ?thesis
    unfolding suspend_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. queued_only x Q"], wp)
    apply (simp only: K_bind_def)
    apply (rule bind_wp[OF _ gts_sp])
    apply (wpsimp wp: pc)
    apply (auto simp: apart_queued_def states_st)
    done
qed

lemma restart_queued: "restart t \<lbrace>queued_only x Q\<rbrace>"
proof -
  have original: "set_original p b \<lbrace>\<lambda>s. P (states s)\<rbrace>" "set_original p b \<lbrace>\<lambda>s. R (registers_in x s)\<rbrace>" for P R p b
    unfolding set_original_def by (wp, erule rsubst[where P=P], rule states_kheap, simp) (wpsimp simp: kept_registers)
  have "setup_reply_master t \<lbrace>\<lambda>s. P (states s)\<rbrace>" for P
    unfolding setup_reply_master_def by (wpsimp wp: original(1) get_cap_wp)
  moreover have "setup_reply_master t \<lbrace>\<lambda>s. R (registers_in x s)\<rbrace>" for R
    unfolding setup_reply_master_def by (wpsimp wp: original(2) set_cap_registers get_cap_wp)
  ultimately have master: "setup_reply_master t \<lbrace>queued_only x Q\<rbrace>" by (rule queued_lift)
  have act: "possible_switch_to t \<lbrace>queued_only x Q\<rbrace>" "tcb_sched_action g t \<lbrace>queued_only x Q\<rbrace>" for g by wp+
  show ?thesis
    unfolding restart_def
    apply (rule bind_wp[OF _ gts_sp])
    apply (rename_tac y, case_tac "\<not> runnable y \<and> \<not> idle y")
     apply (simp only: when_def if_True fun_app_def simp_thms)
     apply (rule hoare_weaken_pre)
      apply (wp master act cancel_queued state_queued)
     apply simp
    apply (simp only: when_def if_False fun_app_def)
    apply (wp, simp)
    done
qed

lemma priority_queued: "set_priority t p \<lbrace>queued_only x Q\<rbrace>"
  unfolding set_priority_def thread_set_priority_def
  by (wpsimp wp: hoare_drop_imps sched_registers schedule_registers queued_lift thread_set_registers states_lift thread_set_no_change_tcb_state)

lemma finalise_queued:
  assumes "channel_cap cap"
  shows "\<lbrace>\<lambda>s. queued_only x Q s \<and> invs s\<rbrace> finalise_cap cap final \<lbrace>\<lambda>rv s. rv = (NullCap, NullCap) \<and> queued_only x Q s\<rbrace>"
proof -
  have unbind: "unbind_maybe_notification n \<lbrace>queued_only x Q\<rbrace>" for n
    unfolding unbind_maybe_notification_def by (wpsimp wp: get_simple_ko_wp)
  show ?thesis using assms
    by (cases cap; cases final; simp add: liftM_def; (wp cancel_all_queued unbind | simp)+)
qed

lemma counters_queued [simp]:
  "irq_state_independent_A (queued_only x Q)" "queued_only x Q (work_units_completed_update f s) = queued_only x Q s"
  by (simp_all add: irq_state_independent_A_def queued_only_def states_def registers_in_def get_tcb_def)

lemma delete_queued:
  "\<lbrace>\<lambda>s. queued_only x Q s \<and> invs s \<and> cte_wp_at channel_cap slot s\<rbrace> cap_delete slot \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
proof -
  have slot: "\<lbrace>\<lambda>s. queued_only x Q s \<and> invs s \<and> cte_wp_at channel_cap slot s\<rbrace> rec_del (FinaliseSlotCall slot exposed)
      \<lbrace>\<lambda>rv s. rv = (True, NullCap) \<and> queued_only x Q s\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>" for exposed
    apply (subst rec_del.simps[abs_def])
    apply (rule bindE_wp_fwd[where Q'="\<lambda>cap s. channel_cap cap \<and> queued_only x Q s \<and> invs s"])
     apply (wp without_preemption_wp get_cap_wp)
     apply (clarsimp simp: cte_wp_at_caps_of_state)
    apply (rename_tac cap)
    apply (case_tac "\<not> channel_cap cap", simp)
    apply (case_tac "cap = NullCap")
     apply (simp, wp, simp)
    apply (simp split del: if_split)
    apply (rule bindE_wp_fwd[where Q'="\<lambda>_ s. queued_only x Q s \<and> invs s"])
     apply (wp without_preemption_wp)
    apply (rule bindE_wp_fwd[where Q'="\<lambda>rv s. rv = (NullCap, NullCap) \<and> queued_only x Q s"])
     apply (simp only: liftE_validE)
     apply (rule finalise_queued, assumption)
    apply (case_tac "rv \<noteq> (NullCap, NullCap)", simp)
    apply (simp add: cap_removeable_def)
    apply (wp, simp)
    done
  show ?thesis
    unfolding cap_delete_def
    apply (rule validE_valid)
    apply (subst rec_del.simps[abs_def])
    apply (rule bindE_wp[where Q'="\<lambda>_. queued_only x Q"])
     apply wpsimp
    apply (rule bindE_wp_fwd)
     apply (rule hoare_strengthen_postE[OF slot], assumption, simp)
    apply (case_tac "rv \<noteq> (True, NullCap)", simp)
    apply wpsimp
    done
qed

lemma revoke_queued:
  "\<lbrace>\<lambda>s. pas_refined (limits aag U C V u) s \<and> einvs s \<and> simple_sched_action s \<and> cte_wp_at channel_cap slot s \<and> queued_only x Q s\<rbrace>
   cap_revoke slot \<lbrace>\<lambda>_. queued_only x Q\<rbrace>, \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
proof -
  let ?ok = "\<lambda>s. revoking (limits aag U C V u) \<top> slot s \<and> queued_only x Q s"
  have delete: "\<lbrace>\<lambda>s. ?ok s \<and> cte_wp_at channel_cap p s\<rbrace> cap_delete p \<lbrace>\<lambda>_. ?ok\<rbrace>" for p
    by (rule hoare_weaken_pre[OF hoare_vcg_conj_lift[OF delete_goes_on delete_queued]]) (auto simp: revoking_def)
  have preempt: "\<lbrace>?ok\<rbrace> preemption_point \<lbrace>\<lambda>_. ?ok\<rbrace>"
    by (rule hoare_vcg_conj_lift[OF preemption_goes_on]) (wp preemption_point_inv' | simp)+
  have child: "cte_wp_at channel_cap p s" if "?ok s" "p \<in> descendants_of slot (cdt s)" for p s
    using that descendant_channel[of s slot _ p] by (auto simp: revoking_def cte_wp_at_caps_of_state)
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

section \<open>One request of the monitor\<close>

context Arch
begin

lemma set_table_registers: "set_pt p pt \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding set_pt_def
  by (wpsimp wp: set_object_registers get_object_wp) (auto simp: registers_in_def get_tcb_def obj_at_def in_omonad)

crunch perform_page_invocation
  for its_registers: "\<lambda>s. P (registers_in t s)"
  (wp: crunch_wps set_table_registers memory_registers set_cap_registers simp: crunch_simps)

lemma page_queued: "arch_perform_invocation (InvokePage i) \<lbrace>queued_only x Q\<rbrace>"
proof (rule queued_lift)
  show "arch_perform_invocation (InvokePage i) \<lbrace>\<lambda>s. P (states s)\<rbrace>" for P
    unfolding arch_perform_invocation_def by (rule states_lift_simple) wpsimp+
  show "arch_perform_invocation (InvokePage i) \<lbrace>\<lambda>s. P (registers_in x s)\<rbrace>" for P
    unfolding arch_perform_invocation_def by (wpsimp wp: perform_page_invocation_its_registers)
qed

end

text \<open>\<open>may_ask\<close> lists the requests of the monitor.\<close>

lemma request_queued:
  assumes request: "may_ask aag U C i s"
  shows "\<lbrace>\<lambda>s'. s' = s \<and> queued_only x Q s \<and> pas_refined (limits aag U C V u) s \<and> einvs s \<and> simple_sched_action s \<and> valid_invocation i s\<rbrace>
    perform_invocation blocking calling i \<lbrace>\<lambda>_. queued_only x Q\<rbrace>, \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
proof (cases i)
  case (InvokeNotification n b)
  then show ?thesis by (wpsimp wp: signal_queued)
next
  case (InvokeTCB j)
  then show ?thesis
  proof (cases j)
    case (ThreadControl t slot ep mcp prio cr vr buf)
    then have none: "ep = None" "mcp = None" "cr = None" "vr = None" "buf = None"
      using request unfolding InvokeTCB may_ask_def by (simp_all split: option.splits)
    have "\<lbrace>queued_only x Q\<rbrace> invoke_tcb (ThreadControl t slot None None prio None None None) \<lbrace>\<lambda>_. queued_only x Q\<rbrace>, \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
      by (cases prio; simp add: option_update_thread_def; wpsimp wp: priority_queued)
    then show ?thesis unfolding InvokeTCB ThreadControl none
      by (simp only: perform_invocation.simps) (erule hoare_weaken_preE, simp)
  next
    case (ReadRegisters t sus n arch)
    have "\<not> sus" using request unfolding InvokeTCB ReadRegisters by (simp add: may_ask_def)
    have read: "as_user t (mapM getRegister rs) \<lbrace>queued_only x Q\<rbrace>" for rs
      by (rule as_user_inv) (wpsimp wp: mapM_wp' simp: AARCH64.getRegister_def)
    show ?thesis using \<open>\<not> sus\<close> unfolding InvokeTCB ReadRegisters
      by (simp add: liftE_validE) (rule hoare_pre, wp read, simp)
  qed (use request in \<open>simp add: may_ask_def; wpsimp wp: suspend_queued restart_queued\<close>)+
next
  case (InvokeCNode j)
  then show ?thesis
  proof (cases j)
    case (InsertCall cap src dest)
    then show ?thesis unfolding InvokeCNode by (wpsimp simp: invoke_cnode_def)
  next
    case (DeleteCall slot)
    then show ?thesis using request unfolding InvokeCNode may_ask_def
      by (wpsimp wp: delete_queued[THEN valid_validE] simp: invoke_cnode_def)
  next
    case (RevokeCall slot)
    then show ?thesis using request unfolding InvokeCNode RevokeCall may_ask_def
      by (wpsimp wp: revoke_queued[where aag=aag and U=U and C=C and V=V and u=u] simp: invoke_cnode_def)
  qed (use request in \<open>simp add: may_ask_def\<close>)+
next
  case (InvokeArchObject j)
  then obtain p where i: "i = InvokeArchObject (AARCH64_A.InvokePage p)"
    using request Arch.asks_only_pages by blast
  show ?thesis
    unfolding i perform_invocation.simps fun_app_def
    by (rule hoare_weaken_preE, rule valid_validE, rule Arch.page_queued) simp
qed (use request in \<open>simp add: may_ask_def\<close>)+

section \<open>One entry of the monitor\<close>

text \<open>\<open>settled t x Q\<close>: if \<open>x\<close> is the thread that runs, \<open>Q\<close> says that it does not wait. The kernel writes its answers to that thread's registers.\<close>

definition settled :: "obj_ref \<Rightarrow> obj_ref \<Rightarrow> (obj_ref \<Rightarrow> sender_payload \<Rightarrow> (register \<Rightarrow> machine_word) option \<Rightarrow> bool) \<Rightarrow> bool" where
  "settled t x Q \<longleftrightarrow> (t = x \<longrightarrow> (\<forall>e d r. \<not> Q e d r))"

lemma settled_apart: "settled t x Q \<Longrightarrow> queued_only x Q s \<Longrightarrow> apart_queued t x Q s"
  by (auto simp: settled_def apart_queued_def queued_only_def)

lemma reply_kernel_queued:
  assumes "settled t x Q"
  shows "reply_from_kernel t m \<lbrace>queued_only x Q\<rbrace>"
proof -
  have "reply_from_kernel t m \<lbrace>apart_queued t x Q\<rbrace>"
    unfolding reply_from_kernel_def set_message_info_def
    by (rule apart_lift; wpsimp wp: as_user_registers writes_registers simp: split_def)
  then show ?thesis by (rule hoare_weaken_pre[OF hoare_strengthen_post]) (auto intro: apart_only settled_apart[OF assms])
qed

lemma invocation_queued:
  assumes st: "queued_only x Q st" "settled (cur_thread st) x Q" "einvs st" "ct_active st" "schact_is_rct st"
      "pas_refined (limits aag U C V u) st"
    and found: "finds_capabilities st"
    and may: "\<And>i. asks st i \<Longrightarrow> may_ask aag U C i st"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking \<lbrace>\<lambda>_. queued_only x Q\<rbrace>, \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
proof -
  let ?t = "cur_thread st"
  have tell: "reply_from_kernel ?t m \<lbrace>queued_only x Q\<rbrace>" for m by (rule reply_kernel_queued[OF st(2)])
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
       odE \<lbrace>\<lambda>_. queued_only x Q\<rbrace>, \<lbrace>\<lambda>_. queued_only x Q\<rbrace>" for i
  proof (rule assume_first[where P="asks st i" and R="\<lambda>s. s = st \<and> valid_invocation i st"])
    assume "asks st i"
    note m = may[OF this]
    have v: "\<lbrace>\<lambda>s. s = st \<and> valid_invocation i st\<rbrace> set_thread_state ?t Restart
        \<lbrace>\<lambda>_ s. queued_only x Q s \<and> pas_refined (limits aag U C V u) s \<and> einvs s \<and> simple_sched_action s \<and> valid_invocation i s
          \<and> may_ask aag U C i s\<rbrace>"
      apply (wpsimp wp: state_queued set_thread_state_pas_refined sts_invs_minor2 set_thread_state_runnable_valid_sched may_ask_restart)
      using st m
      apply (auto simp: ct_in_state_def schact_is_rct_def simple_sched_action_def elim!: pred_tcb_weakenE st_tcb_ex_cap
              dest: st_tcb_at_idle_thread simp: st_tcb_at_tcb_at runnable_eq_active)
      done
    have p: "\<lbrace>\<lambda>s. queued_only x Q s \<and> pas_refined (limits aag U C V u) s \<and> einvs s \<and> simple_sched_action s \<and> valid_invocation i s
          \<and> may_ask aag U C i s\<rbrace> perform_invocation blocking calling i \<lbrace>\<lambda>_. queued_only x Q\<rbrace>, \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
      unfolding validE_def
    proof (rule pointwise, unfold validE_def[symmetric], elim conjE)
      fix s assume s: "queued_only x Q s" "pas_refined (limits aag U C V u) s" "einvs s" "simple_sched_action s"
        "valid_invocation i s" "may_ask aag U C i s"
      show "\<lbrace>\<lambda>s'. s' = s\<rbrace> perform_invocation blocking calling i \<lbrace>\<lambda>_. queued_only x Q\<rbrace>, \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
        by (rule hoare_weaken_preE[OF request_queued[OF s(6), where u=u]]) (use s in simp)
    qed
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
       odE \<lbrace>\<lambda>_. queued_only x Q\<rbrace>, \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
      apply (rule bindE_wp_fwd, subst fun_app_def, rule without_preemption_wp, rule v)
      apply (simp only: K_bind_def)
      apply (rule bindE_wp_fwd, rule p)
      apply (subst fun_app_def, rule without_preemption_wp)
      apply (rule bind_wp_fwd[where Q'="\<lambda>_. queued_only x Q"], wp)
      apply (rename_tac y, case_tac y; simp only: thread_state.case)
             apply (wp state_queued tell | simp)+
      done
  qed simp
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
       odE) \<lbrace>\<lambda>_. queued_only x Q\<rbrace>, \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
    if m: "message info ptr st" for info ptr
  proof (rule syscall_valid[where P_flt="\<lambda>_ _. False" and P_err="\<lambda>_ s. s = st"
          and P_no_err="\<lambda>i s. s = st \<and> valid_invocation i st \<and> asks st i"
          and P_no_flt="\<lambda>found s. s = st \<and> (Inr found, st) \<in> fst (look_up ?t info ptr st) \<and> decodable found st"])
    show "\<lbrace>\<lambda>s. s = st\<rbrace> when calling $ reply_from_kernel ?t $ msg_from_syscall_error err \<lbrace>\<lambda>_. queued_only x Q\<rbrace>" for err
      unfolding fun_app_def by (rule hoare_weaken_pre[where P'="queued_only x Q"], wpsimp wp: tell) (simp add: st(1))
    show "\<lbrace>\<lambda>s. s = st \<and> (Inr found, st) \<in> fst (look_up ?t info ptr st) \<and> decodable found st\<rbrace>
        decode ?t info ptr found \<lbrace>\<lambda>i s. s = st \<and> valid_invocation i st \<and> asks st i\<rbrace>, \<lbrace>\<lambda>_ s. s = st\<rbrace>" for found
    proof (rule assume_first[OF hoare_strengthen_postE[OF remember_both[OF decode_inv decode_valid]]])
      show "s = st \<and> (Inr found, st) \<in> fst (look_up ?t info ptr st) \<and> decodable found st
        \<Longrightarrow> (Inr found, st) \<in> fst (look_up ?t info ptr st) \<and> s = st \<and> decodable found st" for s by simp
    qed (use m in \<open>unfold asks_def, blast+\<close>)
    show "\<lbrace>\<lambda>s. s = st\<rbrace> look_up ?t info ptr
        \<lbrace>\<lambda>found s. s = st \<and> (Inr found, st) \<in> fst (look_up ?t info ptr st) \<and> decodable found st\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
      by (rule hoare_weaken_preE[OF hoare_strengthen_postE[OF remember_both[OF look_up_inv look_up_decodable]]])
         (use m found st(3) in \<open>auto simp: finds_capabilities_def\<close>)
  qed (wpsimp, rule carry_out)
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

lemma wait_queued:
  assumes st: "queued_only x Q st" "invs st" "settled (cur_thread st) x Q" and may: "may_wait aag C st"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_recv blocking \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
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
  have wait: "\<lbrace>\<lambda>s. s = st\<rbrace> delete_caller_cap ?t >>= (\<lambda>_. receive_ipc ?t (EndpointCap ep b R) blocking) \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
    for ep b R
  proof -
    have "\<lbrace>\<lambda>s. s = st\<rbrace> delete_caller_cap ?t \<lbrace>\<lambda>_. apart_queued ?t x Q\<rbrace>"
      unfolding delete_caller_cap_def by (rule hoare_weaken_pre, rule forget_apart) (simp add: settled_apart[OF st(3) st(1)])
    then show ?thesis by (rule bind_wp_fwd) (rule receive_queued)
  qed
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
    apply (rule wait)
    done
qed

lemma answer_queued: "\<lbrace>\<lambda>s. queued_only x Q s \<and> may_answer s\<rbrace> handle_reply \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
  unfolding handle_reply_def
  apply (rule bind_wp[OF _ gets_sp])
  apply (rule bind_wp[OF _ get_cap_sp])
  apply (case_tac caller_cap; simp; (solves wpsimp)?)
  apply (rename_tac caller master R)
  apply (case_tac master; simp)
  apply (rule_tac S="AllowGrant \<notin> R" in hoare_gen_asm_spec)
   apply (auto simp: may_answer_def cte_wp_at_caps_of_state)[1]
  apply (simp, rule hoare_weaken_pre, rule reply_queued, simp add: cte_wp_at_caps_of_state)
  done

lemma listed_event_queued:
  assumes st: "queued_only x Q st" "settled (cur_thread st) x Q" "einvs st" "ct_active st" "schact_is_rct st"
      "pas_refined (limits aag U C V u) st"
    and may: "may_do aag U C (call_event c) st"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event (call_event c) \<lbrace>\<lambda>_. queued_only x Q\<rbrace>, \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
proof -
  have inv: "invs st" using st(3) by simp
  have asks: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking \<lbrace>\<lambda>_. queued_only x Q\<rbrace>, \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
    if "has_message c" "c \<noteq> Yield" "finds_capabilities st" "\<And>i. asks st i \<Longrightarrow> may_ask aag U C i st" for calling blocking
    by (rule invocation_queued[OF st that(3)]) (use that in blast)
  have waits: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_recv b \<lbrace>\<lambda>_. queued_only x Q\<rbrace>" if "may_wait aag C st" for b
    by (rule wait_queued[OF st(1) inv st(2) that])
  have both: "\<lbrace>\<lambda>s. s = st\<rbrace> do handle_reply; handle_recv True od \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
    if m: "may_answer st" "\<forall>r s'. (r, s') \<in> fst (handle_reply st) \<longrightarrow> may_wait aag C s'"
  proof -
    have after: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_reply \<lbrace>\<lambda>_ s. queued_only x Q s \<and> invs s \<and> settled (cur_thread s) x Q \<and> may_wait aag C s\<rbrace>"
    proof (rule validI)
      fix s r s' assume "s = st" and "(r, s') \<in> fst (handle_reply s)"
      then have step: "(r, s') \<in> fst (handle_reply st)" by simp
      have "invs s'" by (rule use_valid[OF step hr_invs]) (use inv st(4) in simp)
      moreover have "queued_only x Q s'" by (rule use_valid[OF step answer_queued]) (simp add: st(1) m(1))
      moreover have "cur_thread s' = cur_thread st"
        using use_valid[OF step handle_reply_untouched[OF st(4) m(1)] refl] unfolding untouched_def by blast
      ultimately show "queued_only x Q s' \<and> invs s' \<and> settled (cur_thread s') x Q \<and> may_wait aag C s'"
        using m(2) step st(2) by auto
    qed
    show ?thesis
      by (rule bind_wp_fwd, rule after, simp only: K_bind_def) (rule pointwise, elim conjE, rule wait_queued)
  qed
  have yield: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_yield \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
    unfolding handle_yield_def by (wpsimp simp: st(1))
  note calls = handle_send_def handle_call_def
  have liftwp: "\<lbrace>P\<rbrace> f \<lbrace>\<lambda>_. queued_only x Q\<rbrace> \<Longrightarrow> \<lbrace>P\<rbrace> liftE f \<lbrace>\<lambda>_. queued_only x Q\<rbrace>, \<lbrace>\<lambda>_. queued_only x Q\<rbrace>" for P and f :: "(det_state, unit) nondet_monad"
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

lemma call_queued:
  assumes "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. queued_only x Q\<rbrace>, \<lbrace>\<lambda>_ s. queued_only x Q s \<and> no_vcpu_active (arch_state s)\<rbrace>"
    and "invs st" "ev \<noteq> event.Interrupt \<longrightarrow> ct_active st"
    and step: "(r, s) \<in> fst (call_kernel ev st)"
  shows "queued_only x Q s"
proof -
  have i: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<top>\<top>\<rbrace>, \<lbrace>\<lambda>_. invs\<rbrace>"
    by (rule hoare_weaken_preE, rule hoare_strengthen_postE, rule valid_validE, rule he_invs) (use assms(2,3) in auto)
  have "\<lbrace>\<lambda>s. s = st\<rbrace> call_kernel ev \<lbrace>\<lambda>_. queued_only x Q\<rbrace>"
    unfolding call_kernel_def
    apply (wp activate_queued schedule_queued)
      apply (rule interrupt_queued)
     apply (rule hoare_strengthen_postE[OF both_outcomes[OF assms(1) i]]; simp)
    apply simp
    done
  from use_valid[OF step this] show ?thesis by simp
qed

section \<open>One step of the monitor\<close>

text \<open>
  Whatever call the monitor makes, every message that waits after the step waited before it, and is still the same. The monitor itself does not wait to send afterwards.
\<close>

theorem planned_entry_queued:
  assumes u: "u \<in> U" and run: "may_run aag U st" and plan: "on_plan aag U use cn bits mt st"
    and step: "(r0, s) \<in> fst (call_kernel ev st)" and running: "ev \<noteq> event.Interrupt \<longrightarrow> ct_running st"
    and ct: "ct_running st \<Longrightarrow> cur_thread st = mt" and vcpu: "no_vcpu_active (arch_state st)"
    and ev: "ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c st)"
    and q: "queued s x e d r"
  shows "queued st x e d r"
proof (cases "ev = event.Interrupt")
  case True
  have "invs st" using run by (simp add: may_run_def)
  from interrupt_keeps_queued[OF this vcpu step[unfolded True] q] show ?thesis .
next
  case False
  let ?C = "channels aag U st" and ?t = "cur_thread st"
  let ?Q = "\<lambda>e d r. ?t \<noteq> x \<and> (\<exists>r'. r = Some r' \<and> queued st x e d r')"
  obtain c where c: "ev = call_event c" "listed use c" "carries c st" using False ev by blast
  have go: "ct_running st" using False running by simp
  note f = facts[OF u run plan step running]
  note follows = plan_follows[OF u run plan step running ct[OF go]]
  have may: "may_do aag U ?C (call_event c) st"
    by (rule listed_call_allowed[OF _ run go follows(2,1) c(2,3)]) (use u in blast)
  have start: "queued_only x ?Q st"
    using f(2) go unfolding queued_only_def queued_def
    by (auto simp: states_def registers_in_def ct_in_state_def pred_tcb_at_def obj_at_def get_tcb_def split: option.splits kernel_object.splits)
  have settled: "settled ?t x ?Q" by (simp add: settled_def)
  have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. queued_only x ?Q\<rbrace>, \<lbrace>\<lambda>_. queued_only x ?Q\<rbrace>"
    unfolding c(1)
    by (rule listed_event_queued[OF start settled f(1) active_from_running[OF go] f(3,6) may])
  moreover have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. pas_refined (limits aag U ?C {} u)\<rbrace>,
      \<lbrace>\<lambda>_ s. pas_refined (limits aag U ?C {} u) s \<and> no_vcpu_active (arch_state s)\<rbrace>"
    by (rule event_keeps_limits[OF u _ nothing_twice f(6,1,4,3) vcpu]) (use may c(1) in \<open>auto simp: channels_def\<close>)
  ultimately have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. queued_only x ?Q\<rbrace>, \<lbrace>\<lambda>_ s. queued_only x ?Q s \<and> no_vcpu_active (arch_state s)\<rbrace>"
    by (rule hoare_strengthen_postE[OF both_outcomes]) auto
  from call_queued[OF this f(2,4) step] q show ?thesis by (auto simp: queued_only_def queued_def)
qed

context Arch
begin

lemma page_no_send: "writes_within aag {(x, Types.SyncSend, y)} j"
  by (cases j) (auto simp: entry_within_def cap_within_def cap_auth_conferred_def arch_cap_auth_conferred_def vspace_cap_rights_to_auth_def
      split: arch_cap.splits)

end

text \<open>
  \<open>asking_step P\<close> is a step of the monitor in which it makes only calls with \<open>P\<close>. With \<open>names\<close>, \<open>L\<close> has every slot that such a
  call copies to, deletes or revokes. Then nobody else gets a right to send, even one that the monitor has itself, and
  no other slot gets a capability to an endpoint.
\<close>

definition asking_step :: "'a PAS \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> (kernel_call \<Rightarrow> bool)
    \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "asking_step aag use mt P = {(((tc, s), m, e), g'). (\<exists>uop. (((tc, s), m, e), g') \<in> Step (ADT_A uop) ())
     \<and> (ct_running s \<longrightarrow> cur_thread s = mt)
     \<and> (\<forall>ev r s1. m = KernelMode \<and> e = Some ev \<and> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)
          \<longrightarrow> no_vcpu_active (arch_state s1)
            \<and> (ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1 \<and> P c)))}"

lemma asking_steps:
  "quiet_step aag use mt = asking_step aag use mt (\<lambda>c. \<not> changes_slots c)" "planned_step aag use mt = asking_step aag use mt (\<lambda>_. True)"
  "call_step aag use mt c \<subseteq> asking_step aag use mt (\<lambda>c'. c' = c)"
  unfolding quiet_step_def planned_step_def asking_step_def by simp_all (fastforce simp: call_step_def planned_step_def)

lemma asking_mono: "(\<And>c. P c \<Longrightarrow> Q c) \<Longrightarrow> asking_step aag use mt P \<subseteq> asking_step aag use mt Q"
  unfolding asking_step_def by (rule subsetI) (simp only: mem_Collect_eq split_beta, blast)

definition names :: "(cptr \<Rightarrow> slot_use) \<Rightarrow> (kernel_call \<Rightarrow> bool) \<Rightarrow> cslot_ptr set \<Rightarrow> det_state \<Rightarrow> bool" where
  "names use P L s \<longleftrightarrow> (\<forall>c i slot. P c \<and> listed use c \<and> carries c s \<and> has_message c \<and> c \<noteq> Yield \<and> asks s i \<and> request_slot i = Some slot
     \<longrightarrow> slot \<in> L)"

context
  fixes aag :: "'a PAS" and U :: "'a set" and use :: "cptr \<Rightarrow> slot_use" and cn :: obj_ref and bits :: nat
    and mt :: obj_ref and st :: det_state and ev :: event and r0 s and u and P :: "kernel_call \<Rightarrow> bool" and L :: "cslot_ptr set"
  assumes u: "u \<in> U" and run: "may_run aag U st" and plan: "on_plan aag U use cn bits mt st"
    and step: "(r0, s) \<in> fst (call_kernel ev st)" and running: "ev \<noteq> event.Interrupt \<longrightarrow> ct_running st"
    and ct: "ct_running st \<Longrightarrow> cur_thread st = mt" and vcpu: "no_vcpu_active (arch_state st)"
    and ev: "ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c st \<and> P c)"
    and names: "names use P L st"
begin

lemmas asked = facts[OF u run plan step running]

lemma asked_call:
  assumes "ev \<noteq> event.Interrupt"
  obtains c where "ev = call_event c" "listed use c" "carries c st" "P c" "may_do aag U (channels aag U st) (call_event c) st"
    "\<forall>i. has_message c \<and> c \<noteq> Yield \<and> asks st i \<longrightarrow> planned_request aag U (channels aag U st) use cn bits i st"
proof -
  have go: "ct_running st" using assms running by simp
  obtain c where c: "ev = call_event c" "listed use c" "carries c st" "P c" using assms ev by blast
  note follows = plan_follows[OF u run plan step running ct[OF go]]
  show thesis
  proof (rule that[OF c])
    show "may_do aag U (channels aag U st) (call_event c) st"
      by (rule listed_call_allowed[OF _ run go follows(2,1) c(2,3)]) (use u in blast)
    have "planned_request aag U (channels aag U st) use cn bits i st" if "has_message c" "c \<noteq> Yield" "asks st i" for i
      by (rule listed_request_planned(2)[OF follows(1) c(2,3) that(1,2) _ that(3)]) (use asked(2) in \<open>simp add: tcb_at_invs\<close>)
    then show "\<forall>i. has_message c \<and> c \<noteq> Yield \<and> asks st i \<longrightarrow> planned_request aag U (channels aag U st) use cn bits i st" by blast
  qed
qed

lemma asked_entry_kept: "kept aag (channels aag U st) L {} UNIV st s"
proof -
  let ?C = "channels aag U st"
  have start: "kept aag ?C M {} UNIV st st" for M
    by (simp add: kept_view_def view_def may_become_def apart_def)
  show ?thesis
  proof (cases "ev = event.Interrupt")
    case True
    have "kept aag ?C {} {} UNIV st s" by (rule quiet_keeps[OF u run plan step running start True vcpu])
    then show ?thesis unfolding kept_view_def view_def prod.case by (auto simp: may_become_def)
  next
    case False
    then obtain c where c: "ev = call_event c" "listed use c" "carries c st" "P c" and may: "may_do aag U ?C (call_event c) st"
      and request: "\<forall>i. has_message c \<and> c \<noteq> Yield \<and> asks st i \<longrightarrow> planned_request aag U ?C use cn bits i st"
      by (rule asked_call) (rule that; blast)
    have active: "ct_active st" by (rule active_from_running) (use False running in simp)
    have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. kept aag ?C L {} UNIV st\<rbrace>, \<lbrace>\<lambda>_. kept aag ?C L {} UNIV st\<rbrace>"
      unfolding c(1)
    proof (rule listed_event_kept[OF start asked(1) active asked(3,6) may])
      show "planned_request aag U ?C use cn bits i st" if "has_message c" "c \<noteq> Yield" "asks st i" for i using request that by blast
      show "slot \<in> L \<and> slot \<in> UNIV \<and> slot \<notin> {}" if "has_message c" "c \<noteq> Yield" "asks st i" "request_slot i = Some slot" for i slot
        using names c that unfolding names_def by blast
    qed
    moreover have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. pas_refined (limits aag U ?C {} u)\<rbrace>,
        \<lbrace>\<lambda>_ s. pas_refined (limits aag U ?C {} u) s \<and> no_vcpu_active (arch_state s)\<rbrace>"
      by (rule event_keeps_limits[OF u _ nothing_twice asked(6,1,4,3) vcpu]) (use may c(1) in \<open>auto simp: channels_def\<close>)
    ultimately have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. kept aag ?C L {} UNIV st\<rbrace>,
        \<lbrace>\<lambda>_ s. kept aag ?C L {} UNIV st s \<and> no_vcpu_active (arch_state s)\<rbrace>"
      by (rule hoare_strengthen_postE[OF both_outcomes]) auto
    from call_kept[OF this asked(2,4) step] show ?thesis .
  qed
qed

lemma asked_entry_lacks:
  assumes l: "lacks aag sending x y st" "x \<noteq> y" and x: "x \<notin> (\<lambda>slot. pasObjectAbs aag (fst slot)) ` L"
  shows "lacks aag sending x y s"
proof -
  let ?C = "channels aag U st" and ?V = "{(x, Types.SyncSend, y)}"
  have apart: "U \<inter> ?C = {}" by (auto simp: channels_def)
  have twice: "(v, a, v) \<notin> ?V" for v a using l(2) by auto
  have limited: "pas_refined (limits aag U ?C ?V u) st"
    using may_run_limits[OF run u] l(1) unfolding limits_refined[OF u apart nothing_twice] limits_refined[OF u apart twice]
    by (auto simp: lacks_def)
  have may: "may_do aag U ?C ev st"
  proof (cases "ev = event.Interrupt")
    case False
    show ?thesis by (rule asked_call[OF False]) simp
  qed simp
  have within: "request_within aag ?V i" if e: "ev \<in> SyscallEvent ` {SysSend, SysNBSend, SysCall}" and i: "asks st i" for i
  proof -
    obtain c where c: "ev = call_event c" "listed use c" "carries c st" "P c" using e ev by blast
    have m: "has_message c \<and> c \<noteq> Yield" using e unfolding c(1) has_message_def by (cases c) auto
    have "slot \<in> L" if "request_slot i = Some slot" for slot using names c m i that unfolding names_def by blast
    moreover have "\<forall>slot \<in> L. pasObjectAbs aag (fst slot) \<noteq> x" using x by auto
    ultimately show ?thesis by (auto simp: request_within_def request_slot_def Arch.cap_within_def intro!: Arch.page_no_send)
  qed
  from entry_keeps_limits[OF u apart twice limited asked(1,4,3) vcpu may within step]
  show ?thesis unfolding limits_refined[OF u apart twice] lacks_def by fastforce
qed

end

lemma asking_shape:
  assumes step: "(g, g') \<in> asking_step aag use mt P" and go: "may_go_on aag U g"
    and plan: "on_plan aag U use cn bits mt (snd (fst g))" and some: "U \<noteq> {}"
  obtains (machine) "only_machine (snd (fst g)) (snd (fst g'))"
  | (enter) u ev r1 r tc s1 where "u \<in> U" "view s1 = view (snd (fst g))" "(r1, s1) \<in> fst (save_registers tc (cur_thread (snd (fst g))) (snd (fst g)))"
      "may_run aag U s1" "on_plan aag U use cn bits mt s1" "(r, snd (fst g')) \<in> fst (call_kernel ev s1)"
      "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s1" "ct_running s1 \<Longrightarrow> cur_thread s1 = mt" "no_vcpu_active (arch_state s1)"
      "ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1 \<and> P c)"
proof -
  obtain tc s m e tc' s' m' e' where g: "g = ((tc, s), m, e)" "g' = ((tc', s'), m', e')" by (metis prod.exhaust)
  obtain u where u: "u \<in> U" using some by blast
  have ok: "may_run aag U s" and plan': "on_plan aag U use cn bits mt s" using go plan g by simp_all
  obtain uop where uop: "(((tc, s), m, e), ((tc', s'), m', e')) \<in> Step (ADT_A uop) ()"
    and mt: "ct_running s \<Longrightarrow> cur_thread s = mt"
    and entry: "\<And>ev r s1. m = KernelMode \<Longrightarrow> e = Some ev \<Longrightarrow> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)
          \<Longrightarrow> no_vcpu_active (arch_state s1)
            \<and> (ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1 \<and> P c))"
    using step unfolding asking_step_def g by auto
  from uop go[unfolded g(1)] show ?thesis
  proof (cases rule: step_shape)
    case (enter ev r1 s1 r)
    note now = entry[OF enter(1,2,4)]
    note s1 = saved_may_run[OF ok u enter(4)] saved_on_plan[OF plan' ok u enter(4)]
    show ?thesis
      by (rule that(2)[of u s1 r1 tc r ev]) (use u enter s1 now mt saved_view[OF enter(4)] in \<open>auto simp: g\<close>)
  next
    case machine
    show ?thesis by (rule that(1)) (use machine(1) in \<open>simp add: g\<close>)
  qed
qed

theorem asking_step_keeps:
  assumes step: "(g, g') \<in> asking_step aag use mt P" and go: "may_go_on aag U g"
    and plan: "on_plan aag U use cn bits mt (snd (fst g))" and some: "U \<noteq> {}"
    and all_named: "\<forall>st. view st = view (snd (fst g)) \<and> on_plan aag U use cn bits mt st \<and> may_run aag U st
      \<and> ct_running st \<and> cur_thread st = mt \<longrightarrow> names use P L st"
  shows "queued (snd (fst g')) x e d r \<Longrightarrow> queued (snd (fst g)) x e d r"
    and "tcb_at q (snd (fst g')) = tcb_at q (snd (fst g))"
    and "lacks aag sending a b (snd (fst g)) \<Longrightarrow> a \<noteq> b \<Longrightarrow> a \<notin> (\<lambda>slot. pasObjectAbs aag (fst slot)) ` L
      \<Longrightarrow> lacks aag sending a b (snd (fst g'))"
    and "caps_of_state (snd (fst g')) slot = Some (EndpointCap ep v R) \<Longrightarrow> \<not> tcb_at (fst slot) (snd (fst g)) \<Longrightarrow> slot \<notin> L
      \<Longrightarrow> caps_of_state (snd (fst g)) slot = Some (EndpointCap ep v R)"
proof -
  let ?s = "snd (fst g)" and ?s' = "snd (fst g')" and ?L = "(\<lambda>slot. pasObjectAbs aag (fst slot)) ` L"
  have names: "\<And>st. view st = view ?s \<Longrightarrow> on_plan aag U use cn bits mt st \<Longrightarrow> may_run aag U st
      \<Longrightarrow> ct_running st \<Longrightarrow> cur_thread st = mt \<Longrightarrow> names use P L st" using all_named by blast
  have ok: "may_run aag U ?s" by (rule go_facts(1)[OF go])
  have "(queued ?s' x e d r \<longrightarrow> queued ?s x e d r) \<and> tcb_at q ?s' = tcb_at q ?s
      \<and> (lacks aag sending a b ?s \<and> a \<noteq> b \<and> a \<notin> ?L \<longrightarrow> lacks aag sending a b ?s')
      \<and> (caps_of_state ?s' slot = Some (EndpointCap ep v R) \<and> \<not> tcb_at (fst slot) ?s \<and> slot \<notin> L
          \<longrightarrow> caps_of_state ?s slot = Some (EndpointCap ep v R))"
    using step go plan some
  proof (cases rule: asking_shape)
    case machine
    have "view ?s' = view ?s" by (rule machine_view_same[OF machine])
    then have "tcb_at q ?s' = tcb_at q ?s" "caps_of_state ?s' = caps_of_state ?s" by (auto simp: view_def dest: fun_cong[where x=q])
    then show ?thesis using machine_queued[OF machine] machine_authority[OF machine, of aag] by (simp add: lacks_def)
  next
    case (enter u ev r1 r2 tc s1)
    have v: "caps_of_state s1 = caps_of_state ?s" "(\<lambda>p. tcb_at p s1) = (\<lambda>p. tcb_at p ?s)" using enter(2) by (simp_all add: view_def)
    have q: "queued s1 x e d r \<Longrightarrow> queued ?s x e d r" using saved_queued[OF enter(3)] ok by (simp add: may_run_def)
    have old: "queued ?s' x e d r \<Longrightarrow> queued s1 x e d r"
      by (rule planned_entry_queued[OF enter(1,4,5,6,7,8,9)]) (use enter(10) in blast)+
    obtain P' where P': "names use P' L s1" "ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1 \<and> P' c)"
    proof (cases "ev = event.Interrupt")
      case True
      show ?thesis by (rule that[of "\<lambda>_. False"]) (simp_all add: names_def True)
    next
      case False
      show ?thesis by (rule that[of P]) (use names[OF enter(2,5,4)] False enter(7,8,10) in auto)
    qed
    note entry = enter(1,4,5,6,7,8,9) P'(2,1)
    note k = asked_entry_kept[OF entry]
    have "tcb_at q ?s' = tcb_at q ?s" using kept_threads[OF k] fun_cong[OF v(2), of q] by simp
    moreover have "caps_of_state ?s slot = Some (EndpointCap ep v R)"
      if "caps_of_state ?s' slot = Some (EndpointCap ep v R)" "\<not> tcb_at (fst slot) ?s" "slot \<notin> L"
    proof -
      have "watched (\<lambda>p. tcb_at p s1) slot" using that(2) v(2) by (simp add: watched_def)
      from kept_slot[OF k this] show ?thesis using that(1,3) unfolding v(1) may_become_def by (auto simp: same_frame_def)
    qed
    moreover have "lacks aag sending a b ?s'" if "lacks aag sending a b ?s" "a \<noteq> b" "a \<notin> ?L"
    proof -
      have "lacks aag sending a b s1" by (rule saved_lacks[OF disjI2[OF refl] ok enter(1,3) that(1)]) (use that(2) in auto)
      from asked_entry_lacks[OF entry this that(2,3)] show ?thesis .
    qed
    ultimately show ?thesis using q old by blast
  qed
  then show "queued ?s' x e d r \<Longrightarrow> queued ?s x e d r" "tcb_at q ?s' = tcb_at q ?s"
    "lacks aag sending a b ?s \<Longrightarrow> a \<noteq> b \<Longrightarrow> a \<notin> ?L \<Longrightarrow> lacks aag sending a b ?s'"
    "caps_of_state ?s' slot = Some (EndpointCap ep v R) \<Longrightarrow> \<not> tcb_at (fst slot) ?s \<Longrightarrow> slot \<notin> L \<Longrightarrow> caps_of_state ?s slot = Some (EndpointCap ep v R)"
    by blast+
qed

text \<open>A quiet step names no slot at all.\<close>

lemma quiet_names:
  assumes "on_plan aag U use cn bits mt s" "may_run aag U s" "cur_thread s = mt"
  shows "names use (\<lambda>c. \<not> changes_slots c) {} s"
proof -
  have follows: "follows_plan aag U (channels aag U s) use cn bits s" using assms(1,3) unfolding on_plan_def by metis
  have tcb: "tcb_at (cur_thread s) s" using assms(2) by (simp add: may_run_def tcb_at_invs)
  show ?thesis unfolding names_def
  proof (intro allI impI, elim conjE)
    fix c i slot assume c: "\<not> changes_slots c" "listed use c" "carries c s" "has_message c" "c \<noteq> Yield" "asks s i" and slot: "request_slot i = Some slot"
    from names_no_slot[OF follows c(2-5) tcb c(1,6)] slot show "slot \<in> {}" by simp
  qed
qed

section \<open>What the monitor does leaves the messages as they are\<close>

context sel4_kernel
begin

text \<open>
  \<open>tool_call\<close>: a call of the monitor that gives, narrows or takes back a grant, or one that changes no slot. Of a domain's slots
  it names only the slots for grants, and of its own only spare ones.
\<close>

definition holder_slot :: "cptr \<Rightarrow> 64 word \<Rightarrow> 8 word \<Rightarrow> bool" where
  "holder_slot root i sz \<longleftrightarrow> (\<exists>d sl. (d, sl) \<in> keys \<and> root = node d \<and> sz = depth d \<and> i \<in> {first d + ucast sl, first d + most + ucast sl})"

fun tool_call :: "kernel_call \<Rightarrow> bool" where
  "tool_call (Copy root i sz from j sz' rights) = (use j = Spare \<and> holder_slot root i sz)"
| "tool_call (Delete root i sz) = (root = own_cnode \<and> sz = 64 \<and> use i = Spare \<or> holder_slot root i sz)"
| "tool_call _ = True"

definition tool_slots :: "cslot_ptr set" where "tool_slots = spares \<union> call_slot ` keys \<union> send_slot ` keys"

lemma tool_names:
  assumes plan: "on_plan aag U use cn bits mt s" and ok: "may_run aag U s" "cur_thread s = mt" and nodes: "nodes_held (caps_of_state s)"
  shows "names use tool_call tool_slots s"
  unfolding names_def
proof (intro allI impI, elim conjE)
  fix c i slot assume c: "tool_call c" "listed use c" "carries c s" "has_message c" "c \<noteq> Yield" and asks: "asks s i"
    and slot: "request_slot i = Some slot"
  have follows: "follows_plan aag U (channels aag U s) use cn bits s" using plan ok(2) unfolding on_plan_def by metis
  have tcb: "tcb_at (cur_thread s) s" using ok(1) by (simp add: may_run_def tcb_at_invs)
  have own: "0 < bits" "bits < 64" "caps_of_state s (own_slot own_cnode) = Some (own_cspace cn bits)"
    using follows unfolding slots_planned_def by blast+
  note holds = planned[OF follows]
  let ?Good = "\<lambda>j. \<forall>slot. request_slot j = Some slot \<longrightarrow> slot \<in> tool_slots"
  have result: "slot \<in> tool_slots"
    if "caps_of_state s (own_slot (fst (sends c))) = Some cap" "decodes_to c cap (own_slot (fst (sends c))) (found_at s cn bits) s ?Good" for cap
    using asks_what_decodes(2)[OF follows c(2-5) tcb that asks] slot by blast
  have look: "found_at s cn bits own_cnode = (own_cspace cn bits, own_slot own_cnode)" by (rule own_look[OF own(3)])
  have spare: "own_slot p \<in> tool_slots" if "use p = Spare" for p using that by (simp add: tool_slots_def spares_def)
  have holder: "\<exists>d. root = node d \<and> sz = depth d \<and> 0 < unat sz \<and> caps_of_state s (own_slot root) = Some (CNodeCap (cnode d) (unat sz) [])
      \<and> (cnode d, place (unat sz) i) \<in> tool_slots" if h: "holder_slot root i sz" for root i sz
  proof -
    obtain d sl where k: "(d, sl) \<in> keys" "root = node d" "sz = depth d" "i \<in> {first d + ucast sl, first d + most + ucast sl}"
      using h unfolding holder_slot_def by blast
    have "call_slot (d, sl) = (cnode d, place (unat (depth d)) (first d + ucast sl))"
      "send_slot (d, sl) = (cnode d, place (unat (depth d)) (first d + most + ucast sl))" by (simp_all add: call_slot_def send_slot_def)
    then have "(cnode d, place (unat sz) i) \<in> tool_slots" using k imageI[OF k(1), of call_slot] imageI[OF k(1), of send_slot]
      unfolding tool_slots_def by auto
    then show ?thesis using k(2,3) nodes depth_facts(2)[OF k(1)] unfolding nodes_held_def by blast
  qed
  show "slot \<in> tool_slots"
  proof (cases c)
    case (Copy root j sz here src sz' rights)
    have l: "here = own_cnode" "sz' = 64" "use src = Spare" "holder_slot root j sz" using c(1,2) Copy by auto
    obtain sc where sc: "caps_of_state s (own_slot src) = Some sc" "sc = NullCap \<or> (\<exists>ep b R. sc = EndpointCap ep b R)"
      using holds(6)[OF l(3)] by blast
    obtain d where d: "0 < unat sz" "caps_of_state s (own_slot root) = Some (CNodeCap (cnode d) (unat sz) [])"
        "(cnode d, place (unat sz) j) \<in> tool_slots" using holder[OF l(4)] by blast
    show ?thesis
      by (rule result[of "CNodeCap (cnode d) (unat sz) []"])
         (simp add: Copy d(2), unfold Copy l(1,2), rule decode_copy(1)[where look="found_at s cn bits", OF look own(1,2) sc], use d in \<open>simp_all add: request_slot_def\<close>)
  next
    case (Mint root j sz here src sz' rights badge)
    have l: "here = own_cnode" "sz' = 64" "use src = Endpoint" "root = own_cnode" "sz = 64" "use j = Spare" using c(2) Mint by auto
    obtain x b R where sc: "caps_of_state s (own_slot src) = Some (EndpointCap x b R)" using holds(3)[OF l(3)] by blast
    show ?thesis
      by (rule result[of "own_cspace cn bits"])
         (simp add: Mint l(4) own(3), unfold Mint l(1,2) own_cspace_def, rule decode_copy(2)[where look="found_at s cn bits", OF look own(1,2) sc],
          use own(1,2) l(5) spare[OF l(6)] in \<open>simp_all add: request_slot_def\<close>)
  next
    case (Revoke root j sz)
    have l: "root = own_cnode" "sz = 64" "use j = Spare" using c(2) Revoke by auto
    show ?thesis
      by (rule result[of "own_cspace cn bits"])
         (simp add: Revoke l(1) own(3), unfold Revoke own_cspace_def, intro allI impI, rule hoare_strengthen_postE_R,
          rule decode_cnode_one(1)[rule_format], use own(1,2) l(2) spare[OF l(3)] in \<open>auto simp: request_slot_def\<close>)
  next
    case (Delete root j sz)
    show ?thesis
    proof (cases "holder_slot root j sz")
      case True
      obtain d where d: "0 < unat sz" "caps_of_state s (own_slot root) = Some (CNodeCap (cnode d) (unat sz) [])"
          "(cnode d, place (unat sz) j) \<in> tool_slots" using holder[OF True] by blast
      show ?thesis
        by (rule result[of "CNodeCap (cnode d) (unat sz) []"])
           (simp add: Delete d(2), unfold Delete, intro allI impI, rule hoare_strengthen_postE_R,
            rule decode_cnode_one(2)[rule_format], use d in \<open>auto simp: request_slot_def\<close>)
    next
      case False
      then have l: "root = own_cnode" "sz = 64" "use j = Spare" using c(1) Delete by auto
      show ?thesis
        by (rule result[of "own_cspace cn bits"])
           (simp add: Delete l(1) own(3), unfold Delete own_cspace_def, intro allI impI, rule hoare_strengthen_postE_R,
            rule decode_cnode_one(2)[rule_format], use own(1,2) l(2) spare[OF l(3)] in \<open>auto simp: request_slot_def\<close>)
    qed
  qed (use names_no_slot[OF follows c(2-5) tcb _ asks] slot in simp_all)
qed

text \<open>
  \<open>tool_step\<close> is a step of the monitor with only such calls. Over any number of them no message appears or changes, and
  the two conditions on who can send stay true. So what the core knows of messages stays right.
\<close>

abbreviation tool_step :: "(det_state global_state \<times> det_state global_state) set" where
  "tool_step \<equiv> asking_step aag use mt tool_call"

lemma tool_step_planned: "tool_step \<subseteq> planned_step aag use mt"
  unfolding asking_steps(2) by (rule subsetI) (simp only: asking_step_def mem_Collect_eq split_beta, blast)

definition ready :: "det_state global_state \<Rightarrow> bool" where
  "ready g \<longleftrightarrow> may_go_on aag U g \<and> on_plan aag U use cn bits mt (snd (fst g)) \<and> nodes_held (caps_of_state (snd (fst g)))
     \<and> only_by_grant (snd (fst g)) \<and> others_cannot_send (snd (fst g))"

lemma tool_step_ready:
  assumes step: "(g, g') \<in> tool_step" and ready: "ready g"
  shows "ready g'" and "queued (snd (fst g')) x e p r \<Longrightarrow> queued (snd (fst g)) x e p r"
proof -
  let ?s = "snd (fst g)" and ?s' = "snd (fst g')"
  have go: "may_go_on aag U g" and plan: "on_plan aag U use cn bits mt ?s" and in_nodes: "nodes_held (caps_of_state ?s)"
    and now: "only_by_grant ?s" "others_cannot_send ?s" using ready unfolding ready_def by blast+
  have planned: "(g, g') \<in> untrusted_step aag U \<union> planned_step aag use mt" using step tool_step_planned by blast
  have named: "names use tool_call tool_slots st" if "view st = view ?s" "on_plan aag U use cn bits mt st" "may_run aag U st" "ct_running st" "cur_thread st = mt" for st
    by (rule tool_names[OF that(2,3,5)]) (use in_nodes that(1) in \<open>simp add: view_def\<close>)
  then have all_named: "\<forall>st. view st = view ?s \<and> on_plan aag U use cn bits mt st \<and> may_run aag U st \<and> ct_running st \<and> cur_thread st = mt
      \<longrightarrow> names use tool_call tool_slots st" by blast
  note after = asking_step_keeps[OF step go plan some all_named]
  show "queued ?s' x e p r \<Longrightarrow> queued ?s x e p r" by (rule after(1))
  have "may_go_on aag U g' \<and> on_plan aag U use cn bits mt ?s'"
    by (rule planned_run_keeps_plan[OF _ go plan some]) (use planned in blast)
  moreover have "nodes_held (caps_of_state ?s')" using in_nodes step_nodes(2)[OF planned go plan some] by (simp add: nodes_held_def)
  moreover
  have cn: "pasObjectAbs aag cn \<notin> U" using plan unfolding on_plan_def slots_planned_def by blast
  have "node_party \<in> U" if "node_party = pasObjectAbs aag (cnode d)" for node_party d
  proof -
    have "cnode d \<in> domain_cnodes use cn bits ?s" using in_nodes nodes unfolding nodes_held_def domain_cnodes_def by blast
    then show ?thesis using plan that unfolding on_plan_def by blast
  qed
  then have apart: "pasObjectAbs aag cn \<noteq> pasObjectAbs aag (cnode d)" for d using cn by metis
  have slot: "slot \<in> call_slot ` keys \<union> send_slot ` keys \<or> fst slot = cn" if "slot \<in> tool_slots" for slot
    using that unfolding tool_slots_def spares_def by auto
  have party: "pasObjectAbs aag (fst slot) = pasObjectAbs aag cn \<or> pasObjectAbs aag (fst slot) \<in> range (\<lambda>d. pasObjectAbs aag (cnode d))"
    if "slot \<in> tool_slots" for slot
    using slot[OF that] by (auto simp: call_slot_def send_slot_def)
  have "others_cannot_send ?s'" unfolding others_cannot_send_def
  proof (intro ballI conjI)
    fix y obj assume y: "y \<in> U - range (\<lambda>d. pasObjectAbs aag (cnode d))" "obj \<in> tools"
    show n: "y \<noteq> pasObjectAbs aag (ep obj)" using now(2) y unfolding others_cannot_send_def by blast
    have "y \<notin> (\<lambda>slot. pasObjectAbs aag (fst slot)) ` tool_slots" using party y(1) cn by fastforce
    then show "lacks aag sending y (pasObjectAbs aag (ep obj)) ?s'"
      using after(3)[OF _ n] now(2) y unfolding others_cannot_send_def by blast
  qed
  moreover have "only_by_grant ?s'" unfolding only_by_grant_def
  proof (intro allI impI, elim conjE)
    fix d l i obj b R assume l: "pasObjectAbs aag l = pasObjectAbs aag (cnode d)" "\<not> tcb_at l ?s'" "obj \<in> tools"
      and c: "caps_of_state ?s' (l, i) = Some (EndpointCap (ep obj) b R)" "AllowWrite \<in> R"
    have t: "\<not> tcb_at l ?s" using l(2) after(2) by simp
    show "(l, i) \<in> call_slot ` keys \<union> send_slot ` keys"
    proof (cases "(l, i) \<in> tool_slots")
      case True
      then show ?thesis using slot[OF True] apart[of d] l(1) by auto
    next
      case False
      have "caps_of_state ?s (l, i) = Some (EndpointCap (ep obj) b R)" by (rule after(4)[OF c(1) _ False]) (simp add: t)
      then show ?thesis using now(1) l(1,3) t c(2) unfolding only_by_grant_def by blast
    qed
  qed
  ultimately show "ready g'" unfolding ready_def by blast
qed

theorem tool_run_messages:
  assumes run: "(g, g') \<in> tool_step\<^sup>*" and ready: "ready g"
  shows "ready g'" and "messages_shown named said (snd (fst g)) q f \<Longrightarrow> messages_shown named said (snd (fst g')) q f"
proof -
  have "ready g' \<and> (\<forall>x e p r. queued (snd (fst g')) x e p r \<longrightarrow> queued (snd (fst g)) x e p r)"
    using run
  proof (induction rule: rtrancl_induct)
    case (step h h')
    then show ?case using tool_step_ready[OF step.hyps(2)] by blast
  qed (use ready in blast)
  then show "ready g'" "messages_shown named said (snd (fst g)) q f \<Longrightarrow> messages_shown named said (snd (fst g')) q f"
    unfolding messages_shown_def by blast+
qed

text \<open>These are the monitor's quiet steps, and its calls to give, narrow and take back a grant.\<close>

lemma tool_steps:
  "quiet_step aag use mt \<subseteq> tool_step"
  "tool_call c \<Longrightarrow> call_step aag use mt c \<subseteq> tool_step"
proof -
  have "tool_call c" if "\<not> changes_slots c" for c using that by (cases c) simp_all
  then have "asking_step aag use mt (\<lambda>c. \<not> changes_slots c) \<subseteq> tool_step" by (rule asking_mono)
  then show "quiet_step aag use mt \<subseteq> tool_step" unfolding asking_steps(1) .
  assume "tool_call c"
  then have "asking_step aag use mt (\<lambda>c'. c' = c) \<subseteq> tool_step" by (intro asking_mono) simp
  then show "call_step aag use mt c \<subseteq> tool_step" using asking_steps(3) by blast
qed

lemma grant_calls:
  "tool_call (grant_mint p e b)" "use p = Spare \<Longrightarrow> c \<in> set (grant_end p) \<Longrightarrow> tool_call c" "tool_call (Revoke own_cnode p 64)"
  "use p = Spare \<Longrightarrow> (d, sl) \<in> keys \<Longrightarrow> c \<in> set (slot_copies d p sl rights) \<Longrightarrow> tool_call c"
  "(d, sl) \<in> keys \<Longrightarrow> c \<in> set (grant_cut most (node d) (first d) (depth d) sl) \<Longrightarrow> tool_call c"
proof -
  have held: "holder_slot (node d) (first d + ucast sl) (depth d)" "holder_slot (node d) (first d + most + ucast sl) (depth d)"
    if "(d, sl) \<in> keys" for d sl using that unfolding holder_slot_def by blast+
  show "tool_call (grant_mint p e b)" "use p = Spare \<Longrightarrow> c \<in> set (grant_end p) \<Longrightarrow> tool_call c" "tool_call (Revoke own_cnode p 64)"
    by (auto simp: grant_mint_def grant_end_def)
  show "use p = Spare \<Longrightarrow> (d, sl) \<in> keys \<Longrightarrow> c \<in> set (slot_copies d p sl rights) \<Longrightarrow> tool_call c"
    "(d, sl) \<in> keys \<Longrightarrow> c \<in> set (grant_cut most (node d) (first d) (depth d) sl) \<Longrightarrow> tool_call c"
    using held by (auto simp: grant_copies_def grant_cut_def split: if_splits)
qed

lemma shown_ready:
  assumes "shows_messages named said (g, middle) k" shows "ready g"
proof -
  have here: "in_place g middle (caps_in (tool_grants k))" using assms unfolding shows_messages_def shows_tools_def prod.case by blast
  show ?thesis using assms here_plan(1,2,4)[OF here] unfolding ready_def shows_messages_def by simp
qed

text \<open>So a quiet step of the monitor leaves all of it as it is.\<close>

theorem quiet_step_follows:
  assumes step: "(g, g') \<in> quiet_step aag use mt" and shown: "shows_messages named said (g, middle) k"
  shows "shows_messages named said (g', middle) k"
proof -
  let ?s = "snd (fst g)"
  have here: "in_place g middle (caps_in (tool_grants k))" and held: "threads_held (caps_of_state ?s)"
    and numbered: "\<forall>n sl. tool_grants k n sl \<noteq> None \<longrightarrow> (\<exists>d. n = num d \<and> (d, sl) \<in> keys)"
    using shown unfolding shows_messages_def shows_tools_def prod.case by blast+
  have other: "(g, g') \<in> other_step aag U use mt" using step by blast
  have run: "(g, g') \<in> (untrusted_step aag U \<union> planned_step aag use mt)\<^sup>*" using step quiet_step_planned by blast
  have "shows_tools (g', middle) (tool_grants k)"
    unfolding shows_tools_def prod.case using others_in_place[OF other here] threads_stay[OF run here held] numbered by blast
  moreover have "(g, g') \<in> tool_step\<^sup>*" using step tool_steps(1) by blast
  note after = tool_run_messages[OF this shown_ready[OF shown]]
  have "messages_shown named said (snd (fst g')) (s_queue k) (s_inflight k)"
    by (rule after(2)) (use shown in \<open>simp add: shows_messages_def\<close>)
  ultimately show ?thesis using after(1) unfolding shows_messages_def ready_def by simp
qed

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
