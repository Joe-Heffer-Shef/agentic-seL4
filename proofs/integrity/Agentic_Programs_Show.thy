theory Agentic_Programs_Show
  imports Agentic_Domain_Shows Agentic_Memory_Shows
begin

text \<open>
  \<open>Agentic_Domain_Shows\<close> is about the messages of a domain, and \<open>Agentic_Memory_Shows\<close> about what the monitor's calls do to
  shared memory. This theory puts them together for one step of a domain, whatever its program does. The step changes the
  contents of at most the shared pages that the domain may write to, and what the core knows then changes as
  \<open>domain_changes\<close> allows. \<open>proofs/integrity/README.md\<close> has the assumptions.
\<close>

section \<open>Memory and one request of a domain\<close>

text \<open>
  When a domain enters the kernel, memory changes only where the kernel writes a message: in a thread's message buffer. So a page
  that is no message buffer stays as it is. \<open>calm\<close> says that for one address, and keeps the monitor's page tables as well.
\<close>

text \<open>
  A fault changes the sender's thread before the message goes out, and l4v's invariants ask something of that fault. All
  that is needed here is where the message buffers are, so \<open>buffers_aligned\<close> says only that.
\<close>

definition buffers_aligned :: "det_state \<Rightarrow> bool" where
  "buffers_aligned s \<longleftrightarrow> (\<forall>t tcb q R sz dev m. kheap s t = Some (TCB tcb) \<and> tcb_ipcframe tcb = ArchObjectCap (AARCH64_A.FrameCap q R sz dev m)
     \<longrightarrow> is_aligned (q + (tcb_ipc_buffer tcb && mask (AARCH64.pageBitsForSize sz))) msg_align_bits)"

context Arch begin

lemma valid_buffers_aligned:
  assumes "valid_objs s" shows "buffers_aligned s"
  unfolding buffers_aligned_def
proof (intro allI impI, elim conjE)
  fix t tcb q R sz dev m assume t: "kheap s t = Some (TCB tcb)" and f: "tcb_ipcframe tcb = ArchObjectCap (FrameCap q R sz dev m)"
  have v: "valid_tcb t tcb s" using valid_objsE[OF assms t] by (simp add: valid_obj_def)
  then have b: "is_aligned (tcb_ipc_buffer tcb) msg_align_bits" "s \<turnstile> ArchObjectCap (FrameCap q R sz dev m)"
    using f unfolding valid_tcb_def by (auto simp: tcb_cap_cases_def valid_ipc_buffer_cap_def)
  have "is_aligned q (pageBitsForSize sz)" using b(2) by (auto simp: valid_cap_def cap_aligned_def)
  moreover have "msg_align_bits \<le> pageBitsForSize sz"
    by (cases sz) (simp_all add: msg_align_bits pageBitsForSize_def bit_simps)
  ultimately show "is_aligned (q + (tcb_ipc_buffer tcb && mask (pageBitsForSize sz))) msg_align_bits"
    using b(1) by (intro is_aligned_add is_aligned_andI1) (auto elim: is_aligned_weaken)
qed

end

lemmas valid_buffers_aligned = Arch.valid_buffers_aligned

lemma buffer_found_aligned:
  "\<lbrace>calm aag me p m and buffers_aligned\<rbrace> AARCH64_A.lookup_ipc_buffer True t \<lbrace>\<lambda>rv s. calm aag me p m s \<and> clear_of p rv\<rbrace>"
  unfolding AARCH64_A.lookup_ipc_buffer_def
  apply (wpsimp wp: get_cap_wp thread_get_wp')
  apply (clarsimp simp: cte_wp_at_caps_of_state get_tcb_ko_at[symmetric])
  apply (frule calm_buffers[where t=t])
  apply (auto simp: buffer_of_thread message_buffer_def Arch.buffer_in_frame caps_of_state_tcb_index_trans tcb_cnode_map_def vm_read_write_def
      clear_of_def buffers_aligned_def get_tcb_def split: option.splits kernel_object.splits)
  apply blast+
  done

lemma transfer_calm_aligned:
  "\<lbrace>calm aag me p m and buffers_aligned\<rbrace> do_ipc_transfer q ep b False r \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
  unfolding do_ipc_transfer_def
  apply (rule bind_wp_fwd, rule buffer_found_aligned)
  apply (rename_tac buf)
  apply (rule_tac P="clear_of p buf" in hoare_gen_asm_conj)
  apply (unfold do_normal_transfer_def do_fault_transfer_def transfer_caps_def if_False return_bind transfer_caps_loop.simps)
  apply (rule hoare_weaken_pre)
   apply (wp set_mrs_calm copy_mrs_calm thread_get_wp' get_mi_length hoare_vcg_all_lift hoare_drop_imps | wpc | simp)+
  done

lemma fault_aligned: "thread_set (tcb_fault_update h) t \<lbrace>buffers_aligned\<rbrace>"
  unfolding thread_set_def set_object_def
  by (wpsimp wp: get_object_wp) (auto simp: buffers_aligned_def get_tcb_def split: option.splits kernel_object.splits)

lemma endpoint_aligned: "set_endpoint ep e \<lbrace>buffers_aligned\<rbrace>"
  unfolding set_simple_ko_def set_object_def
  by (wpsimp wp: get_object_wp) (auto simp: buffers_aligned_def)

lemma send_calm:
  "\<lbrace>calm aag me p m and buffers_aligned\<rbrace> send_ipc block call b False gr t ep \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
  unfolding send_ipc_def
  apply (rule bind_wp[OF _ get_simple_ko_sp])
  apply (rename_tac e, case_tac e; simp split del: if_split)
    apply wpsimp
   apply wpsimp
  apply (rename_tac q, case_tac q; simp split del: if_split)
  apply (rename_tac x xs)
  apply (rule bind_wp_fwd[where Q'="\<lambda>_. calm aag me p m and buffers_aligned"])
   apply (wpsimp wp: endpoint_aligned)
  apply (simp only: K_bind_def)
  apply (wpsimp wp: transfer_calm_aligned hoare_drop_imps)
  done

lemma fault_calm:
  assumes st: "calm aag me p m st" "invs st" and plain: "plain_thread aag C t (view st)"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_fault t k \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
proof -
  let ?H = "can_use st t"
  have own: "\<And>c. ?H c \<Longrightarrow> plain_cap aag C c" using plain unfolding plain_own by blast
  have faulted: "\<lbrace>\<lambda>s. calm aag me p m s \<and> buffers_aligned s\<rbrace> thread_set (tcb_fault_update h) t \<lbrace>\<lambda>_. calm aag me p m and buffers_aligned\<rbrace>" for h
  proof -
    have "thread_set (tcb_fault_update h) t \<lbrace>calm aag me p m\<rbrace>" by (rule thread_set_calm) simp
    from hoare_vcg_conj_lift[OF this fault_aligned] show ?thesis by (simp add: pred_conj_def)
  qed
  have send: "\<lbrace>\<lambda>s. s = st\<rbrace> do thread_set (tcb_fault_update h) t; send_ipc True True b False True t ep od
      \<lbrace>\<lambda>_. calm aag me p m\<rbrace>" for ep b h
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. calm aag me p m and buffers_aligned"])
     apply (rule hoare_weaken_pre, rule faulted)
     apply (use st in \<open>simp add: valid_buffers_aligned invs_valid_objs\<close>)
    apply (simp only: K_bind_def)
    apply (rule send_calm)
    done
  have double: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_double_fault t x y \<lbrace>\<lambda>_. calm aag me p m\<rbrace>" for x y
    unfolding handle_double_fault_def by (wpsimp simp: st)
  have "\<lbrace>\<lambda>s. s = st\<rbrace> send_fault_ipc t k \<lbrace>\<lambda>_. calm aag me p m\<rbrace>, \<lbrace>\<lambda>_ s. s = st\<rbrace>"
    unfolding send_fault_ipc_def Let_def cap_fault_on_failure_def fun_app_def
    apply (rule bindE_wp_fwd[where Q'="\<lambda>_ s. s = st"], wpsimp wp: thread_get_wp')
    apply (rule bindE_wp_fwd[where Q'="\<lambda>c s. s = st \<and> ?H c"])
     apply (rule handleE'_wp[where F="\<lambda>_ s. s = st"])
      apply wpsimp
     apply (rule own_lookup(1)[OF plain_flat[OF plain]], assumption)
    apply (rule known(2))
    apply (rename_tac cap, frule own, case_tac cap; simp split del: if_split; (solves wpsimp)?)
    apply (split if_split, intro conjI impI)
     apply (simp add: liftE_validE)
     apply (rule send[unfolded K_bind_def])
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

lemma domain_receives_calm:
  assumes st: "calm aag me p m st" "invs st" "pas_refined (limits aag U C V u) st" and plain: "plain_thread aag C (cur_thread st) (view st)"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_recv blocking \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
proof -
  let ?t = "cur_thread st" and ?H = "can_use st (cur_thread st)" and ?good = "calm aag me p m"
  have own: "\<And>c. ?H c \<Longrightarrow> plain_cap aag C c" using plain unfolding plain_own by blast
  have t: "tcb_at ?t st" using st(2) by (simp add: tcb_at_invs)
  have forget: "\<lbrace>\<lambda>s. s = st\<rbrace> delete_caller_cap ?t
      \<lbrace>\<lambda>_ s. (pas_refined (limits aag U C V u) s \<and> invs s) \<and> ?good s \<and> tcb_at ?t s\<rbrace>"
    by (rule hoare_weaken_pre, rule hoare_vcg_conj_lift[OF forget_caller_keeps_limits
          hoare_vcg_conj_lift[OF delete_caller_cap_calm]], wpsimp) (use st t in auto)
  have wait: "\<lbrace>\<lambda>s. s = st\<rbrace> delete_caller_cap ?t >>= (\<lambda>_. receive_ipc ?t (EndpointCap ep b R) blocking) \<lbrace>\<lambda>_. ?good\<rbrace>"
    if "pasObjectAbs aag ep \<in> C" for ep b R
    by (rule bind_wp_fwd, rule forget, rule hoare_weaken_pre, rule receive_calm[where U=U and C=C and V=V and u=u]) (simp add: that)
  show ?thesis
    unfolding handle_recv_def Let_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>t s. s = st \<and> t = ?t"], wpsimp)
    apply (rename_tac t, case_tac "t \<noteq> ?t", simp, simp only: not_not simp_thms)
    apply (rule bind_wp_fwd[where Q'="\<lambda>ptr s. s = st"], wpsimp wp: user_getreg_inv)
    apply (rule catch_wp[where E="\<lambda>_ s. s = st"], rule fault_calm[OF st(1,2) plain])
    apply (subst fun_app_def, unfold cap_fault_on_failure_def)
    apply (rule handleE'_wp[where F="\<lambda>_ s. s = st"], wpsimp)
    apply (rule bindE_wp_fwd, rule own_lookup(1)[OF plain_flat[OF plain]], assumption)
    apply (rule known(2))
    apply (rename_tac cap, frule own, case_tac cap; simp split del: if_split; (solves \<open>wpsimp simp: st\<close>)?)
     apply (rename_tac R, case_tac "AllowRead \<in> R"; simp)
      apply (rule wait, erule conjunct2)
     apply wpsimp
    apply (wpsimp wp: get_simple_ko_wp simp: st)
    done
qed

context Arch begin

lemma vm_fault_calm:
  "\<lbrace>\<lambda>s. calm aag me p m s \<and> invs s \<and> view s = v\<rbrace> handle_vm_fault t f
    \<lbrace>\<lambda>_ s. calm aag me p m s \<and> invs s \<and> view s = v\<rbrace>, \<lbrace>\<lambda>_ s. calm aag me p m s \<and> invs s \<and> view s = v\<rbrace>"
proof -
  have read: "as_user t getRestartPC \<lbrace>P\<rbrace>" for P :: "det_state \<Rightarrow> bool" by (rule as_user_inv, rule getRestartPC_inv)
  have far: "do_machine_op getFAR \<lbrace>P\<rbrace>" "do_machine_op getESR \<lbrace>P\<rbrace>" for P :: "det_state \<Rightarrow> bool"
    by (wpsimp wp: dmo_wp simp: getFAR_def getESR_def)+
  have rest: "do_machine_op (addressTranslateS1 a) \<lbrace>\<lambda>s. invs s \<and> view s = v\<rbrace>" for a
    by (intro hoare_vcg_conj_lift) (wp dmo_invs_lift | wpsimp simp: addressTranslateS1_def)+
  show ?thesis unfolding handle_vm_fault_def by (cases f; wpsimp wp: far read rest)
qed

lemma hypervisor_fault_calm:
  assumes fault: "\<And>g. \<lbrace>\<lambda>s. calm aag me p m s \<and> invs s \<and> view s = v\<rbrace> handle_fault t g \<lbrace>\<lambda>_. R\<rbrace>"
  shows "\<lbrace>\<lambda>s. calm aag me p m s \<and> invs s \<and> view s = v\<rbrace> handle_hypervisor_fault t f \<lbrace>\<lambda>_. R\<rbrace>"
proof (cases f)
  case (ARMVCPUFault hsr)
  have esr: "do_machine_op getESR \<lbrace>P\<rbrace>" for P :: "det_state \<Rightarrow> bool"
    by (wpsimp wp: dmo_wp simp: getESR_def)
  have "\<lbrace>\<lambda>s. calm aag me p m s \<and> invs s \<and> view s = v\<rbrace> do_machine_op getESR >>= (\<lambda>esr. handle_fault t (g esr)) \<lbrace>\<lambda>_. R\<rbrace>" for g
    by (rule bind_wp_fwd, rule esr, rule fault)
  then show ?thesis unfolding ARMVCPUFault by (simp add: fault)
qed

end

context
  fixes st :: det_state and aag :: "'a PAS" and U C :: "'a set" and V u and me :: 'a and p m
  assumes st: "einvs st" "ct_active st" "schact_is_rct st" "calm aag me p m st" "pas_refined (limits aag U C V u) st" and answer: "may_answer st"
    and plain: "plain_thread aag C (cur_thread st) (view st)"
begin

private abbreviation (input) "good \<equiv> calm aag me p m"

lemma domain_asks_calm: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking \<lbrace>\<lambda>_. good\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof (rule invocation_lift_current[where P=good and R="\<lambda>s. good s \<and> ct_active s", OF st(4,1-3)])
  let ?t = "cur_thread st"
  have inv: "invs st" using st(1) by simp
  show "finds_capabilities st \<or> (\<forall>f. \<lbrace>\<lambda>s. s = st\<rbrace> handle_fault ?t f \<lbrace>\<lambda>_. good\<rbrace>)" using fault_calm[OF st(4) inv plain] by blast
  show "\<lbrace>\<lambda>s. good s \<and> st_tcb_at ((=) Structures_A.Restart) ?t s\<rbrace> set_thread_state ?t Structures_A.Running \<lbrace>\<lambda>_. good\<rbrace>" by wpsimp
  show "\<lbrace>\<lambda>s. good s \<and> invs s\<rbrace> reply_from_kernel ?t x \<lbrace>\<lambda>_. good\<rbrace>" for x by (rule hoare_weaken_pre[OF reply_from_kernel_calm]) auto
  show "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state ?t Structures_A.Restart \<lbrace>\<lambda>_ s. good s \<and> ct_active s\<rbrace>"
    by (rule hoare_weaken_pre, rule hoare_vcg_conj_lift[OF plain_sets_calm(3) now_active]) (simp add: st)
  show "\<lbrace>\<lambda>s. einvs s \<and> simple_sched_action s \<and> valid_invocation i s \<and> good s \<and> ct_active s\<rbrace>
      perform_invocation blocking calling i \<lbrace>\<lambda>_ s. good s \<and> invs s\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>" if "asks st i" for i
  proof (rule hoare_weaken_preE, rule with_invariants[where P="\<lambda>s. (einvs s \<and> simple_sched_action s \<and> valid_invocation i s \<and> good s) \<and> ct_active s"])
    show "\<lbrace>\<lambda>s. (einvs s \<and> simple_sched_action s \<and> valid_invocation i s \<and> good s) \<and> ct_active s\<rbrace>
        perform_invocation blocking calling i \<lbrace>\<lambda>_. good\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
      using own_asks[OF plain that]
    proof (elim disjE exE conjE)
      fix ep b R assume i: "i = InvokeEndpoint ep b False (AllowGrantReply \<in> R)"
      show ?thesis unfolding i
        apply simp
        apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. good s \<and> buffers_aligned s"])
         apply (wpsimp simp: valid_buffers_aligned invs_valid_objs)
        apply (rule bind_wp_fwd[where Q'="\<lambda>_. good"], rule hoare_weaken_pre, rule send_calm, simp)
        apply wpsimp
        done
    next
      fix n b assume i: "i = InvokeNotification n b"
      show ?thesis unfolding i
        apply simp
        apply (rule bindE_wp_fwd[where Q'="\<lambda>_. good"])
         apply (simp only: liftE_validE)
         apply wpsimp
        apply wpsimp
        done
    qed
  qed auto
qed

lemma domain_event_calm:
  assumes "ev \<noteq> event.Interrupt"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. good\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof -
  let ?t = "cur_thread st"
  have inv: "invs st" using st(1) by simp
  have fault: "\<lbrace>\<lambda>s. good s \<and> invs s \<and> view s = view st\<rbrace> handle_fault ?t f \<lbrace>\<lambda>_. good\<rbrace>" for f
    by (rule pointwise, elim conjE, rule fault_calm) (use plain in simp_all)
  have first: "\<lbrace>\<lambda>s. s = st\<rbrace> gets cur_thread >>= g \<lbrace>\<lambda>_. good\<rbrace>"
    if "\<lbrace>\<lambda>s. good s \<and> invs s \<and> view s = view st\<rbrace> g ?t \<lbrace>\<lambda>_. good\<rbrace>" for g :: "obj_ref \<Rightarrow> (det_state, unit) nondet_monad"
    apply (rule bind_wp_fwd[where Q'="\<lambda>t s. s = st \<and> t = ?t"], wpsimp)
    apply (rule known(1), simp)
    apply (rule hoare_weaken_pre, rule that)
    by (simp add: st inv)
  have waits: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_recv b \<lbrace>\<lambda>_. good\<rbrace>" for b by (rule domain_receives_calm[OF st(4) inv st(5) plain])
  have answers: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_reply \<lbrace>\<lambda>_. good\<rbrace>"
    by (rule hoare_weaken_pre[OF answer_calm]) (use st inv answer in auto)
  have yield: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_yield \<lbrace>\<lambda>_. good\<rbrace>"
    by (rule hoare_weaken_pre, rule handle_yield_calm) (simp add: st)
  have both: "\<lbrace>\<lambda>s. s = st\<rbrace> do handle_reply; handle_recv True od \<lbrace>\<lambda>_. good\<rbrace>"
  proof -
    have after: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_reply \<lbrace>\<lambda>_ s. good s \<and> invs s \<and> pas_refined (limits aag U C V u) s \<and> untouched st ?t (?t, tcb_cnode_index 3) s\<rbrace>"
    proof (rule validI)
      fix s r s' assume "s = st" and "(r, s') \<in> fst (handle_reply s)"
      then have step: "(r, s') \<in> fst (handle_reply st)" by simp
      have "invs s'" by (rule use_valid[OF step hr_invs]) (use inv st(2) in simp)
      moreover have "pas_refined (limits aag U C V u) s'"
        by (rule use_valid[OF step handle_reply_keeps_limits]) (use st(5) inv answer in simp)
      moreover have "good s'" by (rule use_valid[OF step answers]) simp
      moreover have "untouched st ?t (?t, tcb_cnode_index 3) s'" by (rule use_valid[OF step handle_reply_untouched[OF st(2) answer]]) simp
      ultimately show "good s' \<and> invs s' \<and> pas_refined (limits aag U C V u) s' \<and> untouched st ?t (?t, tcb_cnode_index 3) s'" by blast
    qed
    show ?thesis
    proof (rule bind_wp_fwd, rule after, simp only: K_bind_def, rule pointwise, elim conjE)
      fix s1 assume s1: "good s1" "invs s1" "pas_refined (limits aag U C V u) s1" "untouched st ?t (?t, tcb_cnode_index 3) s1"
      have cur: "cur_thread s1 = ?t" using s1(4) by (simp add: untouched_def)
      have caps: "caps_of_state s1 p = caps_of_state st p" if "p \<noteq> (?t, tcb_cnode_index 3)" for p
        using s1(4) that by (cases p) (simp add: untouched_def)
      have table: "caps_of_state s1 (?t, tcb_cnode_index 0) = caps_of_state st (?t, tcb_cnode_index 0)"
        by (rule caps) (simp add: tcb_cnode_index_def to_bl_1)
      have "plain_thread aag C (cur_thread s1) (view s1)" unfolding plain_own cur
      proof (intro allI impI)
        fix c assume "can_use s1 ?t c"
        then obtain q n b i where q: "caps_of_state s1 (?t, tcb_cnode_index 0) = Some (CNodeCap q n b)" "caps_of_state s1 (q, i) = Some c"
          unfolding can_use_def by blast
        have "\<not> tcb_at q s1" by (rule cnode_not_thread[OF s1(2) q(1)])
        moreover have "tcb_at ?t s1" using tcb_at_invs[OF s1(2)] cur by simp
        ultimately have "(q, i) \<noteq> (?t, tcb_cnode_index 3)" by auto
        then have "can_use st ?t c" using q caps table unfolding can_use_def by metis
        then show "plain_cap aag C c" using plain unfolding plain_own by blast
      qed
      from domain_receives_calm[OF s1(1-3) this] show "\<lbrace>\<lambda>s. s = s1\<rbrace> handle_recv True \<lbrace>\<lambda>_. good\<rbrace>" .
    qed
  qed
  show ?thesis
  proof (cases ev)
    case (SyscallEvent call)
    show ?thesis unfolding SyscallEvent
      by (cases call; simp add: handle_send_def handle_call_def domain_asks_calm)
         ((rule waits answers yield both[unfolded K_bind_def]; simp)+)
  next
    case (UnknownSyscall n)
    then show ?thesis by simp (rule first, wp fault)
  next
    case (UserLevelFault a b)
    then show ?thesis by simp (rule first, wp fault)
  next
    case (VMFaultEvent f)
    let ?P = "\<lambda>s. good s \<and> invs s \<and> view s = view st"
    have "\<lbrace>?P\<rbrace> AARCH64_A.handle_vm_fault ?t f \<lbrace>\<lambda>_. ?P\<rbrace>, \<lbrace>\<lambda>_. ?P\<rbrace>" by (rule Arch.vm_fault_calm)
    then have "\<lbrace>?P\<rbrace> AARCH64_A.handle_vm_fault ?t f \<lbrace>\<lambda>_. good\<rbrace>, \<lbrace>\<lambda>_. ?P\<rbrace>" by (rule hoare_strengthen_postE; simp)
    then have "\<lbrace>?P\<rbrace> AARCH64_A.handle_vm_fault ?t f <catch> handle_fault ?t \<lbrace>\<lambda>_. good\<rbrace>" by (rule catch_wp[OF fault])
    then have "\<lbrace>?P\<rbrace> do AARCH64_A.handle_vm_fault ?t f <catch> handle_fault ?t; return () od \<lbrace>\<lambda>_. good\<rbrace>"
      by (rule bind_wp_fwd) wp
    then show ?thesis unfolding VMFaultEvent by simp (rule first, simp)
  next
    case (HypervisorEvent f)
    have "\<lbrace>\<lambda>s. good s \<and> invs s \<and> view s = view st\<rbrace> AARCH64_A.handle_hypervisor_fault ?t f \<lbrace>\<lambda>_. good\<rbrace>"
      by (rule Arch.hypervisor_fault_calm[OF fault])
    then show ?thesis unfolding HypervisorEvent by simp (rule first, simp)
  qed (use assms in simp)
qed

lemma domain_call_calm:
  assumes "ev \<noteq> event.Interrupt" "(r, s) \<in> fst (call_kernel ev st)"
  shows "good s"
proof (rule call_calm[OF _ assms(2)])
  show "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. good\<rbrace>, \<lbrace>\<lambda>_ s. good s \<and> no_vcpu_active (arch_state s)\<rbrace>"
    by (rule hoare_strengthen_postE[OF domain_event_calm[OF assms(1)]]) auto
qed

end

lemma saved_no_vcpu: "save_registers tc t \<lbrace>\<lambda>s. no_vcpu_active (arch_state s)\<rbrace>"
  unfolding thread_set_def set_object_def by (wpsimp wp: get_object_wp)

text \<open>The whole entry of a domain that gets grants, as in \<open>domain_request\<close>.\<close>

theorem domain_entry_calm:
  assumes step: "(((tc, s), KernelMode, Some ev), g') \<in> untrusted_step aag U" and go: "may_go_on aag U ((tc, s), KernelMode, Some ev)"
    and plan: "on_plan aag U use cn bits mt s" and vcpu: "no_vcpu_active (arch_state s)"
    and x: "ct_running s \<Longrightarrow> x \<in> domain_cnodes use cn bits s \<and> pasObjectAbs aag (cur_thread s) = pasObjectAbs aag x"
    and calm: "calm aag me p m s"
  shows "calm aag me p m (snd (fst g'))"
proof -
  obtain tc' s' m' e' where g: "g' = ((tc', s'), m', e')" by (metis prod.exhaust)
  have ok: "may_run aag U s" using go by simp
  have "(tc', s') \<in> fst (kernel_entry ev tc s)" and mode: "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s"
    using step go unfolding g untrusted_step_def by (auto simp: ADT_A_def global_automaton_def kernel_call_A_def)
  from entry_split[OF this(1)] obtain r1 s1 r where enter: "(r1, s1) \<in> fst (save_registers tc (cur_thread s) s)"
      "(r, s') \<in> fst (call_kernel ev s1)" by blast
  have "calm aag me p m s'"
  proof -
    have c1: "calm aag me p m s1" by (rule use_valid[OF enter(1) saved_calm calm])
    have v1: "no_vcpu_active (arch_state s1)" by (rule use_valid[OF enter(1) saved_no_vcpu]) (rule vcpu)
    show ?thesis
    proof (cases "ev = event.Interrupt")
      case True
      have "\<lbrace>\<lambda>s. s = s1\<rbrace> handle_event ev \<lbrace>\<lambda>_. calm aag me p m\<rbrace>, \<lbrace>\<lambda>_ s. calm aag me p m s \<and> no_vcpu_active (arch_state s)\<rbrace>"
        unfolding True using c1 v1 by simp (rule hoare_weaken_pre[OF interrupt_calm], simp)
      from call_calm[OF this enter(2)] show ?thesis .
    next
      case False
      have run: "ct_running s" using mode False by simp
      note x = x[OF run]
      have u: "pasObjectAbs aag x \<in> U" using plan x unfolding on_plan_def by blast
      note s1 = saved_may_run[OF ok u enter(1)] saved_on_plan[OF plan ok u enter(1)]
      have run1: "may_run aag U s1" "ct_running s1" "cur_thread s1 = cur_thread s" using s1(1) run by auto
      have caps: "caps_of_state s1 = caps_of_state s" using same_view_caps[OF saved_view[OF enter(1)]] by simp
      have x1: "x \<in> domain_cnodes use cn bits s1" "pasObjectAbs aag (cur_thread s1) = pasObjectAbs aag x"
        using x caps run1(3) by (simp_all add: domain_cnodes_def)
      note d = plain_domain[OF x1 run1(1,2) s1(2)]
      have e: "einvs s1" "schact_is_rct s1" using run1(1) by (simp_all add: may_run_def)
      show ?thesis
        by (rule domain_call_calm[OF e(1) active_from_running[OF run1(2)] e(2) c1 may_run_limits[OF run1(1) u] d(2,1) False enter(2)])
    qed
  qed
  then show ?thesis by (simp add: g)
qed

section \<open>What a domain's own program writes\<close>

lemma program_writes:
  assumes step: "(r, s) \<in> fst (do_user_op uop tc st)"
    and no: "\<And>va. AARCH64.ptable_lift (cur_thread st) st va = Some (AARCH64.addrFromPPtr p) \<Longrightarrow> AllowWrite \<notin> AARCH64.ptable_rights (cur_thread st) st va"
  shows "underlying_memory (machine_state s) p = underlying_memory (machine_state st) p"
proof -
  have "\<lbrace>\<lambda>s. s = st\<rbrace> do_user_op uop tc \<lbrace>\<lambda>_ s. underlying_memory (machine_state s) p = underlying_memory (machine_state st) p\<rbrace>"
    unfolding do_user_op_def user_memory_update_def device_memory_update_def do_machine_op_def
    apply (wpsimp simp: simpler_modify_def)
    using no by (auto simp: restrict_map_def split: if_splits option.splits)
  from use_valid[OF step this refl] show ?thesis .
qed

lemma irq_check_still: "check_active_irq \<lbrace>Agentic_Domains.still m\<rbrace>"
  unfolding check_active_irq_def by (wpsimp wp: dmo_wp getActiveIRQ_inv simp: Agentic_Domains.still_def)

lemma outside_kernel:
  assumes step: "(((tc, s), k, e), ((tc', s'), k', e')) \<in> untrusted_step aag U" and k: "k \<noteq> KernelMode"
    and go: "may_go_on aag U ((tc, s), k, e)"
  shows "(\<exists>uop r. (r, s') \<in> fst (do_user_op uop tc s) \<and> ct_running s) \<or> (\<exists>r. (r, s') \<in> fst (check_active_irq s))"
proof -
  obtain uop where st: "(((tc, s), k, e), ((tc', s'), k', e')) \<in> Step (ADT_A uop) ()" using step by (auto simp: untrusted_step_def)
  show ?thesis
  proof (cases k)
    case KernelMode then show ?thesis using k by simp
  next
    case UserMode
    then have run: "ct_running s" "e = None" using go by auto
    with UserMode st consider r where "(r, s') \<in> fst (do_user_op uop tc s)" | r where "(r, s') \<in> fst (check_active_irq s)"
      by (auto simp: ADT_A_def global_automaton_def do_user_op_A_def monad_to_transition_def check_active_irq_A_def)
    then show ?thesis using run(1) by cases blast+
  next
    case IdleMode
    then have "e = None" using go by auto
    with IdleMode st show ?thesis by (auto simp: ADT_A_def global_automaton_def check_active_irq_A_def)
  qed
qed

section \<open>A step in pieces\<close>

text \<open>
  In l4v's machine one step of a program can write to every page that it may write to. \<open>with_new P s s'\<close> is the state \<open>s\<close> in which only
  the addresses in \<open>P\<close> have their new contents, those of \<open>s'\<close>. A program can also get there, so it can write to one page after another
  and end in the same state.
\<close>

definition with_new :: "obj_ref set \<Rightarrow> det_state \<Rightarrow> det_state \<Rightarrow> det_state" where
  "with_new P s s' = s\<lparr>machine_state := machine_state s\<lparr>underlying_memory :=
     (\<lambda>a. if a \<in> P then underlying_memory (machine_state s') a else underlying_memory (machine_state s) a)\<rparr>\<rparr>"

definition reach_to_write :: "det_state \<Rightarrow> machine_word set" where
  "reach_to_write s = {pa. \<exists>va. AARCH64.ptable_lift (cur_thread s) s va = Some pa \<and> AllowWrite \<in> AARCH64.ptable_rights (cur_thread s) s va}"

definition wrote :: "det_state \<Rightarrow> (machine_word \<Rightarrow> 8 word option) \<Rightarrow> (machine_word \<Rightarrow> 8 word option) \<Rightarrow> det_state" where
  "wrote s um ds = s\<lparr>machine_state := machine_state s\<lparr>underlying_memory :=
       (\<lambda>a. case ((um |` reach_to_write s \<circ> AARCH64.addrFromPPtr) |` (- dom (device_state (machine_state s)))) a of
          Some x \<Rightarrow> x | None \<Rightarrow> underlying_memory (machine_state s) a),
     device_state := device_state (machine_state s)
       ++ ((ds |` reach_to_write s \<circ> AARCH64.addrFromPPtr) |` dom (device_state (machine_state s)))\<rparr>\<rparr>"

lemma program_wrote:
  assumes "((e, tc'), s') \<in> fst (do_user_op uop tc s)"
  shows "\<exists>um ds. s' = wrote s um ds"
  using assms
  by (auto simp: do_user_op_def in_monad select_def select_f_def do_machine_op_def user_memory_update_def device_memory_update_def
      simpler_modify_def split_def wrote_def reach_to_write_def)

lemma program_can_write:
  "\<exists>uop. ((e, tc'), wrote s um ds) \<in> fst (do_user_op uop tc s)"
  by (rule exI[of _ "\<lambda>_ _ _ _. ({(e, tc', um, ds)}, False)"])
    (auto simp: do_user_op_def in_monad select_def select_f_def do_machine_op_def user_memory_update_def device_memory_update_def
      simpler_modify_def split_def wrote_def reach_to_write_def)

lemma with_new_same [simp]:
  "kheap (with_new P s s') = kheap s" "arch_state (with_new P s s') = arch_state s" "cur_thread (with_new P s s') = cur_thread s"
  "device_state (machine_state (with_new P s s')) = device_state (machine_state s)"
  "underlying_memory (machine_state (with_new P s s')) a = (if a \<in> P then underlying_memory (machine_state s') a else underlying_memory (machine_state s) a)"
  "ct_running (with_new P s s') = ct_running s" "with_new {} s s' = s"
  by (simp_all add: with_new_def ct_in_state_def)

lemma with_new_reach [simp]: "reach_to_write (with_new P s s') = reach_to_write s"
  unfolding reach_to_write_def AARCH64.ptable_lift_def AARCH64.ptable_rights_def by (simp add: with_new_def)

lemma next_piece:
  assumes "s' = wrote s um ds"
  shows "with_new (P \<union> Q) s s' = wrote (with_new P s s') (um |` {pa. AARCH64.ptrFromPAddr pa \<in> Q}) Map.empty"
    and "s' = wrote (with_new P s s') um ds"
  unfolding assms wrote_def with_new_reach with_new_same
  by (auto simp: with_new_def restrict_map_def fun_eq_iff AARCH64.ptrFromPAddr_def AARCH64.addrFromPPtr_def intro!: abstract_state.equality machine_state.equality split: option.splits if_splits)

text \<open>\<open>pieces\<close>: the program goes on for a moment, and only addresses in one set of \<open>\<P>\<close> change.\<close>

definition only_at :: "obj_ref set \<Rightarrow> det_state global_state \<Rightarrow> det_state global_state \<Rightarrow> bool" where
  "only_at P g g' \<longleftrightarrow> (\<forall>a. a \<notin> P \<longrightarrow> underlying_memory (machine_state (snd (fst g'))) a = underlying_memory (machine_state (snd (fst g))) a)"

theorem program_step_in_pieces:
  assumes step: "(((tc, s), UserMode, None), ((tc', s'), k', e')) \<in> untrusted_step aag U" and run: "ct_running s" and I: "finite I"
  defines "piece \<equiv> \<lambda>g g'. (g, g') \<in> untrusted_step aag U \<and> only_machine (snd (fst g)) (snd (fst g')) \<and> snd g = (UserMode, None)
      \<and> cur_thread (snd (fst g)) = cur_thread s \<and> arch_state (snd (fst g)) = arch_state s \<and> ct_running (snd (fst g))"
  shows "\<exists>h. (\<lambda>g g'. piece g g' \<and> (\<exists>i \<in> I. only_at (ps i) g g'))\<^sup>*\<^sup>* ((tc, s), UserMode, None) h \<and> piece h ((tc', s'), k', e') \<and> only_machine s (snd (fst h))
    \<and> (\<forall>a. underlying_memory (machine_state (snd (fst h))) a
         = (if a \<in> \<Union>(ps ` I) then underlying_memory (machine_state s') a else underlying_memory (machine_state s) a))"
proof -
  obtain uop where st: "(((tc, s), UserMode, None), ((tc', s'), k', e')) \<in> Step (ADT_A uop) ()"
    and u: "pasObjectAbs aag (cur_thread s) \<in> U" using step run by (auto simp: untrusted_step_def)
  consider e where "((e, tc'), s') \<in> fst (do_user_op uop tc s)" "(k', e') = (case e of None \<Rightarrow> (UserMode, None) | Some ev \<Rightarrow> (KernelMode, Some ev))"
    | r where "(r, s') \<in> fst (check_active_irq s)"
    using st by (auto simp: ADT_A_def global_automaton_def do_user_op_A_def monad_to_transition_def check_active_irq_A_def split: option.splits)
  then show ?thesis
  proof cases
    case (1 e)
    obtain um ds where w: "s' = wrote s um ds" using program_wrote[OF 1(1)] by blast
    have move: "(((tc, x), UserMode, None), ((t, y), (case f of None \<Rightarrow> (UserMode, None) | Some ev \<Rightarrow> (KernelMode, Some ev)))) \<in> untrusted_step aag U"
      if y: "y = wrote x um' ds'" and x: "cur_thread x = cur_thread s" "ct_running x" for x y t um' ds' f
    proof -
      obtain uop' where "((f, t), y) \<in> fst (do_user_op uop' tc x)" using program_can_write[of f t x um' ds' tc] unfolding y by blast
      then have "(((tc, x), UserMode, None), ((t, y), (case f of None \<Rightarrow> (UserMode, None) | Some ev \<Rightarrow> (KernelMode, Some ev)))) \<in> Step (ADT_A uop') ()"
        by (auto simp: ADT_A_def global_automaton_def do_user_op_A_def monad_to_transition_def split: option.splits)
      then show ?thesis using u x unfolding untrusted_step_def by auto
    qed
    have only: "only_machine x (wrote x um' ds')" for x um' ds' unfolding only_machine_def wrote_def by blast
    have go: "piece ((tc, with_new P s s'), UserMode, None) ((t, y), (case f of None \<Rightarrow> (UserMode, None) | Some ev \<Rightarrow> (KernelMode, Some ev)))"
      if "y = wrote (with_new P s s') um' ds'" for P y t um' ds' f
      unfolding piece_def using move[OF that] only run unfolding that by simp
    have steps: "(\<lambda>g g'. piece g g' \<and> (\<exists>i \<in> I. only_at (ps i) g g'))\<^sup>*\<^sup>* ((tc, s), UserMode, None) ((tc, with_new (\<Union>(ps ` J)) s s'), UserMode, None)"
      if "J \<subseteq> I" for J
      using finite_subset[OF that I] that
    proof (induction J)
      case (insert i J)
      have new: "with_new (\<Union>(ps ` insert i J)) s s' = wrote (with_new (\<Union>(ps ` J)) s s') (um |` {pa. AARCH64.ptrFromPAddr pa \<in> ps i}) Map.empty"
        using next_piece(1)[OF w, of "\<Union>(ps ` J)" "ps i"] by (simp add: Un_commute)
      have "only_at (ps i) ((tc, with_new (\<Union>(ps ` J)) s s'), UserMode, None) ((tc, with_new (\<Union>(ps ` insert i J)) s s'), UserMode, None)"
        unfolding only_at_def by simp
      then show ?case using insert go[OF new, of tc None] by (auto intro: rtranclp.rtrancl_into_rtrancl)
    qed simp
    let ?h = "((tc, with_new (\<Union>(ps ` I)) s s'), UserMode, None)"
    have last: "piece ?h ((tc', s'), k', e')"
      using go[OF next_piece(2)[OF w], of "\<Union>(ps ` I)" tc' e] unfolding 1(2) .
    have only_mem: "only_machine s (snd (fst ?h))" unfolding only_machine_def with_new_def by auto
    have mem: "\<forall>a. underlying_memory (machine_state (snd (fst ?h))) a
         = (if a \<in> \<Union>(ps ` I) then underlying_memory (machine_state s') a else underlying_memory (machine_state s) a)" by simp
    from steps[OF subset_refl] last only_mem mem show ?thesis by blast
  next
    case 2
    have "only_machine s s'" by (rule use_valid[OF 2 irq_only_machine]) (rule only_machine_refl)
    moreover have "Agentic_Domains.still (underlying_memory (machine_state s)) s'" by (rule use_valid[OF 2 irq_check_still]) (simp add: Agentic_Domains.still_def)
    ultimately show ?thesis
      by (intro exI[of _ "((tc, s), UserMode, None)"]) (use step run in \<open>simp add: piece_def Agentic_Domains.still_def only_machine_refl\<close>)
  qed
qed

context sel4_memory
begin

text \<open>\<open>can_write access x d\<close>: the domain \<open>d\<close> shares the page of \<open>x\<close>, and may write to it.\<close>

definition can_write :: "(32 word \<Rightarrow> 'd \<Rightarrow> 32 word) \<Rightarrow> 32 word \<Rightarrow> 'd \<Rightarrow> bool" where
  "can_write access x d \<longleftrightarrow> (x, d) \<in> shared \<and> access x d AND 2 \<noteq> 0"

lemma no_address_to_write:
  assumes placed: "placed s access" and inv: "invs s" and x: "x \<in> objects" and no: "\<not> can_write access x d"
    and here: "AARCH64.ptable_lift (thread d) s va = Some (AARCH64.addrFromPPtr (page x + ucast (i :: 12 word)))"
  shows "AllowWrite \<notin> AARCH64.ptable_rights (thread d) s va"
proof
  assume w: "AllowWrite \<in> AARCH64.ptable_rights (thread d) s va"
  obtain d2 where d2: "(x, d2) \<in> shared" using x unfolding objects_def by force
  have al: "is_aligned (page x) pageBits" by (rule mem.frame_aligned[OF inv]) (use placed d2 in \<open>auto simp: placed_def\<close>)
  have small: "(ucast i :: 64 word) < 2 ^ pageBits" by (rule order_less_le_trans[OF ucast_less]) (simp_all add: pageBits_def)
  have "AARCH64.addrFromPPtr (page x + ucast i) && ~~ mask pageBits = AARCH64.addrFromPPtr (page x)"
    using page_start[OF al, of "ucast i"] small by (simp add: addrFromPPtr_def less_mask_eq algebra_simps)
  then have at: "\<exists>p. AARCH64.ptable_lift (thread d) s va = Some p \<and> p && ~~ mask pageBits = AARCH64.addrFromPPtr (page x)
      \<and> AARCH64.ptable_rights (thread d) s va = AARCH64.ptable_rights (thread d) s va" using here by simp
  show False
  proof (cases "(x, d) \<in> shared")
    case True
    then have "AARCH64.ptable_rights (thread d) s va = page_access (access x d)" using program_access[OF placed True inv] at by blast
    then show False using w no True unfolding can_write_def page_access_def by (auto split: if_splits)
  next
    case False
    have "space_held s d" using placed unfolding placed_def by blast
    then obtain pt tcb y where t: "kheap s (thread d) = Some (TCB tcb)" "tcb_vtable tcb = ArchObjectCap (PageTableCap pt VSRootPT_T (Some (number d, y)))"
        "roots s (number d) = Some pt" unfolding space_held_def by blast
    have "reaches (space_shows s (number d) va) (page x) va (AARCH64.ptable_rights (thread d) s va)"
      using at unfolding thread_view[OF inv t] reaches_def by (cases "leads (space_shows s (number d) va) va") auto
    moreover have "x \<in> fst ` shared" using x unfolding objects_def .
    ultimately show False using placed False unfolding placed_def unshared_def by blast
  qed
qed

text \<open>
  One step while the domain \<open>d\<close> has the processor. If a shared page changes, then the domain's own program wrote to it, with
  the right to write there. The kernel writes to no such page.
\<close>

theorem domain_step_pages:
  assumes step: "(g, g') \<in> untrusted_step aag U" and here: "pages_in_place g access" and hid: "hidden (snd (fst g))"
    and vcpu: "no_vcpu_active (arch_state (snd (fst g)))" and d: "ct_running (snd (fst g)) \<Longrightarrow> cur_thread (snd (fst g)) = thread d"
  shows "hidden (snd (fst g'))"
    and "\<And>x. x \<in> objects \<Longrightarrow> page_bytes (snd (fst g')) x \<noteq> page_bytes (snd (fst g)) x
      \<Longrightarrow> can_write access x d \<and> ct_running (snd (fst g)) \<and> only_machine (snd (fst g)) (snd (fst g')) \<and> snd g = (UserMode, None)"
proof -
  let ?me = "pasObjectAbs aag mt"
  obtain tc s k e tc' s' k' e' where g: "g = ((tc, s), k, e)" "g' = ((tc', s'), k', e')" by (metis prod.exhaust)
  have go: "may_go_on aag U ((tc, s), k, e)" and plan: "on_plan aag U use cn bits mt s" and placed: "placed s access"
    using here unfolding pages_in_place_def g by simp_all
  have inv: "invs s" using go by (simp add: may_run_def)
  have calm: "calm aag ?me (page x + ucast i) (page_bytes s x i) s" if "x \<in> objects" for x i
    using hid that unfolding hidden_def calm_parts g by (simp add: page_bytes_def)
  have "hidden s' \<and> (\<forall>x \<in> objects. page_bytes s' x \<noteq> page_bytes s x \<longrightarrow> can_write access x d \<and> ct_running s \<and> only_machine s s' \<and> (k, e) = (UserMode, None))"
  proof (cases "k = KernelMode")
    case True
    obtain ev where ev: "e = Some ev" using go True by auto
    have held: "space_held s d" using placed unfolding placed_def by blast
    obtain q where q: "q \<in> domain_cnodes use cn bits s" "pasObjectAbs aag (thread d) = pasObjectAbs aag q"
      using held unfolding space_held_def by auto
    have all: "calm aag ?me p m s'" if "calm aag ?me p m s" for p m
      using domain_entry_calm[OF step[unfolded g True ev] go[unfolded True ev] plan _ _ that, of q] vcpu d q by (simp add: g)
    show ?thesis unfolding hidden_def using all[OF calm] by (simp add: calm_parts page_bytes_def fun_eq_iff)
  next
    case False
    have m: "only_machine s s'" and w: "\<forall>x \<in> objects. page_bytes s' x \<noteq> page_bytes s x \<longrightarrow> can_write access x d \<and> ct_running s"
    proof -
      from outside_kernel[OF step[unfolded g] False go] have "only_machine s s' \<and> (\<forall>x \<in> objects. page_bytes s' x \<noteq> page_bytes s x \<longrightarrow> can_write access x d \<and> ct_running s)"
      proof (elim disjE exE conjE)
        fix uop r assume c: "(r, s') \<in> fst (do_user_op uop tc s)" "ct_running s"
        have "only_machine s s'" by (rule use_valid[OF c(1) program_only_machine]) (rule only_machine_refl)
        moreover have "page_bytes s' x = page_bytes s x" if "x \<in> objects" "\<not> can_write access x d" for x
          unfolding page_bytes_def
          by (rule ext, rule program_writes[OF c(1)]) (use no_address_to_write[OF placed inv that] d c(2) in \<open>simp add: g\<close>)
        ultimately show ?thesis using c(2) by blast
      next
        fix r assume c: "(r, s') \<in> fst (check_active_irq s)"
        have "only_machine s s'" by (rule use_valid[OF c irq_only_machine]) (rule only_machine_refl)
        moreover have "Agentic_Domains.still (underlying_memory (machine_state s)) s'" by (rule use_valid[OF c irq_check_still]) (simp add: Agentic_Domains.still_def)
        ultimately show ?thesis by (simp add: Agentic_Domains.still_def page_bytes_def)
      qed
      then show "only_machine s s'" "\<forall>x \<in> objects. page_bytes s' x \<noteq> page_bytes s x \<longrightarrow> can_write access x d \<and> ct_running s" by blast+
    qed
    then have h: "kheap s' = kheap s" unfolding only_machine_def by auto
    then have "auth_ipc_buffers s' = auth_ipc_buffers s" by (simp add: buffer_of_thread get_tcb_def fun_eq_iff)
    then have "hidden s'" using hid h unfolding hidden_def own_mappings_def g by simp
    moreover have "(k, e) = (UserMode, None)" if "ct_running s"
      using go False that by (cases k) (auto simp: ct_in_state_def st_tcb_at_def obj_at_def)
    ultimately show ?thesis using w m by blast
  qed
  then show "hidden (snd (fst g'))"
    and "\<And>x. x \<in> objects \<Longrightarrow> page_bytes (snd (fst g')) x \<noteq> page_bytes (snd (fst g)) x
      \<Longrightarrow> can_write access x d \<and> ct_running (snd (fst g)) \<and> only_machine (snd (fst g)) (snd (fst g')) \<and> snd g = (UserMode, None)" by (simp_all add: g)
qed

end

section \<open>What one step of a domain changes, all in all\<close>

context sel4_memory
begin

text \<open>\<open>shows_all\<close>: the state shows all that the core knows of tools, messages and memory.\<close>

definition shows_all :: "('d \<Rightarrow> string) \<Rightarrow> ((register \<Rightarrow> machine_word) \<Rightarrow> string) \<Rightarrow> 'd sel4_mem \<Rightarrow> 32 word shown \<Rightarrow> bool" where
  "shows_all named said = (\<lambda>((g, middle), held) k. shows_messages named said (g, middle) k
     \<and> held_as held (s_grants k) \<and> pages_in_place g (full_access (s_access k) held) \<and> shows_contents ((g, middle), held) (s_contents k))"

text \<open>
  \<open>buffers_by_grant k d\<close>: the domain \<open>d\<close> may write to a buffer only while it has a grant of it with that right. The core
  keeps this, since it maps a buffer with the rights of the live grants.
\<close>

definition buffers_by_grant :: "32 word shown \<Rightarrow> 'd \<Rightarrow> bool" where
  "buffers_by_grant k d \<longleftrightarrow> (\<forall>x. (x, d) \<in> shared \<and> x \<notin> stores \<and> s_access k x (num d) AND 2 \<noteq> 0
     \<longrightarrow> (\<exists>sl r b. (d, sl) \<in> keys \<and> s_grants k (num d) sl = Some (x, r, b) \<and> r AND 2 \<noteq> 0))"

text \<open>\<open>one_page g g'\<close>: at most one shared page changes. An action in the C proof changes at most one.\<close>

definition one_page :: "det_state global_state \<Rightarrow> det_state global_state \<Rightarrow> bool" where
  "one_page g g' \<longleftrightarrow> (\<exists>x. \<forall>y \<in> objects. y \<noteq> x \<longrightarrow> page_bytes (snd (fst g')) y = page_bytes (snd (fst g)) y)"

lemma write_by_grant:
  assumes held: "held_as held (s_grants k)" and buffers: "buffers_by_grant k d" and w: "can_write (full_access (s_access k) held) x d"
  obtains sl r b where "(d, sl) \<in> keys" "s_grants k (num d) sl = Some (x, r, b)" "r AND 2 \<noteq> 0"
proof (cases "x \<in> stores")
  case True
  then obtain sl r where h: "held (d, sl) = Some (x, r)" "r AND 2 \<noteq> 0"
    using w unfolding can_write_def full_access_def store_rights_def by (auto split: if_splits)
  then obtain r' b where g: "s_grants k (num d) sl = Some (x, r', b)" "r = r' AND 3"
    using held unfolding held_as_def by (auto split: option.splits if_splits)
  then have "(d, sl) \<in> keys" using held True unfolding held_as_def keys_def by blast
  moreover have "r' AND 2 \<noteq> 0" using h(2) unfolding g(2) by (auto simp: word_bw_assocs)
  ultimately show ?thesis using g(1) that by blast
next
  case False
  then show ?thesis using w buffers that unfolding can_write_def full_access_def buffers_by_grant_def by auto
qed

theorem domain_step_changes:
  assumes one: "inj_on ep tools" and step: "(g, g') \<in> untrusted_step aag U" and vcpu: "no_vcpu_active (arch_state (snd (fst g)))"
    and d: "ct_running (snd (fst g)) \<Longrightarrow> cur_thread (snd (fst g)) = thread d" and dist: "inj thread"
    and shown: "shows_all named said ((g, middle), held) k" and buffers: "buffers_by_grant k d" and page: "one_page g g'"
  shows "\<exists>k'. shows_all named said ((g', middle), held) k' \<and> domain_changes (sel4_rules (\<lambda>x. x \<in> objects)) (num d) (named d) k k'"
proof -
  let ?s = "snd (fst g)" and ?s' = "snd (fst g')" and ?R = "sel4_rules (\<lambda>x. x \<in> objects)"
  have msgs: "shows_messages named said (g, middle) k" and held: "held_as held (s_grants k)"
    and here: "pages_in_place g (full_access (s_access k) held)" and hid: "hidden ?s"
    and seen: "\<forall>x \<in> objects. s_contents k x = as_text (page_bytes ?s x)"
    using shown unfolding shows_all_def shows_contents_def by auto
  note pages = domain_step_pages[OF step here hid vcpu, of d, OF d]
  have here': "pages_in_place g' (full_access (s_access k) held)"
    by (rule still_access[OF _ here]) (use step in blast)
  from domain_changes_follow[OF one step vcpu msgs, of "\<lambda>x. x \<in> objects"] obtain k1 where k1: "shows_messages named said (g', middle) k1"
    and how: "k1 = k \<or> (\<exists>d. ct_running ?s \<and> cur_thread ?s = thread d \<and> domain_changes ?R (num d) (named d) k k1)" by blast
  have ch: "domain_changes ?R (num d) (named d) k k1" using how d dist by (auto intro: domain_nothing dest: injD)
  show ?thesis
  proof (cases "\<forall>x \<in> objects. page_bytes ?s' x = page_bytes ?s x")
    case True
    let ?k = "k1\<lparr>s_contents := s_contents k\<rparr>"
    have grants: "s_grants ?k = s_grants k" "s_access ?k = s_access k" using ch by (cases, simp_all)+
    from ch have "domain_changes ?R (num d) (named d) k ?k"
    proof cases
      case (domain_sends sl x r b t)
      from Agentic_Kernel_View.domain_sends[OF this(2-6)] show ?thesis unfolding domain_sends(1) by simp
    next
      case (domain_calls sl x r b t)
      from Agentic_Kernel_View.domain_calls[OF this(2-6)] show ?thesis unfolding domain_calls(1) by simp
    qed (simp_all add: domain_nothing)
    moreover have "shows_messages named said (g', middle) ?k" using k1 unfolding shows_messages_def by simp
    moreover have "shows_contents ((g', middle), held) (s_contents ?k)" using pages(1) seen True unfolding shows_contents_def by simp
    ultimately show ?thesis using held here' unfolding shows_all_def by (intro exI[of _ ?k]) (simp add: grants)
  next
    case False
    then obtain x where x: "x \<in> objects" "page_bytes ?s' x \<noteq> page_bytes ?s x" by blast
    from pages(2)[OF _ this] have w: "can_write (full_access (s_access k) held) x d" and m: "only_machine ?s ?s'" by blast+
    have same: "page_bytes ?s' y = page_bytes ?s y" if "y \<in> objects" "y \<noteq> x" for y
      using page x that unfolding one_page_def by metis
    obtain sl r b where g: "(d, sl) \<in> keys" "s_grants k (num d) sl = Some (x, r, b)" "r AND 2 \<noteq> 0"
      using write_by_grant[OF held buffers w] by blast
    let ?k = "k\<lparr>s_contents := (s_contents k)(x := as_text (page_bytes ?s' x))\<rparr>"
    have "domain_changes ?R (num d) (named d) k ?k"
      by (rule domain_writes[OF g(2)]) (use g(1,3) x(1) in \<open>simp_all add: sel4_rules_def keys_def word_le_nat_alt\<close>)
    moreover have "tool_grants k1 = tool_grants k" using ch by cases (simp_all add: )
    then have "shows_messages named said (g', middle) ?k"
      using k1 msgs machine_queued[OF m] unfolding shows_messages_def messages_shown_def by simp
    moreover have "shows_contents ((g', middle), held) (s_contents ?k)"
      using pages(1) seen same unfolding shows_contents_def by simp
    ultimately show ?thesis using held here' unfolding shows_all_def by (intro exI[of _ ?k]) simp
  qed
qed

end

context sel4_memory
begin

lemma domain_changes_same:
  assumes "domain_changes R n name k k'"
  shows "s_grants k' = s_grants k" "s_access k' = s_access k" "s_running k' = s_running k"
  using assms by (cases, simp_all)+

text \<open>
  \<open>domain_steps D\<close>: the steps with one of the domains in \<open>D\<close> on the processor, or with no thread that can run. That no virtual
  processor is active is an assumption about each step. \<open>small_steps D\<close> are those that change at most one shared page.
\<close>

definition domain_steps :: "'d set \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "domain_steps D = {(g, g') \<in> untrusted_step aag U. no_vcpu_active (arch_state (snd (fst g)))
     \<and> (\<exists>d \<in> D. ct_running (snd (fst g)) \<longrightarrow> cur_thread (snd (fst g)) = thread d)}"

definition small_steps :: "'d set \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "small_steps D = {(g, g') \<in> domain_steps D. one_page g g'}"

lemma pages_apart:
  assumes "placed s access" "invs s" "x \<in> objects" "y \<in> objects" "page x + ucast (i :: 12 word) = page y + ucast (j :: 12 word)"
  shows "x = y"
proof -
  have start: "(page z + ucast k) && ~~ mask pageBits = page z" if z: "z \<in> objects" for z and k :: "12 word"
  proof -
    obtain d where d: "(z, d) \<in> shared" using z unfolding objects_def by force
    have "is_aligned (page z) pageBits" by (rule mem.frame_aligned[OF assms(2)]) (use assms(1) d in \<open>auto simp: placed_def\<close>)
    moreover have "(ucast k :: 64 word) < 2 ^ pageBits" by (rule order_less_le_trans[OF ucast_less]) (simp_all add: pageBits_def)
    ultimately show ?thesis by (rule is_aligned_add_helper[THEN conjunct2])
  qed
  have "page x = page y" using start[OF assms(3), of i] start[OF assms(4), of j] assms(5) by metis
  then show ?thesis using assms(3,4) own_page unfolding objects_def by force
qed

text \<open>
  A program that writes to several shared pages in one step could also have written to one after the other. So a step of a domain is a run
  of small steps, and to look at one page at a time leaves out nothing that a program can do.
\<close>

theorem domain_step_in_pieces:
  assumes step: "(g, g') \<in> domain_steps D" and here: "pages_in_place g access" and hid: "hidden (snd (fst g))"
  shows "(g, g') \<in> (small_steps D)\<^sup>*"
proof (cases "one_page g g'")
  case True
  then show ?thesis using step unfolding small_steps_def by blast
next
  case False
  obtain d where s: "(g, g') \<in> untrusted_step aag U" "no_vcpu_active (arch_state (snd (fst g)))" and d: "d \<in> D"
    and cur: "ct_running (snd (fst g)) \<Longrightarrow> cur_thread (snd (fst g)) = thread d" using step unfolding domain_steps_def by blast
  obtain x where "x \<in> objects" "page_bytes (snd (fst g')) x \<noteq> page_bytes (snd (fst g)) x" using False unfolding one_page_def by blast
  from domain_step_pages(2)[OF s(1) here hid s(2) cur this] have run: "ct_running (snd (fst g))" and mode: "snd g = (UserMode, None)" by blast+
  obtain tc st where g: "g = ((tc, st), UserMode, None)" using mode by (cases g) auto
  obtain tc' st' k' e' where g': "g' = ((tc', st'), k', e')" by (metis prod.exhaust)
  have ok: "placed st access" "invs st" using here unfolding pages_in_place_def g by (simp_all add: may_run_def)
  let ?ps = "\<lambda>x. range (\<lambda>i :: 12 word. page x + ucast i)"
  have one: "one_page h h'" if "only_at (?ps x) h h'" "x \<in> objects" for x h h'
  proof -
    have "page y + ucast i \<notin> ?ps x" if "y \<in> objects" "y \<noteq> x" for y and i :: "12 word"
      using pages_apart[OF ok that(1) \<open>x \<in> objects\<close>] that(2) by blast
    then show ?thesis unfolding one_page_def using that(1) unfolding only_at_def page_bytes_def by (intro exI[of _ x]) blast
  qed
  have small: "(h, h') \<in> small_steps D" if "(h, h') \<in> untrusted_step aag U" "cur_thread (snd (fst h)) = cur_thread st" "arch_state (snd (fst h)) = arch_state st" "one_page h h'" for h h'
    using that s(2) cur run d unfolding small_steps_def domain_steps_def g by auto
  have fin: "finite objects" by simp
  from program_step_in_pieces[OF s(1)[unfolded g g'] _ fin, of ?ps] run obtain h where
    first: "(\<lambda>g g'. ((g, g') \<in> untrusted_step aag U \<and> only_machine (snd (fst g)) (snd (fst g')) \<and> snd g = (UserMode, None)
      \<and> cur_thread (snd (fst g)) = cur_thread st \<and> arch_state (snd (fst g)) = arch_state st \<and> ct_running (snd (fst g)))
      \<and> (\<exists>i \<in> objects. only_at (?ps i) g g'))\<^sup>*\<^sup>* g h"
    and last: "(h, g') \<in> untrusted_step aag U" "cur_thread (snd (fst h)) = cur_thread st" "arch_state (snd (fst h)) = arch_state st"
    and same: "\<forall>a. underlying_memory (machine_state (snd (fst h))) a
      = (if a \<in> \<Union>(?ps ` objects) then underlying_memory (machine_state st') a else underlying_memory (machine_state st) a)"
    unfolding g g' by auto
  from first have "(g, h) \<in> (small_steps D)\<^sup>*"
  proof (induction rule: rtranclp_induct)
    case (step y z)
    then have "(y, z) \<in> small_steps D" using small one by blast
    then show ?case using step.IH by (rule rtrancl_into_rtrancl[rotated])
  qed simp
  moreover have "one_page h g'" unfolding one_page_def g' page_bytes_def using same by (auto simp: fun_eq_iff)
  ultimately show ?thesis using small[OF last] by (blast intro: rtrancl_into_rtrancl)
qed

lemma small_run_changes:
  assumes one: "inj_on ep tools" and dist: "inj thread" and run: "(g, g') \<in> (small_steps D)\<^sup>*"
    and shown: "shows_all named said ((g, middle), held) k" and buffers: "\<forall>d \<in> D. buffers_by_grant k d"
  shows "\<exists>k'. shows_all named said ((g', middle), held) k'
     \<and> (\<lambda>k k'. \<exists>d \<in> D. domain_changes (sel4_rules (\<lambda>x. x \<in> objects)) (num d) (named d) k k')\<^sup>*\<^sup>* k k'"
proof -
  let ?to = "\<lambda>k k'. \<exists>d \<in> D. domain_changes (sel4_rules (\<lambda>x. x \<in> objects)) (num d) (named d) k k'"
  from run have "\<exists>k'. shows_all named said ((g', middle), held) k' \<and> ?to\<^sup>*\<^sup>* k k' \<and> (\<forall>d \<in> D. buffers_by_grant k' d)"
  proof (induction rule: rtrancl_induct)
    case (step h h')
    then obtain k1 where k1: "shows_all named said ((h, middle), held) k1" "?to\<^sup>*\<^sup>* k k1" "\<forall>d \<in> D. buffers_by_grant k1 d" by blast
    obtain d where s: "(h, h') \<in> untrusted_step aag U" "no_vcpu_active (arch_state (snd (fst h)))" "one_page h h'" and d: "d \<in> D"
      and cur: "ct_running (snd (fst h)) \<Longrightarrow> cur_thread (snd (fst h)) = thread d"
      using step.hyps(2) unfolding small_steps_def domain_steps_def by blast
    obtain k2 where k2: "shows_all named said ((h', middle), held) k2" "domain_changes (sel4_rules (\<lambda>x. x \<in> objects)) (num d) (named d) k1 k2"
      using domain_step_changes[OF one s(1,2) cur dist k1(1) bspec[OF k1(3) d] s(3)] by blast
    have "?to\<^sup>*\<^sup>* k k2" using k1(2) k2(2) d by (blast intro: rtranclp.rtrancl_into_rtrancl)
    moreover have "\<forall>d \<in> D. buffers_by_grant k2 d" using k1(3) unfolding buffers_by_grant_def domain_changes_same[OF k2(2)] by blast
    ultimately show ?case using k2(1) by blast
  qed (use shown buffers in blast)
  then show ?thesis by blast
qed

corollary domain_run_changes:
  assumes one: "inj_on ep tools" and dist: "inj thread" and run: "(g, g') \<in> (domain_steps D)\<^sup>*"
    and shown: "shows_all named said ((g, middle), held) k" and buffers: "\<forall>d \<in> D. buffers_by_grant k d"
  shows "\<exists>k'. shows_all named said ((g', middle), held) k'
     \<and> (\<lambda>k k'. \<exists>d \<in> D. domain_changes (sel4_rules (\<lambda>x. x \<in> objects)) (num d) (named d) k k')\<^sup>*\<^sup>* k k'"
proof -
  have "(g, g') \<in> (small_steps D)\<^sup>*" using run
  proof (induction rule: rtrancl_induct)
    case (step h h')
    obtain k1 where "shows_all named said ((h, middle), held) k1" using small_run_changes[OF one dist step.IH shown buffers] by blast
    then have "pages_in_place h (full_access (s_access k1) held)" "hidden (snd (fst h))" unfolding shows_all_def shows_contents_def by simp_all
    from domain_step_in_pieces[OF step.hyps(2) this] show ?case using step.IH by simp
  qed simp
  from small_run_changes[OF one dist this shown buffers] show ?thesis .
qed

text \<open>
  For the last condition of the joined theorem. An event of a domain is a change of what the core knows, from \<open>k\<close> to \<open>k'\<close>.
  \<open>domains_do\<close> gives the steps in which a domain makes that change. With \<open>domains_do_all\<close>, every small step of a domain is one of them.
\<close>

definition domains_do :: "'d set \<Rightarrow> ('d \<Rightarrow> string) \<Rightarrow> ((register \<Rightarrow> machine_word) \<Rightarrow> string) \<Rightarrow> 32 word shown \<times> 32 word shown
    \<Rightarrow> ('d sel4_mem \<times> 'd sel4_mem) set" where
  "domains_do D named said = (\<lambda>(k, k'). {(((g, middle), held), ((g', middle'), held')). middle' = middle \<and> held' = held
     \<and> (g, g') \<in> small_steps D \<and> shows_all named said ((g', middle), held) k'
     \<and> (\<exists>d \<in> D. domain_changes (sel4_rules (\<lambda>x. x \<in> objects)) (num d) (named d) k k')})"

theorem domains_do_all:
  assumes "inj_on ep tools" "inj thread" "(g, g') \<in> small_steps D" "shows_all named said ((g, middle), held) k" "\<forall>d \<in> D. buffers_by_grant k d"
  shows "\<exists>k'. (((g, middle), held), ((g', middle), held)) \<in> domains_do D named said (k, k')"
proof -
  obtain d where s: "(g, g') \<in> untrusted_step aag U" "no_vcpu_active (arch_state (snd (fst g)))" "one_page g g'" and d: "d \<in> D"
    and cur: "ct_running (snd (fst g)) \<Longrightarrow> cur_thread (snd (fst g)) = thread d"
    using assms(3) unfolding small_steps_def domain_steps_def by blast
  from domain_step_changes[OF assms(1) s(1,2) cur assms(2,4) bspec[OF assms(5) d] s(3)] show ?thesis
    unfolding domains_do_def using assms(3) d by auto
qed

lemma domains_do_shows:
  "(((g, middle), held), ((g', middle'), held')) \<in> domains_do D named said (k, k') \<Longrightarrow> shows_all named said ((g', middle'), held') k'"
  unfolding domains_do_def by auto

end

section \<open>An example\<close>

context Arch
begin

text \<open>
  The agent of the example is about to run, with an empty buffer that it has no access to. All that the theorems above assume of
  a state holds, and the agent can take a step.
\<close>

theorem programs_witness:
  fixes tc :: user_context and said :: "(register \<Rightarrow> machine_word) \<Rightarrow> string" and name :: string
  defines "g \<equiv> ((tc, agent_at_work), UserMode, None)"
    and "k \<equiv> \<lparr>s_running = \<lambda>_. True, s_grants = \<lambda>_ _. None, s_access = \<lambda>_ _. 0, s_contents = \<lambda>_. '''', s_queue = \<lambda>_. [],
      s_inflight = \<lambda>_. []\<rparr> :: 32 word shown"
    and "wording \<equiv> \<lambda>f :: 12 word \<Rightarrow> 8 word. if f = (\<lambda>_. 0) then '''' else ''written''"
  shows "sel4_memory.shows_all example {Agent} example_use monitor_cnode 4 monitor_thread (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode)
      (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) (\<lambda>_. tool_endpoint) {0} 1 (\<lambda>_. 1) (\<lambda>_. 3) (\<lambda>_. agent_thread)
      (\<lambda>_. 1) (\<lambda>_. 9) (\<lambda>_. Agent) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) (\<lambda>_. False) {(2, ())}
      {1} wording (\<lambda>_. name) said ((g, Map.empty), Map.empty) k"
    and "sel4_memory.buffers_by_grant 1 (\<lambda>_ :: unit. 1) {(2, ())} {1} k ()"
    and "\<exists>g'. (g, g') \<in> sel4_memory.small_steps example {Agent} (\<lambda>_ :: unit. agent_thread) (\<lambda>_. tool_page) {(2, ())} {()}"
    and "inj_on (\<lambda>_ :: 32 word. tool_endpoint) {0}" and "inj (\<lambda>_ :: unit. agent_thread)"
proof -
  let ?c = "Suspend 3"
  have listed: "listed example_use ?c" by (rule example_calls)
  have planned: "sel4_memory example {Agent} example_use (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode) (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) {0} 1
      (\<lambda>_. 1) (\<lambda>_. 3) (\<lambda>_. agent_thread) (\<lambda>_. 1) (\<lambda>_. 9) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) {(2, ())}
      {1} wording" unfolding wording_def by (rule sel4_memory_witness(1))
  interpret ex: sel4_memory example "{Agent}" example_use monitor_cnode 4 monitor_thread "\<lambda>_ :: unit. 4" "\<lambda>_. agent_cnode"
    "\<lambda>_. 1" "\<lambda>_. 2" "\<lambda>_. 6" "\<lambda>_. tool_endpoint" "{0}" 1 "\<lambda>_. 1" "\<lambda>_. 3" "\<lambda>_. agent_thread"
    "\<lambda>_. 1" "\<lambda>_. 9" "\<lambda>_. Agent" "\<lambda>_ _. 8" "\<lambda>_ _. 0x40000000" "\<lambda>_. tool_page" "\<lambda>_. False" "{(2, ())}"
    "{1}" wording "\<lambda>_ :: unit. UNIV" "\<lambda>_. {}" "\<lambda>_ _ _. True" "\<lambda>_ (_ :: unit). True"
    by (rule planned)
  have start: "may_go_on example {Agent} g" "on_plan example {Agent} example_use monitor_cnode 4 monitor_thread agent_at_work"
    using domains_witness[of tc] unfolding g_def by blast+
  have "AARCH64_A.arm_asid_table (arch_state (monitor_at_work ?c)) = AARCH64_A.arm_asid_table (arch_state agent_at_work)" by simp
  note same = parts_tables[OF same_parts this]
  have "ex.placed (monitor_at_work ?c) (\<lambda>_ _. 0)" using example_pages(2)[OF listed, of 2] unfolding ex.pages_in_place_def by simp
  moreover have shows_same: "space_shows (monitor_at_work ?c) = space_shows agent_at_work" and roots_same: "roots (monitor_at_work ?c) = roots agent_at_work"
    by (simp_all only: same)
  note roots_at = fun_cong[OF roots_same]
  moreover have nodes: "domain_cnodes example_use monitor_cnode 4 (monitor_at_work ?c) = domain_cnodes example_use monitor_cnode 4 agent_at_work"
    by (simp add: domain_cnodes_def)
  moreover have heap: "kheap (monitor_at_work ?c) agent_thread = kheap agent_at_work agent_thread" by (simp add: monitor_running_def)
  ultimately have "ex.placed agent_at_work (\<lambda>_ _. 0)"
    unfolding ex.placed_def ex.space_held_def ex.frame_held_def ex.unshared_def roots_at shows_same[unfolded roots_at] nodes heap same_caps by blast
  then have pages: "ex.pages_in_place g (\<lambda>_ _. 0)" using start unfolding ex.pages_in_place_def by (simp add: g_def)
  have "tool_page + ucast i \<notin> auth_ipc_buffers agent_at_work t" for i :: "12 word" and t
    using example_out_of_reach[OF example_page_apart[of i]] unfolding example_buffers out_of_reach_def by blast
  moreover have "own_mappings example Monitor agent_at_work" by (rule example_home)
  ultimately have hid: "ex.hidden agent_at_work" unfolding ex.hidden_def by simp
  have bytes: "ex.page_bytes agent_at_work x = (\<lambda>_. 0)" for x
    unfolding ex.page_bytes_def by (simp add: agent_at_work_def init_A_st_def init_machine_state_def init_underlying_memory_def)
  have "ex.full_access (\<lambda>_ _. 0) Map.empty = (\<lambda>_ _. 0)" by (simp add: ex.full_access_def ex.store_rights_def fun_eq_iff)
  then show "ex.shows_all (\<lambda>_. name) said ((g, Map.empty), Map.empty) k"
    unfolding ex.shows_all_def ex.shows_contents_def using domain_changes_witness(1)[of name said tc] pages hid bytes
    by (simp add: g_def k_def wording_def ex.held_as_def)
  show "ex.buffers_by_grant k ()" by (simp add: ex.buffers_by_grant_def k_def)
  show "inj_on (\<lambda>_ :: 32 word. tool_endpoint) {0}" "inj (\<lambda>_ :: unit. agent_thread)" by (simp_all add: inj_on_def)
  have "\<exists>g'. (g, g') \<in> untrusted_step example {Agent}"
  proof -
    define uop :: user_transition where "uop = (\<lambda>_ _ _ _. ({(None, tc, Map.empty, Map.empty)}, False))"
    obtain s' where "((None, tc), s') \<in> fst (do_user_op uop tc agent_at_work)"
      unfolding do_user_op_def uop_def by (auto simp: in_monad select_def select_f_def do_machine_op_def user_memory_update_def device_memory_update_def simpler_modify_def split_def)
    then have "(g, ((tc, s'), UserMode, None)) \<in> Step (ADT_A uop) ()"
      using start(1) unfolding g_def by (auto simp: ADT_A_def global_automaton_def do_user_op_A_def monad_to_transition_def)
    moreover have "pasObjectAbs example (cur_thread agent_at_work) = Agent" by simp
    ultimately have "(g, ((tc, s'), UserMode, None)) \<in> untrusted_step example {Agent}" unfolding untrusted_step_def g_def by auto
    then show ?thesis by blast
  qed
  moreover have "ex.one_page g g'" for g' unfolding ex.one_page_def ex.objects_def by auto
  moreover have "no_vcpu_active (arch_state (snd (fst g)))" unfolding g_def by (rule domain_changes_witness(3))
  ultimately show "\<exists>g'. (g, g') \<in> ex.small_steps {()}" unfolding ex.small_steps_def ex.domain_steps_def by (auto simp: g_def)
qed

end

end
