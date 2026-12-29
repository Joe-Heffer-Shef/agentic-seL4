(*
 * What a domain can read and write after the monitor maps, unmaps or wipes a page.
 *
 * THM-17 assumes what the platform's functions for memory do (plat_do_map, plat_do_unmap and
 * plat_do_wipe in proofs/refinement/Agentic_C_Plat.thy). This theory proves from seL4's abstract
 * specification that a domain has exactly the access asked for, and keeps it until the monitor's
 * next call to map or unmap, whatever the other parties do. For issue 120.
 *)

theory Agentic_Memory
  imports Agentic_Page_Calls
begin

lemma channel_finalised_frozen:
  "channel_cap cap \<Longrightarrow> \<lbrace>frozen F T\<rbrace> finalise_cap cap final \<lbrace>\<lambda>rv s. rv = (NullCap, NullCap) \<and> frozen F T s\<rbrace>"
  by (cases cap; cases final; simp add: liftM_def; wpsimp)

lemma channel_slot_finalised_frozen:
  "\<lbrace>\<lambda>s. frozen F T s \<and> cte_wp_at channel_cap slot s\<rbrace> rec_del (FinaliseSlotCall slot exposed)
   \<lbrace>\<lambda>rv s. rv = (True, NullCap) \<and> frozen F T s\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
  apply (subst rec_del.simps[abs_def])
  apply (rule bindE_wp_fwd[where Q'="\<lambda>cap s. channel_cap cap \<and> frozen F T s"])
   apply (wp without_preemption_wp get_cap_wp)
   apply (clarsimp simp: cte_wp_at_caps_of_state)
  apply (rename_tac cap)
  apply (case_tac "\<not> channel_cap cap", simp)
  apply (case_tac "cap = NullCap")
   apply (simp, wp, simp)
  apply (simp split del: if_split)
  apply (rule bindE_wp_fwd[where Q'="\<lambda>_. frozen F T"])
   apply (wp without_preemption_wp)
  apply (rule bindE_wp_fwd[where Q'="\<lambda>rv s. rv = (NullCap, NullCap) \<and> frozen F T s"])
   apply (simp only: liftE_validE)
   apply (rule channel_finalised_frozen, assumption)
  apply (case_tac "rv \<noteq> (NullCap, NullCap)", simp)
  apply (simp add: cap_removeable_def)
  apply (wp, simp)
  done

lemma delete_frozen:
  "\<lbrace>\<lambda>s. frozen F T s \<and> cte_wp_at channel_cap slot s\<rbrace> cap_delete slot \<lbrace>\<lambda>_. frozen F T\<rbrace>"
  unfolding cap_delete_def
  apply (rule hoare_assume_pre)
  apply (subgoal_tac "part_at F slot = None")
   prefer 2
   apply (clarsimp simp: cte_wp_at_caps_of_state, drule(1) part_at_slot, case_tac cap, simp_all)
  apply (rule validE_valid)
  apply (subst rec_del.simps[abs_def])
  apply (rule bindE_wp[where Q'="\<lambda>_. frozen F T"])
   apply wpsimp
  apply (rule bindE_wp_fwd[where Q'="\<lambda>rv s. rv = (True, NullCap) \<and> frozen F T s"])
   apply (rule hoare_weaken_preE, rule hoare_strengthen_postE[OF channel_slot_finalised_frozen], assumption, simp, simp)
  apply (case_tac "rv \<noteq> (True, NullCap)", simp)
  apply (wpsimp wp: empty_frozen)
  done

lemma preempt_frozen [wp]: "preemption_point \<lbrace>frozen F T\<rbrace>"
  by (rule preemption_point_inv'; simp add: irq_state_independent_A_def)

lemma reply_slot_none:
  assumes "frozen F T s" "invs s" "tcb_at x s"
  shows "part_at F (x, tcb_cnode_index 2) = None"
proof -
  from tcb_at_cte_at_2[OF assms(3)] obtain c where c: "caps_of_state s (x, tcb_cnode_index 2) = Some c"
    by (auto simp: cte_wp_at_caps_of_state)
  have "c = NullCap \<or> is_master_reply_cap c"
    using tcb_cap_valid_caps_of_stateD[OF c invs_valid_objs[OF assms(2)]] assms(3)
    by (auto simp: tcb_cap_valid_def tcb_at_def get_tcb_ko_at pred_tcb_at_def obj_at_def)
  then show ?thesis using part_at_slot[OF assms(1) c] by (auto simp: is_cap_simps)
qed

lemma revoke_frozen:
  "\<lbrace>\<lambda>s. pas_refined (limits aag U C V u) s \<and> einvs s \<and> simple_sched_action s \<and> cte_wp_at channel_cap slot s \<and> frozen F T s\<rbrace>
    cap_revoke slot \<lbrace>\<lambda>_. frozen F T\<rbrace>, \<lbrace>\<lambda>_. frozen F T\<rbrace>"
proof -
  let ?ok = "\<lambda>s. revoking (limits aag U C V u) \<top> slot s \<and> frozen F T s"
  have delete: "\<lbrace>\<lambda>s. ?ok s \<and> cte_wp_at channel_cap q s\<rbrace> cap_delete q \<lbrace>\<lambda>_. ?ok\<rbrace>" for q
    by (rule hoare_weaken_pre[OF hoare_vcg_conj_lift[OF delete_goes_on delete_frozen]]) auto
  have preempt: "\<lbrace>?ok\<rbrace> preemption_point \<lbrace>\<lambda>_. ?ok\<rbrace>"
    by (rule hoare_vcg_conj_lift[OF preemption_goes_on]) wpsimp
  have child: "cte_wp_at channel_cap q s" if "?ok s" "q \<in> descendants_of slot (cdt s)" for q s
    using that descendant_channel[of s slot _ q] by (auto simp: revoking_def cte_wp_at_caps_of_state)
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

lemma request_frozen:
  assumes request: "planned_request aag U C use cn bits i s" and still: "\<And>j. i \<noteq> InvokeArchObject j"
  shows "\<lbrace>\<lambda>s'. s' = s \<and> frozen F T s \<and> pas_refined (limits aag U C V u) s \<and> einvs s \<and> simple_sched_action s \<and> valid_invocation i s\<rbrace>
    perform_invocation blocking calling i \<lbrace>\<lambda>_. frozen F T\<rbrace>, \<lbrace>\<lambda>_. frozen F T\<rbrace>"
proof (cases i)
  case (InvokeNotification n b)
  then show ?thesis by wpsimp
next
  case (InvokeTCB j)
  then show ?thesis
  proof (cases j)
    case (ThreadControl t slot ep mcp prio cr vr buf)
    then have none: "ep = None" "mcp = None" "cr = None" "vr = None" "buf = None"
      using request unfolding InvokeTCB planned_request_def may_ask_def by (simp_all split: option.splits)
    have "\<lbrace>frozen F T\<rbrace> invoke_tcb (ThreadControl t slot None None prio None None None)
        \<lbrace>\<lambda>_. frozen F T\<rbrace>, \<lbrace>\<lambda>_. frozen F T\<rbrace>"
      by (cases prio; simp add: option_update_thread_def; wpsimp)
    then show ?thesis unfolding InvokeTCB ThreadControl none
      by (simp only: perform_invocation.simps) (erule hoare_weaken_preE, simp)
  next
    case (Suspend x)
    show ?thesis unfolding InvokeTCB Suspend by (simp only: perform_invocation.simps invoke_tcb.simps) wpsimp
  next
    case (Resume x)
    show ?thesis unfolding InvokeTCB Resume
      by (simp only: perform_invocation.simps invoke_tcb.simps) (wpsimp simp: reply_slot_none)
  next
    case (ReadRegisters x1 x2 x3 x4)
    then have "\<not> x2" using request unfolding InvokeTCB planned_request_def may_ask_def by simp
    then show ?thesis unfolding InvokeTCB ReadRegisters by (simp only: perform_invocation.simps invoke_tcb.simps) wpsimp
  qed (use request in \<open>simp add: planned_request_def may_ask_def\<close>)+
next
  case (InvokeCNode j)
  then show ?thesis
  proof (cases j)
    case (InsertCall cap src dest)
    have "\<not> about_memory cap"
      using request unfolding InvokeCNode InsertCall planned_request_def by (cases cap; simp)
    then show ?thesis unfolding InvokeCNode InsertCall by (wpsimp wp: insert_frozen simp: invoke_cnode_def)
  next
    case (DeleteCall slot)
    then show ?thesis using request unfolding InvokeCNode planned_request_def
      by (wpsimp wp: delete_frozen[THEN valid_validE] simp: invoke_cnode_def)
  next
    case (RevokeCall slot)
    then show ?thesis using request unfolding InvokeCNode planned_request_def
      by (wpsimp wp: revoke_frozen[where aag=aag and U=U and C=C and V=V and u=u] simp: invoke_cnode_def)
  qed (use request in \<open>simp add: planned_request_def may_ask_def\<close>)+
next
  case (InvokeArchObject j)
  then show ?thesis using still by simp
qed (use request in \<open>simp add: planned_request_def may_ask_def\<close>)+

lemma receive_frozen:
  "\<lbrace>frozen F T and invs and pas_refined (limits aag U C V u) and tcb_at t and K (pasObjectAbs aag ep \<in> C)\<rbrace>
   receive_ipc t (EndpointCap ep b R) blocking \<lbrace>\<lambda>_. frozen F T\<rbrace>"
proof (rule hoare_gen_asm)
  assume ep: "pasObjectAbs aag ep \<in> C"
  let ?P = "frozen F T and invs and pas_refined (limits aag U C V u) and tcb_at t"
  have sender: "\<lbrace>?P and ko_at (kernel_object.Endpoint (SendEP q)) ep and K (q \<noteq> [])\<rbrace>
      set_endpoint ep (case tl q of [] \<Rightarrow> IdleEP | _ \<Rightarrow> SendEP (tl q)) \<lbrace>\<lambda>_ s. frozen F T s \<and> valid_objs s
        \<and> (\<forall>r data. st_tcb_at ((=) (BlockedOnSend r data)) (hd q) s \<longrightarrow> \<not> sender_can_grant data)\<rbrace>" for q
    apply (wpsimp wp: hoare_vcg_all_lift hoare_vcg_imp_lift)
    apply (intro conjI)
      apply fastforce
     apply (rule waiting_rest_valid; simp)
    apply (blast dest: channel_no_grant[OF _ _ _ hd_in_set _ ep])
    done
  show "\<lbrace>?P\<rbrace> receive_ipc t (EndpointCap ep b R) blocking \<lbrace>\<lambda>_. frozen F T\<rbrace>"
    unfolding receive_ipc_def
    apply simp
    apply (rule bind_wp[OF _ get_simple_ko_sp])
    apply (rule bind_wp[OF _ gbn_sp])
    apply (rename_tac e ntfnptr)
    apply (rule_tac Q'="\<lambda>_. frozen F T and invs and pas_refined (limits aag U C V u) and tcb_at t
        and ko_at (kernel_object.Endpoint e) ep" in bind_wp_fwd)
     apply (wpsimp wp: get_simple_ko_wp)
    apply (rename_tac ntfn)
    apply (rule hoare_if)
     apply wpsimp
    apply (case_tac e; simp)
      apply wpsimp
     apply (rule bind_wp[OF _ assert_sp])
     apply (rule bind_wp_fwd, rule hoare_weaken_pre, rule sender, simp)
     apply (rule bind_wp[OF _ gts_sp])
     apply (rename_tac x, case_tac x; simp split del: if_split)
     apply (rename_tac r data)
     apply (rule_tac S="\<not> sender_can_grant data" in hoare_gen_asm_spec)
      apply (auto simp: pred_tcb_at_def obj_at_def)[1]
     apply (case_tac "sender_is_call data"; case_tac "sender_can_grant_reply data"; simp; wpsimp wp: transfer_frozen)
    apply wpsimp
    done
qed

lemma answer_frozen: "\<lbrace>\<lambda>s. frozen F T s \<and> valid_objs s \<and> may_answer s\<rbrace> handle_reply \<lbrace>\<lambda>_. frozen F T\<rbrace>"
proof -
  have reply: "\<lbrace>frozen F T and valid_objs\<rbrace> do_reply_transfer t r slot False \<lbrace>\<lambda>_. frozen F T\<rbrace>" for t r slot
    unfolding do_reply_transfer_def
    by (wpsimp wp: transfer_frozen thread_get_wp' gts_wp hoare_drop_imps split_del: if_split)
  show ?thesis
    unfolding handle_reply_def
    apply (rule bind_wp[OF _ gets_sp])
    apply (rule bind_wp[OF _ get_cap_sp])
    apply (case_tac caller_cap; simp; (solves wpsimp)?)
    apply (rename_tac caller master R)
    apply (case_tac master; simp)
    apply (rule_tac S="AllowGrant \<notin> R" in hoare_gen_asm_spec)
     apply (auto simp: may_answer_def cte_wp_at_caps_of_state)[1]
    apply (simp, rule hoare_weaken_pre, rule reply, simp)
    done
qed

section \<open>One kernel entry of the monitor\<close>

lemma monitor_receives_frozen:
  assumes st: "frozen F T st" "invs st" "pas_refined (limits aag U C V u) st" and may: "may_wait aag C st"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_recv blocking \<lbrace>\<lambda>_. frozen F T\<rbrace>"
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
      \<lbrace>\<lambda>_ s. (pas_refined (limits aag U C V u) s \<and> invs s) \<and> frozen F T s \<and> tcb_at ?t s\<rbrace>"
    by (rule hoare_weaken_pre, rule hoare_vcg_conj_lift[OF forget_caller_keeps_limits
          hoare_vcg_conj_lift[OF delete_caller_cap_frozen]], wpsimp) (use st t in auto)
  have wait: "\<lbrace>\<lambda>s. s = st\<rbrace> delete_caller_cap ?t >>= (\<lambda>_. receive_ipc ?t (EndpointCap ep b R) blocking) \<lbrace>\<lambda>_. frozen F T\<rbrace>"
    if "pasObjectAbs aag ep \<in> C" for ep b R
    by (rule bind_wp_fwd, rule forget, rule hoare_weaken_pre, rule receive_frozen[where aag=aag and U=U and C=C and V=V and u=u]) (simp add: that)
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

lemma interrupt_frozen:
  "\<lbrace>\<lambda>s. frozen F T s \<and> no_vcpu_active (arch_state s)\<rbrace> maybe_handle_interrupt \<lbrace>\<lambda>_. frozen F T\<rbrace>"
proof -
  let ?P = "\<lambda>s. frozen F T s \<and> no_vcpu_active (arch_state s)"
  have "\<lbrace>?P\<rbrace> handle_interrupt irq \<lbrace>\<lambda>_. frozen F T\<rbrace>" for irq
    unfolding handle_interrupt_def AARCH64_A.arch_mask_irq_signal_def
    by (wpsimp wp: Arch.reserved_no_change get_cap_wp simp: get_irq_slot_def get_irq_state_def)
  moreover have "\<lbrace>?P\<rbrace> do_machine_op getActiveIRQ \<lbrace>\<lambda>_. ?P\<rbrace>"
    by (rule hoare_lift_Pf[where f=arch_state]; wpsimp wp: hoare_vcg_conj_lift)
  ultimately show ?thesis
    unfolding maybe_handle_interrupt_def AARCH64_A.handle_spurious_irq_def
    apply -
    apply (rule bind_wp_fwd, assumption)
    apply (rename_tac found, case_tac found; simp)
    apply wpsimp
    done
qed

lemma listed_event_frozen:
  assumes st: "frozen F T st" "einvs st" "ct_active st" "schact_is_rct st" "pas_refined (limits aag U C V u) st"
    and may: "may_do aag U C (call_event c) st"
    and still: "\<And>i j. has_message c \<Longrightarrow> c \<noteq> Yield \<Longrightarrow> asks st i \<Longrightarrow> i \<noteq> InvokeArchObject j"
    and request: "\<And>i. has_message c \<Longrightarrow> c \<noteq> Yield \<Longrightarrow> asks st i \<Longrightarrow> planned_request aag U C use cn bits i st"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event (call_event c) \<lbrace>\<lambda>_. frozen F T\<rbrace>, \<lbrace>\<lambda>_. frozen F T\<rbrace>"
proof -
  let ?t = "cur_thread st" and ?good = "frozen F T"
  have inv: "invs st" using st(2) by simp
  have asks: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking \<lbrace>\<lambda>_. ?good\<rbrace>, \<lbrace>\<lambda>_. ?good\<rbrace>"
    if c: "has_message c" "c \<noteq> Yield" and found: "finds_capabilities st" for calling blocking
  proof (rule invocation_lift[where P="frozen F T", OF st(1-4) disjI1[OF found],
        where R="\<lambda>s. view s = view st \<and> ct_active s \<and> pas_refined (limits aag U C V u) s \<and> ?good s"])
    show "set_thread_state t x \<lbrace>?good\<rbrace>" for t x by wp
    show "\<lbrace>\<lambda>s. ?good s \<and> invs s\<rbrace> reply_from_kernel t x \<lbrace>\<lambda>_. ?good\<rbrace>" for t x
      by (rule hoare_weaken_pre[OF reply_from_kernel_frozen]) auto
    show "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state ?t Restart
        \<lbrace>\<lambda>_ s. view s = view st \<and> ct_active s \<and> pas_refined (limits aag U C V u) s \<and> ?good s\<rbrace>"
      by (rule hoare_weaken_pre, rule hoare_vcg_conj_lift[OF steady(1)[where Q="\<lambda>v. v = view st"]
            hoare_vcg_conj_lift[OF now_active hoare_vcg_conj_lift[OF set_thread_state_pas_refined plain_sets_frozen(2)]]])
         (simp add: st)
    fix i assume "asks st i"
    note r = request[OF c this] and still = still[OF c this]
    show "\<lbrace>\<lambda>s. einvs s \<and> simple_sched_action s \<and> valid_invocation i s \<and> view s = view st \<and> ct_active s
          \<and> pas_refined (limits aag U C V u) s \<and> ?good s\<rbrace>
        perform_invocation blocking calling i \<lbrace>\<lambda>_ s. ?good s \<and> invs s\<rbrace>, \<lbrace>\<lambda>_. ?good\<rbrace>"
    proof (rule with_invariants)
      show "\<lbrace>\<lambda>s. einvs s \<and> simple_sched_action s \<and> valid_invocation i s \<and> view s = view st \<and> ct_active s
            \<and> pas_refined (limits aag U C V u) s \<and> ?good s\<rbrace>
          perform_invocation blocking calling i \<lbrace>\<lambda>_. ?good\<rbrace>, \<lbrace>\<lambda>_. ?good\<rbrace>"
        unfolding validE_def
      proof (rule pointwise, unfold validE_def[symmetric], elim conjE)
        fix s assume s: "einvs s" "simple_sched_action s" "valid_invocation i s" "view s = view st"
          "pas_refined (limits aag U C V u) s" "?good s"
        note k = request_frozen[OF _ still, where s=s and U=U and C=C and use=use and bits=bits and V=V and u=u]
        show "\<lbrace>\<lambda>s'. s' = s\<rbrace> perform_invocation blocking calling i \<lbrace>\<lambda>_. ?good\<rbrace>, \<lbrace>\<lambda>_. ?good\<rbrace>"
          by (intro hoare_weaken_preE[OF k]) (use r s in \<open>simp_all add: planned_request_same[OF s(4)]\<close>)
      qed
    qed auto
  qed
  have waits: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_recv b \<lbrace>\<lambda>_. ?good\<rbrace>" if "may_wait aag C st" for b
    by (rule monitor_receives_frozen[OF st(1) inv st(5) that])
  have both: "\<lbrace>\<lambda>s. s = st\<rbrace> do handle_reply; handle_recv True od \<lbrace>\<lambda>_. ?good\<rbrace>"
    if k: "may_answer st" "\<forall>r s'. (r, s') \<in> fst (handle_reply st) \<longrightarrow> may_wait aag C s'"
  proof -
    have after: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_reply \<lbrace>\<lambda>_ s. ?good s \<and> invs s \<and> pas_refined (limits aag U C V u) s \<and> may_wait aag C s\<rbrace>"
    proof (rule validI)
      fix s r s' assume "s = st" and "(r, s') \<in> fst (handle_reply s)"
      then have step: "(r, s') \<in> fst (handle_reply st)" by simp
      have "invs s'" by (rule use_valid[OF step hr_invs]) (use inv st(3) in simp)
      moreover have "pas_refined (limits aag U C V u) s'"
        by (rule use_valid[OF step handle_reply_keeps_limits]) (use st(5) inv k(1) in simp)
      moreover have "?good s'" by (rule use_valid[OF step answer_frozen]) (use st(1) inv k(1) in auto)
      ultimately show "?good s' \<and> invs s' \<and> pas_refined (limits aag U C V u) s' \<and> may_wait aag C s'"
        using k(2) step by blast
    qed
    show ?thesis
      by (rule bind_wp_fwd, rule after, simp only: K_bind_def) (rule pointwise, elim conjE, rule monitor_receives_frozen)
  qed
  have answers: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_reply \<lbrace>\<lambda>_. ?good\<rbrace>" if "may_answer st"
    by (rule hoare_weaken_pre[OF answer_frozen]) (use st(1) inv that in auto)
  have yield: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_yield \<lbrace>\<lambda>_. ?good\<rbrace>"
    by (rule hoare_weaken_pre, rule handle_yield_frozen) (simp add: st(1))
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

lemma call_frozen:
  assumes "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. frozen F T\<rbrace>,
      \<lbrace>\<lambda>_ s. frozen F T s \<and> no_vcpu_active (arch_state s)\<rbrace>"
    and step: "(r, s) \<in> fst (call_kernel ev st)"
  shows "frozen F T s"
proof -
  have "\<lbrace>\<lambda>s. s = st\<rbrace> call_kernel ev \<lbrace>\<lambda>_. frozen F T\<rbrace>"
    unfolding call_kernel_def
    apply (wp schedule_frozen)
      apply (rule interrupt_frozen)
     apply (rule hoare_strengthen_postE[OF assms(1)]; simp)
    apply simp
    done
  from use_valid[OF step this] show ?thesis by simp
qed

section \<open>What a domain's own thread does\<close>

lemma send_frozen: "send_ipc block call b False gr t ep \<lbrace>frozen F T\<rbrace>"
  unfolding send_ipc_def
  by ((cases call; cases gr); wpsimp wp: hoare_drop_imps get_simple_ko_wp)

lemma double_fault_frozen: "handle_double_fault t f g \<lbrace>frozen F T\<rbrace>"
  unfolding handle_double_fault_def by wpsimp

lemma fault_frozen: "\<lbrace>\<lambda>s. frozen F T s \<and> plain_thread aag C t (view s)\<rbrace> handle_fault t f \<lbrace>\<lambda>_. frozen F T\<rbrace>"
proof (rule pointwise, elim conjE)
  fix st assume st: "frozen F T st" and plain: "plain_thread aag C t (view st)"
  have "\<lbrace>\<lambda>s. s = st\<rbrace> send_fault_ipc t f \<lbrace>\<lambda>_. frozen F T\<rbrace>, \<lbrace>\<lambda>_. frozen F T\<rbrace>"
    unfolding send_fault_ipc_def Let_def cap_fault_on_failure_def fun_app_def
    apply (rule bindE_wp_fwd[where Q'="\<lambda>_ s. s = st"], wpsimp wp: thread_get_wp')
    apply (rule bindE_wp_fwd[where Q'="\<lambda>c s. s = st \<and> plain_cap aag C c"])
     apply (rule handleE'_wp[where F="\<lambda>_ s. s = st"])
      apply (wpsimp simp: st)
     apply (rule plain_lookup(1)[OF plain])
    apply (rule known(2))
    apply (rename_tac cap, case_tac cap; simp; (solves \<open>wpsimp simp: st\<close>)?)
    apply (intro conjI impI)
     apply (wpsimp wp: send_frozen thread_set_frozen simp: st tcb_cnode_map_def)
    apply (wpsimp simp: st)
    done
  then show "\<lbrace>\<lambda>s. s = st\<rbrace> handle_fault t f \<lbrace>\<lambda>_. frozen F T\<rbrace>"
    unfolding handle_fault_def
    apply -
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. s = st"], wpsimp)
    apply (rule bind_wp_fwd, rule catch_wp[OF double_fault_frozen], assumption)
    apply wpsimp
    done
qed

lemma signal_receive_frozen: "receive_signal t cap b \<lbrace>frozen F T\<rbrace>" by wp

lemma plain_receives_frozen:
  assumes st: "frozen F T st" "invs st" "pas_refined (limits aag U C V u) st"
    and plain: "plain_thread aag C (cur_thread st) (view st)"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_recv blocking \<lbrace>\<lambda>_. frozen F T\<rbrace>"
proof -
  let ?t = "cur_thread st"
  have t: "tcb_at ?t st" using st(2) by (simp add: tcb_at_invs)
  have forget: "\<lbrace>\<lambda>s. s = st\<rbrace> delete_caller_cap ?t
      \<lbrace>\<lambda>_ s. (pas_refined (limits aag U C V u) s \<and> invs s) \<and> frozen F T s \<and> tcb_at ?t s\<rbrace>"
    by (rule hoare_weaken_pre, rule hoare_vcg_conj_lift[OF forget_caller_keeps_limits
          hoare_vcg_conj_lift[OF delete_caller_cap_frozen]], wpsimp) (use st t in auto)
  have wait: "\<lbrace>\<lambda>s. s = st\<rbrace> delete_caller_cap ?t >>= (\<lambda>_. receive_ipc ?t (EndpointCap ep b R) blocking) \<lbrace>\<lambda>_. frozen F T\<rbrace>"
    if "pasObjectAbs aag ep \<in> C" for ep b R
    by (rule bind_wp_fwd, rule forget, rule hoare_weaken_pre, rule receive_frozen[where aag=aag and U=U and C=C and V=V and u=u]) (simp add: that)
  have fault: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_fault ?t f \<lbrace>\<lambda>_. frozen F T\<rbrace>" for f
    by (rule hoare_weaken_pre, rule fault_frozen[where aag=aag and C=C]) (simp add: st plain)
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
    apply (wpsimp wp: get_simple_ko_wp simp: st)
    done
qed

lemma plain_invokes_frozen:
  assumes st: "frozen F T st" "einvs st" "ct_active st" "schact_is_rct st"
    and plain: "plain_thread aag C (cur_thread st) (view st)"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking \<lbrace>\<lambda>_. frozen F T\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof (rule invocation_lift[where P="frozen F T", OF st, where R="\<lambda>s. frozen F T s \<and> ct_active s"])
  show "finds_capabilities st \<or> (\<forall>f. \<lbrace>\<lambda>s. s = st\<rbrace> handle_fault (cur_thread st) f \<lbrace>\<lambda>_. frozen F T\<rbrace>)"
    using plain st(1) by (auto intro: hoare_weaken_pre[OF fault_frozen])
  show "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state (cur_thread st) Restart \<lbrace>\<lambda>_ s. frozen F T s \<and> ct_active s\<rbrace>"
    by (rule hoare_weaken_pre, rule hoare_vcg_conj_lift[OF plain_sets_frozen(2) now_active]) (simp add: st)
  fix i assume i: "asks st i"
  show "\<lbrace>\<lambda>s. einvs s \<and> simple_sched_action s \<and> valid_invocation i s \<and> frozen F T s \<and> ct_active s\<rbrace>
      perform_invocation blocking calling i \<lbrace>\<lambda>_ s. frozen F T s \<and> invs s\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
  proof (rule with_invariants)
    have "\<lbrace>frozen F T\<rbrace> perform_invocation blocking calling i \<lbrace>\<lambda>_. frozen F T\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
      using plain_asks[OF plain i] by (elim disjE exE; simp; wpsimp wp: send_frozen)
    then show "\<lbrace>\<lambda>s. einvs s \<and> simple_sched_action s \<and> valid_invocation i s \<and> frozen F T s \<and> ct_active s\<rbrace>
        perform_invocation blocking calling i \<lbrace>\<lambda>_. frozen F T\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
      by (rule hoare_weaken_preE) simp
  qed auto
qed wpsimp+

context Arch begin

lemma processor_frozen:
  "vgic_update_lr v i x \<lbrace>frozen F T\<rbrace>" "vcpu_update v y \<lbrace>frozen F T\<rbrace>"
  unfolding vgic_update_lr_def vcpu_update_def by wpsimp+

lemma reserved_frozen:
  "\<lbrace>\<lambda>s. frozen F T s \<and> plain_thread aag C (cur_thread s) (view s)\<rbrace> handle_reserved_irq irq \<lbrace>\<lambda>_. frozen F T\<rbrace>"
proof -
  let ?P = "\<lambda>s. frozen F T s \<and> plain_thread aag C (cur_thread s) (view s)"
  have steps: "\<And>m. do_machine_op m \<lbrace>?P\<rbrace>" "\<And>v i x. vgic_update_lr v i x \<lbrace>?P\<rbrace>" "\<And>v x. vcpu_update v x \<lbrace>?P\<rbrace>"
    by (rule hoare_lift_Pf[where f=cur_thread]; wpsimp wp: hoare_vcg_conj_lift processor_frozen processor_view)+
  have tail: "\<lbrace>?P\<rbrace> gets cur_thread >>= (\<lambda>ct. get_thread_state ct >>= (\<lambda>ts. when (runnable ts) (handle_fault ct f)))
      \<lbrace>\<lambda>_. frozen F T\<rbrace>" for f
    by (wpsimp wp: fault_frozen gts_wp)
  have other: "\<lbrace>?P\<rbrace> return () \<lbrace>\<lambda>_. frozen F T\<rbrace>" by wpsimp
  have one: "\<lbrace>?P\<rbrace> vgic_maintenance \<lbrace>\<lambda>_. frozen F T\<rbrace>" "\<lbrace>?P\<rbrace> vppi_event irq \<lbrace>\<lambda>_. frozen F T\<rbrace>"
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
  have "irq_vppi_event_index irqVGICMaintenance = None"
    by (simp add: irq_vppi_event_index_def irqVGICMaintenance_def irqVTimerEvent_def)
  then show ?thesis unfolding handle_reserved_irq_def by (cases "irq = irqVGICMaintenance"; simp; wpsimp wp: one)
qed

lemma vm_fault_frozen: "\<lbrace>frozen F T\<rbrace> handle_vm_fault t f \<lbrace>\<lambda>_. frozen F T\<rbrace>, \<lbrace>\<lambda>_. frozen F T\<rbrace>"
  unfolding handle_vm_fault_def by (cases f; wpsimp)

end

lemma plain_interrupt_frozen:
  "\<lbrace>\<lambda>s. frozen F T s \<and> plain_thread aag C (cur_thread s) (view s)\<rbrace> maybe_handle_interrupt \<lbrace>\<lambda>_. frozen F T\<rbrace>"
proof -
  let ?P = "\<lambda>s. frozen F T s \<and> plain_thread aag C (cur_thread s) (view s)"
  have "\<lbrace>?P\<rbrace> handle_interrupt irq \<lbrace>\<lambda>_. frozen F T\<rbrace>" for irq
    unfolding handle_interrupt_def AARCH64_A.arch_mask_irq_signal_def
    by (wpsimp wp: Arch.reserved_frozen get_cap_wp simp: get_irq_slot_def get_irq_state_def)
  moreover have "\<lbrace>?P\<rbrace> do_machine_op getActiveIRQ \<lbrace>\<lambda>_. ?P\<rbrace>"
    by (rule hoare_lift_Pf[where f=cur_thread]; wpsimp wp: hoare_vcg_conj_lift)
  ultimately show ?thesis
    unfolding maybe_handle_interrupt_def AARCH64_A.handle_spurious_irq_def
    apply -
    apply (rule bind_wp_fwd, assumption)
    apply (rename_tac found, case_tac found; simp)
    apply wpsimp
    done
qed

context Arch begin

lemma hypervisor_frozen:
  assumes fault: "\<And>g. \<lbrace>\<lambda>s. frozen F T s \<and> Q (view s)\<rbrace> handle_fault t g \<lbrace>\<lambda>_. R\<rbrace>"
  shows "\<lbrace>\<lambda>s. frozen F T s \<and> Q (view s)\<rbrace> handle_hypervisor_fault t f \<lbrace>\<lambda>_. R\<rbrace>"
proof (cases f)
  case (ARMVCPUFault hsr)
  have "\<lbrace>\<lambda>s. frozen F T s \<and> Q (view s)\<rbrace> do_machine_op getESR >>= (\<lambda>esr. handle_fault t (g esr)) \<lbrace>\<lambda>_. R\<rbrace>" for g
    by (rule bind_wp_fwd[where Q'="\<lambda>_ s. frozen F T s \<and> Q (view s)"], wpsimp wp: hoare_vcg_conj_lift, rule fault)
  then show ?thesis unfolding ARMVCPUFault by (simp add: fault)
qed

end

lemma plain_event_frozen:
  assumes st: "frozen F T st" "einvs st" "ev \<noteq> event.Interrupt \<longrightarrow> ct_active st" "schact_is_rct st"
      "pas_refined (limits aag U C V u) st" and kept: "kept aag C M N S st st"
    and plain: "plain_thread aag C (cur_thread st) (view st)" and answer: "ct_active st \<Longrightarrow> may_answer st"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. frozen F T\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof -
  let ?t = "cur_thread st" and ?good = "frozen F T"
  let ?P = "\<lambda>s. ?good s \<and> plain_thread aag C ?t (view s)"
  have t: "tcb_at ?t st" using st(2) by (simp add: tcb_at_invs)
  have fault: "\<lbrace>?P\<rbrace> handle_fault ?t f \<lbrace>\<lambda>_. ?good\<rbrace>" for f by (rule fault_frozen)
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
    note asks = plain_invokes_frozen[OF st(1,2) active st(4) plain]
    note waits = plain_receives_frozen[OF st(1) _ st(5) plain]
    have inv: "invs st" using st(2) by simp
    note may = answer[OF active]
    have answers: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_reply \<lbrace>\<lambda>_. ?good\<rbrace>"
      by (rule hoare_weaken_pre, rule answer_frozen) (use st(1) inv may in auto)
    have stays: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_reply \<lbrace>\<lambda>_. kept aag C M N S st\<rbrace>"
      by (rule hoare_weaken_pre, rule answer_kept) (simp add: kept t may)
    have after: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_reply \<lbrace>\<lambda>_ s. (?good s \<and> kept aag C M N S st s) \<and> invs s \<and> pas_refined (limits aag U C V u) s \<and> cur_thread s = ?t\<rbrace>"
    proof (rule validI)
      fix s r s' assume "s = st" and "(r, s') \<in> fst (handle_reply s)"
      then have step: "(r, s') \<in> fst (handle_reply st)" by simp
      have "invs s'" by (rule use_valid[OF step hr_invs]) (use inv active in simp)
      moreover have "pas_refined (limits aag U C V u) s'"
        by (rule use_valid[OF step handle_reply_keeps_limits]) (use st(5) inv may in simp)
      ultimately show "(?good s' \<and> kept aag C M N S st s') \<and> invs s' \<and> pas_refined (limits aag U C V u) s' \<and> cur_thread s' = ?t"
        using use_valid[OF step answers refl] use_valid[OF step stays refl] use_valid[OF step handle_reply_untouched[OF active may] refl]
        unfolding untouched_def by blast
    qed
    have both: "\<lbrace>\<lambda>s. s = st\<rbrace> do handle_reply; handle_recv True od \<lbrace>\<lambda>_. ?good\<rbrace>"
      apply (rule bind_wp_fwd, rule after)
      apply (simp only: K_bind_def)
      apply (rule pointwise, elim conjE)
      apply (rule plain_receives_frozen, assumption+)
      apply (simp, rule kept_plain[OF _ inv plain t], assumption)
      done
    have yield: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_yield \<lbrace>\<lambda>_. ?good\<rbrace>"
      by (rule hoare_weaken_pre, rule handle_yield_frozen) (simp add: st(1))
    show ?thesis
      unfolding SyscallEvent
      by (cases call; simp add: handle_send_def handle_call_def asks)
         ((rule waits answers yield both[unfolded K_bind_def]; simp add: inv)+)
  next
    case Interrupt
    then show ?thesis
      by simp (rule hoare_weaken_pre, rule plain_interrupt_frozen, use st(1,2) plain in simp)
  next
    case (UnknownSyscall n)
    then show ?thesis by simp (rule first, wp fault)
  next
    case (UserLevelFault a b)
    then show ?thesis by simp (rule first, wp fault)
  next
    case (VMFaultEvent f)
    have "\<lbrace>?P\<rbrace> handle_vm_fault ?t f \<lbrace>\<lambda>_. ?P\<rbrace>, \<lbrace>\<lambda>_. ?P\<rbrace>"
      by (rule both_outcomes; rule hoare_weaken_preE, rule Arch.vm_fault_frozen Arch.vm_fault_view[where Q="plain_thread aag C ?t"], simp)
    then have "\<lbrace>?P\<rbrace> handle_vm_fault ?t f \<lbrace>\<lambda>_. ?good\<rbrace>, \<lbrace>\<lambda>_. ?P\<rbrace>" by (rule hoare_strengthen_postE; simp)
    then have "\<lbrace>?P\<rbrace> handle_vm_fault ?t f <catch> handle_fault ?t \<lbrace>\<lambda>_. ?good\<rbrace>" by (rule catch_wp[OF fault])
    then have "\<lbrace>?P\<rbrace> do handle_vm_fault ?t f <catch> handle_fault ?t; return () od \<lbrace>\<lambda>_. ?good\<rbrace>"
      by (rule bind_wp_fwd) wp
    then show ?thesis unfolding VMFaultEvent by simp (rule first, simp)
  next
    case (HypervisorEvent f)
    have "\<lbrace>?P\<rbrace> handle_hypervisor_fault ?t f \<lbrace>\<lambda>_. ?good\<rbrace>" by (rule Arch.hypervisor_frozen) (rule fault)
    then show ?thesis unfolding HypervisorEvent by simp (rule first, simp)
  qed
qed

section \<open>What a step of another party leaves alone\<close>

text \<open>
  An untrusted party that is not a domain with grants, such as a tool, can be any program with any
  capabilities that the rules allow. Here the integrity theorem says that it can't change the tables
  of the domain \<open>me\<close>, nor the way in which the kernel finds them.
\<close>

context Arch begin

lemma table_step:
  assumes "integrity_obj_atomic aag activate subjects l ko ko'" "l \<notin> subjects"
  shows "table_in ko' = table_in ko"
  using assms by (cases rule: integrity_obj_atomic.cases) (auto simp: table_in_def elim!: arch_integrity_obj_atomic.cases)

lemma pool_step:
  assumes "integrity_obj_atomic aag activate subjects l ko ko'" "l \<notin> subjects"
    and "ko = Some (ArchObj (ASIDPool entries))" "entries i = Some e" "\<not> aag_subjects_have_auth_to subjects aag Types.Control (ap_vspace e)"
  shows "\<exists>entries'. ko' = Some (ArchObj (ASIDPool entries')) \<and> entries' i = Some e"
proof -
  have arch: "\<exists>entries'. ao' = ASIDPool entries' \<and> entries' i = Some e"
    if "arch_integrity_obj_atomic aag subjects l (ASIDPool entries) ao'" for ao'
    using that
  proof cases
    case (arch_troa_asidpool_clear pool pool')
    have "pool' i = pool i"
    proof (rule ccontr)
      assume "pool' i \<noteq> pool i"
      then have "aag_subjects_have_auth_to subjects aag Types.Control (ap_vspace (the (pool i)))"
        using arch_troa_asidpool_clear(3) unfolding asid_pool_integrity_def by blast
      then show False using assms(4,5) arch_troa_asidpool_clear(1) by simp
    qed
    then show ?thesis using assms(4) arch_troa_asidpool_clear(1,2) by simp
  qed simp_all
  show ?thesis using assms(1) by cases (use assms(2-4) arch in auto)
qed

lemma slot_step:
  assumes "integrity_obj_atomic aag activate subjects l ko ko'" "l \<notin> subjects"
  shows "\<And>n c. ko = Some (CNode n c) \<Longrightarrow> c i = Some (ArchObjectCap a) \<Longrightarrow> \<exists>c'. ko' = Some (CNode n c') \<and> c' i = Some (ArchObjectCap a)"
    and "\<And>tcb. ko = Some (TCB tcb) \<Longrightarrow> tcb_vtable tcb = ArchObjectCap a \<Longrightarrow> \<exists>tcb'. ko' = Some (TCB tcb') \<and> tcb_vtable tcb' = ArchObjectCap a"
  using assms
  by (cases rule: integrity_obj_atomic.cases; auto simp: cnode_integrity_def reply_cap_deletion_integrity_def; metis cap.distinct option.sel)+

lemma objects_after:
  assumes int: "integrity aag X st s" and l: "pasObjectAbs aag p \<noteq> pasSubject aag"
  shows "pts_of s p = pts_of st p"
    and "\<And>entries i e. kheap st p = Some (ArchObj (ASIDPool entries)) \<Longrightarrow> entries i = Some e
        \<Longrightarrow> \<not> aag_subjects_have_auth_to {pasSubject aag} aag Types.Control (ap_vspace e)
        \<Longrightarrow> \<exists>entries'. kheap s p = Some (ArchObj (ASIDPool entries')) \<and> entries' i = Some e"
    and "\<And>n c. kheap st p = Some (CNode n c) \<Longrightarrow> c j = Some (ArchObjectCap a)
        \<Longrightarrow> \<exists>c'. kheap s p = Some (CNode n c') \<and> c' j = Some (ArchObjectCap a)"
    and "\<And>tcb. kheap st p = Some (TCB tcb) \<Longrightarrow> tcb_vtable tcb = ArchObjectCap a
        \<Longrightarrow> \<exists>tcb'. kheap s p = Some (TCB tcb') \<and> tcb_vtable tcb' = ArchObjectCap a"
proof -
  have "integrity_obj aag (pasMayActivate aag) {pasSubject aag} (pasObjectAbs aag p) (kheap st p) (kheap s p)"
    using int unfolding integrity_subjects_def by blast
  then have r: "(integrity_obj_atomic aag (pasMayActivate aag) {pasSubject aag} (pasObjectAbs aag p))\<^sup>*\<^sup>* (kheap st p) (kheap s p)"
    unfolding integrity_obj_def .
  have o: "pasObjectAbs aag p \<notin> {pasSubject aag}" using l by simp
  from r have "table_in (kheap s p) = table_in (kheap st p)"
    by (induct rule: rtranclp_induct) (simp_all add: table_step[OF _ o])
  then show "pts_of s p = pts_of st p" by (simp add: tables_in)
  show "\<exists>entries'. kheap s p = Some (ArchObj (ASIDPool entries')) \<and> entries' i = Some e"
    if "kheap st p = Some (ArchObj (ASIDPool entries))" "entries i = Some e"
      "\<not> aag_subjects_have_auth_to {pasSubject aag} aag Types.Control (ap_vspace e)" for entries i e
    using r that(1,2)
    by (induct rule: rtranclp_induct) (blast, metis pool_step[OF _ o _ _ that(3)])
  show "\<exists>c'. kheap s p = Some (CNode n c') \<and> c' j = Some (ArchObjectCap a)"
    if "kheap st p = Some (CNode n c)" "c j = Some (ArchObjectCap a)" for n c
    using r that by (induct rule: rtranclp_induct) (blast, metis slot_step(1)[OF _ o])
  show "\<exists>tcb'. kheap s p = Some (TCB tcb') \<and> tcb_vtable tcb' = ArchObjectCap a"
    if "kheap st p = Some (TCB tcb)" "tcb_vtable tcb = ArchObjectCap a" for tcb
    using r that by (induct rule: rtranclp_induct) (blast, metis slot_step(2)[OF _ o])
qed

text \<open>The kernel finds the first table of an address space in a entries, which its own table leads to.\<close>

lemma root_parts:
  assumes "vspace_for_asid a s = Some pt"
  obtains p entries e where "0 < a" "arm_asid_table (arch_state s) (asid_high_bits_of a) = Some p"
    "kheap s p = Some (ArchObj (ASIDPool entries))" "entries (asid_low_bits_of a) = Some e" "ap_vspace e = pt"
  using assms that
  by (fastforce simp: vspace_for_asid_def entry_for_asid_def pool_for_asid_def entry_for_pool_def in_omonad)

lemma root_from_parts:
  "0 < a \<Longrightarrow> arm_asid_table (arch_state s) (asid_high_bits_of a) = Some p \<Longrightarrow> kheap s p = Some (ArchObj (ASIDPool entries))
    \<Longrightarrow> entries (asid_low_bits_of a) = Some e \<Longrightarrow> ap_vspace e = pt \<Longrightarrow> vspace_for_asid a s = Some pt"
  by (simp add: vspace_for_asid_def entry_for_asid_def pool_for_asid_def entry_for_pool_def in_omonad)

lemma root_authority:
  assumes root: "vspace_for_asid a st = Some pt"
    and p: "arm_asid_table (arch_state st) (asid_high_bits_of a) = Some p"
  shows "(pasObjectAbs aag p, Types.Control, pasObjectAbs aag pt) \<in> authority aag st"
    and "(pasASIDAbs aag a, Types.Control, pasObjectAbs aag pt) \<in> authority aag st"
proof -
  obtain entries e where e: "0 < a" "kheap st p = Some (ArchObj (ASIDPool entries))" "entries (asid_low_bits_of a) = Some e" "ap_vspace e = pt"
    using root_parts[OF root] p by (metis option.inject)
  have look: "vs_lookup_table asid_pool_level a 0 st = Some (asid_pool_level, p)"
    using p by (simp add: vs_lookup_table_def pool_for_asid_def in_omonad)
  have ref: "(pt, ucast (a && mask asid_low_bits), AASIDPool, Types.Control) \<in> state_vrefs st p"
  proof -
    have low: "(ucast (asid_low_bits_of a) :: machine_word) = ucast (a && mask asid_low_bits)"
      unfolding asid_low_bits_of_mask_eq[symmetric] by (rule word_eqI) (auto simp: nth_ucast word_size dest: test_bit_size)
    have "(pt, ucast (asid_low_bits_of a), AASIDPool, Types.Control) \<in> vs_refs_aux asid_pool_level (ASIDPool entries)"
      using e by (auto simp: vs_refs_aux_def graph_of_def intro!: image_eqI[where x="(asid_low_bits_of a, pt)"])
    moreover have "vspace_objs_of st p = Some (ASIDPool entries)"
      using e by (simp add: vspace_objs_of_Some opt_map_def)
    moreover have "(0 :: machine_word) \<in> user_region" by (simp add: user_region_def)
    ultimately show ?thesis unfolding state_vrefs_def low[symmetric] using look by blast
  qed
  show "(pasObjectAbs aag p, Types.Control, pasObjectAbs aag pt) \<in> authority aag st"
    unfolding authority_def using auth_graph_map_memI[OF sta_vref[OF ref] refl refl, where f="pasObjectAbs aag"] by simp
  show "(pasASIDAbs aag a, Types.Control, pasObjectAbs aag pt) \<in> authority aag st"
    unfolding authority_def using sata_asid_lookup[where aag=aag and caps="caps_of_state st" and asid_tab="asid_table st" and vrefs="state_vrefs st", OF p ref] by simp
qed

text \<open>So the address spaces of \<open>me\<close> are the same after the step.\<close>

context
  fixes aag :: "'a PAS" and U u st s X me a pt
  assumes run: "may_run aag U st" and u: "u \<in> U" and me: "me \<in> U" "u \<noteq> me"
    and int: "integrity (for_state (running aag u) st) X st s"
    and refined: "pas_refined (for_state (running aag u) st) st"
    and root: "vspace_for_asid a st = Some pt" "pasObjectAbs aag pt = me"
begin

private lemma nobody_else: "(u, Types.Control, me) \<notin> authority aag st"
  using rules_harmless[OF u, of aag st] run me u unfolding may_run_def harmless_def by fastforce

private lemma objects: "pasObjectAbs aag p \<noteq> u \<Longrightarrow> pasObjectAbs (for_state (running aag u) st) p \<noteq> pasSubject (for_state (running aag u) st)"
  by (simp add: for_state_def)

lemma root_after: "vspace_for_asid a s = Some pt"
proof -
  let ?aag = "for_state (running aag u) st"
  obtain p entries e where p: "0 < a" "arm_asid_table (arch_state st) (asid_high_bits_of a) = Some p"
    "kheap st p = Some (ArchObj (ASIDPool entries))" "entries (asid_low_bits_of a) = Some e" "ap_vspace e = pt"
    by (rule root_parts[OF root(1)])
  have o: "pasObjectAbs aag p \<noteq> u" "pasASIDAbs aag a \<noteq> u"
    using root_authority[OF root(1) p(2), of aag] nobody_else root(2) by auto
  have "\<not> aag_subjects_have_auth_to {pasSubject ?aag} ?aag Types.Control (ap_vspace e)"
    using pas_refined_Control[OF _ refined, of me] me(2) root(2) p(5) by (auto simp: for_state_def)
  from objects_after(2)[OF int objects[OF o(1)] p(3,4) this]
  obtain entries' where entries': "kheap s p = Some (ArchObj (ASIDPool entries'))" "entries' (asid_low_bits_of a) = Some e" by blast
  have "integrity_asids ?aag {pasSubject ?aag} p a st s" using int unfolding integrity_subjects_def by blast
  then have "arm_asid_table (arch_state s) (asid_high_bits_of a) = arm_asid_table (arch_state st) (asid_high_bits_of a)"
    unfolding integrity_asids_def using o(2) p(1) by (auto simp: for_state_def)
  then show ?thesis using root_from_parts[OF p(1) _ entries' p(5)] p(2) by simp
qed

lemma shown_after: "space_shows s a va = space_shows st a va"
proof (cases "va \<in> user_region")
  case False
  then show ?thesis by (simp add: shown_def page_at_def split: option.split)
next
  case True
  have inv: "invs st" using run by (simp add: may_run_def)
  note mine = may_run_limits[OF run me(1)]
  have look: "vs_lookup_table max_pt_level a va st = Some (max_pt_level, pt)"
    using root(1) by (clarsimp simp: vspace_for_asid_def vs_lookup_table_def entry_for_asid_def vspace_for_pool_def in_omonad pt_walk.simps)
  have walk: "pasObjectAbs aag q = me \<and> is_aligned q (pt_bits (level_type level))"
    if w: "pt_walk max_pt_level level pt va (ptes_of st) = Some (level, q)" for level q
  proof
    show "pasObjectAbs aag q = me"
      using pt_walk_is_subject[OF mine _ _ _ w look order_refl True] inv root(2)
      by (auto simp: invs_def valid_state_def valid_pspace_def valid_arch_state_def)
    have "vs_lookup_table level a va st = Some (level, q)"
      by (rule pt_lookup_vs_lookupI[OF root(1) w pt_walk_max_level[OF w]])
    then show "is_aligned q (pt_bits (level_type level))" using vs_lookup_table_is_aligned pt_walk_max_level[OF w] inv True
      by (auto simp: invs_def valid_state_def valid_pspace_def valid_arch_state_def)
  qed
  have same: "pts_of s q = pts_of st q" if "pasObjectAbs aag q = me" for q
    by (rule objects_after(1)[OF int objects]) (use that me(2) in simp)
  have top: "is_aligned pt (pt_bits max_pt_level)"
    using walk[of max_pt_level pt] by (simp add: pt_walk.simps)
  have w: "pt_walk max_pt_level 0 pt va (ptes_of s) = pt_walk max_pt_level 0 pt va (ptes_of st)"
    by (rule pt_walk_eqI[OF _ top order_refl]) (use walk same in blast)
  show ?thesis
  proof (cases "pt_walk max_pt_level 0 pt va (ptes_of st)")
    case None
    then show ?thesis using w root(1) root_after True
      by (simp add: shown_def page_at_def pt_lookup_slot_def pt_lookup_slot_from_level_def obind_def)
  next
    case (Some x)
    obtain level q where x: "x = (level, q)" by (cases x)
    have "pt_walk max_pt_level level pt va (ptes_of st) = Some (level, q)"
      by (rule pt_walk_level[OF Some[unfolded x]])
    note q = walk[OF this]
    have "ptes_of s (level_type level) (pt_slot_offset level q va) = ptes_of st (level_type level) (pt_slot_offset level q va)"
      using same[OF conjunct1[OF q]] conjunct2[OF q] by (simp add: level_pte_of_def obind_def)
    then show ?thesis using w root(1) root_after True Some x
      by (simp add: shown_def page_at_def pt_lookup_slot_def pt_lookup_slot_from_level_def obind_def)
  qed
qed

end

end

section \<open>The monitor's buffers and stores in seL4\<close>

text \<open>
  Each domain \<open>d\<close> has an address space with the number \<open>number d\<close>, and the monitor holds a capability
  to it at \<open>space d\<close>. An object \<open>ob\<close> is one page, at \<open>page ob\<close>. For each pair in \<open>shared\<close>, the monitor
  holds a capability to the page at \<open>frame ob d\<close>, to be mapped at the address \<open>at ob d\<close>. These are
  \<open>mappings\<close> in \<open>platform_sel4.c\<close>. The capability allows writing if \<open>writable ob\<close>. \<open>thread d\<close> is the thread of the domain, and \<open>label d\<close> the party.
\<close>

context Arch begin

text \<open>Where an address leads: the physical address and the rights.\<close>

definition leads :: "page option \<Rightarrow> vspace_ref \<Rightarrow> (paddr \<times> vm_rights) option" where
  "leads info x = (case info of None \<Rightarrow> None | Some (base, sz, attrs, R) \<Rightarrow> Some (base + (x && mask sz), R))"

definition reaches :: "page option \<Rightarrow> obj_ref \<Rightarrow> vspace_ref \<Rightarrow> vm_rights \<Rightarrow> bool" where
  "reaches info q x R \<longleftrightarrow> (\<exists>p. leads info x = Some (p, R) \<and> p && ~~ mask pageBits = addrFromPPtr q)"

definition page_access :: "32 word \<Rightarrow> vm_rights" where
  "page_access rights = (if rights AND 2 \<noteq> 0 then {AllowRead, AllowWrite} else {AllowRead})"

abbreviation same_small :: "vspace_ref \<Rightarrow> vspace_ref \<Rightarrow> bool" where
  "same_small \<equiv> same_page ARMSmallPage"

lemma small_page: "pageBitsForSize ARMSmallPage = pageBits"
  by simp

lemma page_start:
  "is_aligned q pageBits \<Longrightarrow> (addrFromPPtr q + (x && mask pageBits)) && ~~ mask pageBits = addrFromPPtr q"
proof -
  assume "is_aligned q pageBits"
  then have "is_aligned (addrFromPPtr q) pageBits" by (rule is_aligned_addrFromPPtr)
  moreover have "x && mask pageBits < 2 ^ pageBits" by (rule and_mask_less') (simp add: pageBits_def)
  ultimately show ?thesis by (rule is_aligned_add_helper[THEN conjunct2])
qed

lemma page_leads:
  "is_aligned q pageBits \<Longrightarrow> reaches (Some (addrFromPPtr q, pageBits, attrs, R)) q x R"
  unfolding reaches_def leads_def by (simp add: page_start)

lemma reaches_page:
  "is_aligned q pageBits \<Longrightarrow> reaches (Some (addrFromPPtr q, pageBits, attrs, R)) q' x R' \<Longrightarrow> q' = q \<and> R' = R"
  unfolding reaches_def leads_def by (clarsimp simp: page_start) (simp add: addrFromPPtr_def)

lemma same_small_refl [simp]: "same_page sz x x"
  by (simp add: same_page_def)

lemma same_page_trans: "same_page sz x y \<Longrightarrow> same_page sz x z \<Longrightarrow> same_page sz y z"
  by (simp add: same_page_def)

end

locale pages_planned = Arch +
  fixes aag :: "'a PAS" and U :: "'a set" and use :: "cptr \<Rightarrow> slot_use" and cn :: obj_ref and bits :: nat and mt :: obj_ref
    and number :: "'d \<Rightarrow> asid" and space :: "'d \<Rightarrow> cptr" and thread :: "'d \<Rightarrow> obj_ref" and label :: "'d \<Rightarrow> 'a"
    and frame :: "32 word \<Rightarrow> 'd \<Rightarrow> cptr" and at :: "32 word \<Rightarrow> 'd \<Rightarrow> vspace_ref" and page :: "32 word \<Rightarrow> obj_ref"
    and writable :: "32 word \<Rightarrow> bool" and shared :: "(32 word \<times> 'd) set"
  assumes some: "U \<noteq> {}" and numbers: "inj number"
    and spaces: "\<And>d. use (space d) = AddressSpace"
    and frames: "\<And>ob d. (ob, d) \<in> shared \<Longrightarrow> use (frame ob d) = Frame"
    and own_frame: "\<And>ob d ob' d'. (ob, d) \<in> shared \<Longrightarrow> (ob', d') \<in> shared \<Longrightarrow> frame ob d = frame ob' d' \<Longrightarrow> ob = ob' \<and> d = d'"
    and own_page: "\<And>ob d ob' d'. (ob, d) \<in> shared \<Longrightarrow> (ob', d') \<in> shared \<Longrightarrow> page ob = page ob' \<Longrightarrow> ob = ob'"
    and own_place: "\<And>ob ob' d. (ob, d) \<in> shared \<Longrightarrow> (ob', d) \<in> shared
        \<Longrightarrow> same_page ARMSmallPage (at ob d) (at ob' d) \<Longrightarrow> ob = ob'"
begin

text \<open>
  \<open>placed s access\<close> says that the kernel's tables give exactly the access that \<open>access\<close> says, which is
  \<open>plat_access\<close> in \<open>Agentic_C_Plat.thy\<close>. A domain with no access to an object has no address that
  leads to its page. A domain with access has one page of addresses that leads there, with the
  rights that \<open>access\<close> names. A domain for which the monitor has no capability to the page has no address for it either
  (\<open>unshared\<close>).
\<close>

definition space_held :: "det_state \<Rightarrow> 'd \<Rightarrow> bool" where
  "space_held s d \<longleftrightarrow> label d \<in> pasObjectAbs aag ` domain_cnodes use cn bits s \<and> pasObjectAbs aag (thread d) = label d
     \<and> (\<exists>pt x. caps_of_state s (cn, place bits (space d)) = Some (ArchObjectCap (PageTableCap pt VSRootPT_T (Some (number d, x))))
          \<and> roots s (number d) = Some pt \<and> pasObjectAbs aag pt = label d
          \<and> (\<exists>tcb y. kheap s (thread d) = Some (TCB tcb) \<and> tcb_vtable tcb = ArchObjectCap (PageTableCap pt VSRootPT_T (Some (number d, y)))))"

definition frame_held :: "det_state \<Rightarrow> 32 word \<Rightarrow> 'd \<Rightarrow> 32 word \<Rightarrow> bool" where
  "frame_held s ob d r \<longleftrightarrow> caps_of_state s (cn, place bits (frame ob d))
     = Some (ArchObjectCap (FrameCap (page ob) (if writable ob then vm_read_write else vm_read_only) ARMSmallPage False (if r = 0 then None else Some (number d, at ob d))))"

definition access_shown :: "(vspace_ref \<Rightarrow> page option) \<Rightarrow> obj_ref \<Rightarrow> vspace_ref \<Rightarrow> 32 word \<Rightarrow> bool" where
  "access_shown shows q va r \<longleftrightarrow>
     (\<forall>x R. reaches (shows x) q x R \<longrightarrow> r \<noteq> 0 \<and> same_page ARMSmallPage x va)
   \<and> (r \<noteq> 0 \<longrightarrow> (\<forall>x. same_page ARMSmallPage x va \<longrightarrow> (\<exists>attrs. shows x = Some (addrFromPPtr q, pageBits, attrs, page_access r))))"

definition unshared :: "det_state \<Rightarrow> bool" where
  "unshared s \<longleftrightarrow> (\<forall>ob \<in> fst ` shared. \<forall>d x R. (ob, d) \<notin> shared \<longrightarrow> \<not> reaches (space_shows s (number d) x) (page ob) x R)"

definition placed :: "det_state \<Rightarrow> (32 word \<Rightarrow> 'd \<Rightarrow> 32 word) \<Rightarrow> bool" where
  "placed s access \<longleftrightarrow> (\<forall>d. space_held s d)
     \<and> (\<forall>(ob, d) \<in> shared. frame_held s ob d (access ob d) \<and> access_shown (space_shows s (number d)) (page ob) (at ob d) (access ob d))
     \<and> unshared s"

definition pages_in_place :: "det_state global_state \<Rightarrow> (32 word \<Rightarrow> 'd \<Rightarrow> 32 word) \<Rightarrow> bool" where
  "pages_in_place g access \<longleftrightarrow> may_go_on aag U g \<and> on_plan aag U use cn bits mt (snd (fst g)) \<and> placed (snd (fst g)) access"

text \<open>In other words: exactly the access asked for, or none.\<close>

theorem access_exact:
  assumes "placed s access" "(ob, d) \<in> shared" "is_aligned (page ob) pageBits"
  shows "reaches (space_shows s (number d) x) (page ob) x R
     \<longleftrightarrow> access ob d \<noteq> 0 \<and> same_page ARMSmallPage x (at ob d) \<and> R = page_access (access ob d)"
proof -
  have a: "access_shown (space_shows s (number d)) (page ob) (at ob d) (access ob d)" using assms(1,2) unfolding placed_def by blast
  show ?thesis
  proof
    assume r: "reaches (space_shows s (number d) x) (page ob) x R"
    then have n: "access ob d \<noteq> 0" "same_page ARMSmallPage x (at ob d)" using a unfolding access_shown_def by blast+
    then obtain attrs where "space_shows s (number d) x = Some (addrFromPPtr (page ob), pageBits, attrs, page_access (access ob d))"
      using a unfolding access_shown_def by blast
    with r reaches_page[OF assms(3)] show "access ob d \<noteq> 0 \<and> same_page ARMSmallPage x (at ob d) \<and> R = page_access (access ob d)"
      using n by metis
  next
    assume n: "access ob d \<noteq> 0 \<and> same_page ARMSmallPage x (at ob d) \<and> R = page_access (access ob d)"
    then obtain attrs where "space_shows s (number d) x = Some (addrFromPPtr (page ob), pageBits, attrs, R)"
      using a unfolding access_shown_def by blast
    then show "reaches (space_shows s (number d) x) (page ob) x R" using page_leads[OF assms(3)] by simp
  qed
qed

end

section \<open>One step that is no call to map or unmap\<close>

fun changes_maps :: "kernel_call \<Rightarrow> bool" where
  "changes_maps (Map _ _ _ _ _) = True"
| "changes_maps (Unmap _) = True"
| "changes_maps _ = False"

lemma wrapped_no_page:
  "(\<And>r j. f r \<noteq> InvokeArchObject j) \<Longrightarrow> \<lbrace>P\<rbrace> liftME f x \<lbrace>\<lambda>i _. \<forall>j. i \<noteq> InvokeArchObject j\<rbrace>, -"
  by (clarsimp simp: validE_R_def validE_def valid_def liftME_def in_monad split: sum.splits) metis

lemma other_decodes:
  assumes "\<And>a. cap \<noteq> ArchObjectCap a"
  shows "\<lbrace>\<top>\<rbrace> decode_invocation l args p sl cap ex \<lbrace>\<lambda>i _. \<forall>j. i \<noteq> InvokeArchObject j\<rbrace>, -"
proof (cases cap)
  case (ArchObjectCap a)
  then show ?thesis using assms by blast
qed (simp add: decode_invocation_def; (rule wrapped_no_page, simp)?; (auto simp: returnOk_def throwError_def return_def validE_R_def validE_def valid_def split: bool.splits)?)+

lemma names_no_page:
  assumes plan: "follows_plan aag U C use cn bits st"
    and call: "listed use c" "carries c st" "has_message c" "c \<noteq> Yield" "tcb_at (cur_thread st) st"
    and c: "\<not> changes_maps c" and asks: "asks st i"
  shows "i \<noteq> InvokeArchObject j"
proof -
  note holds = planned[OF plan]
  have own: "caps_of_state st (cn, place bits own_cnode) = Some (own_cspace cn bits)"
      "\<exists>me. caps_of_state st (cn, place bits own_thread) = Some (ThreadCap me)"
    using plan unfolding slots_planned_def by blast+
  obtain cap where cap: "caps_of_state st (cn, place bits (fst (sends c))) = Some cap" "\<And>a. cap \<noteq> ArchObjectCap a"
    using call(1,3) c own by (cases c) (auto dest!: holds simp: own_cspace_def has_message_def)
  have "\<forall>j. i \<noteq> InvokeArchObject j"
    by (rule asks_what_decodes(2)[OF plan call cap(1) _ asks])
       (intro allI impI, rule hoare_weaken_preE_R[OF other_decodes[OF cap(2)]], simp)
  then show ?thesis by blast
qed

context
  fixes aag :: "'a PAS" and U :: "'a set" and use :: "cptr \<Rightarrow> slot_use" and cn :: obj_ref and bits :: nat
    and mt :: obj_ref and st :: det_state and ev :: event and r s and u
  assumes u: "u \<in> U" and run: "may_run aag U st" and plan: "on_plan aag U use cn bits mt st"
    and step: "(r, s) \<in> fst (call_kernel ev st)" and running: "ev \<noteq> event.Interrupt \<longrightarrow> ct_running st"
begin

private lemma basics: "einvs st" "invs st" "schact_is_rct st" "ev \<noteq> event.Interrupt \<longrightarrow> ct_active st"
  using run running by (auto simp: may_run_def active_from_running)

private lemma limit: "pas_refined (limits aag U (channels aag U st) {} u) st" by (rule may_run_limits[OF run u])

lemma quiet_interrupt_frozen:
  assumes "ev = event.Interrupt" "no_vcpu_active (arch_state st)" "frozen F T st"
  shows "frozen F T s"
  apply (rule call_frozen[OF _ step])
  apply (simp add: assms(1) liftE_validE)
  apply (rule hoare_weaken_pre[OF interrupt_frozen])
  apply (simp add: assms)
  done

lemma monitor_entry_frozen:
  assumes ct: "ct_running st \<Longrightarrow> cur_thread st = mt" and vcpu: "no_vcpu_active (arch_state st)"
    and ev: "ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c st \<and> \<not> changes_maps c)"
    and start: "frozen F T st"
  shows "frozen F T s"
proof (cases "ev = event.Interrupt")
  case True
  show ?thesis by (rule quiet_interrupt_frozen[OF True vcpu start])
next
  case False
  then obtain c where c: "ev = call_event c" "listed use c" "carries c st" "\<not> changes_maps c" using ev by blast
  have r: "ct_running st" using False running by blast
  have ev': "ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c st)" using ev by blast
  note facts = Agentic_Monitor_Bounds.entry_facts[OF u run plan step running ct vcpu ev']
  note request = entry_request[OF u run plan step running ct vcpu ev' c(1-3)]
  note follows = plan_follows(1)[OF u run plan step running ct[OF r]]
  have tcb: "tcb_at (cur_thread st) st" using basics(2) by (simp add: tcb_at_invs)
  have active: "ct_active st" by (rule active_from_running[OF r])
  have a: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event (call_event c) \<lbrace>\<lambda>_. frozen F T\<rbrace>, \<lbrace>\<lambda>_. frozen F T\<rbrace>"
    by (rule listed_event_frozen[OF start basics(1) active basics(3) limit request(1) _ request(2)])
       (rule r | assumption | rule names_no_page[OF follows c(2,3) _ _ tcb c(4)])+
  have b: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. pas_refined (limits aag U (channels aag U st) {} u)\<rbrace>,
      \<lbrace>\<lambda>_ s. pas_refined (limits aag U (channels aag U st) {} u) s \<and> no_vcpu_active (arch_state s)\<rbrace>"
    by (rule event_keeps_limits[OF u facts(5) nothing_twice limit basics(1,4,3) vcpu])
       (use request(1) c(1) in auto)
  show ?thesis
    by (rule call_frozen[OF _ step], unfold c(1))
       (rule hoare_strengthen_postE[OF both_outcomes[OF a b[unfolded c(1)]]]; simp)
qed

lemma domain_entry_frozen:
  assumes x: "x \<in> domain_cnodes use cn bits st" and t: "ct_running st" "pasObjectAbs aag (cur_thread st) = pasObjectAbs aag x"
    and start: "frozen F T st"
  shows "frozen F T s"
proof (rule call_frozen[OF _ step])
  let ?C = "channels aag U st" and ?t = "cur_thread st"
  have rules: "authority aag st \<subseteq> harmless U ?C" using rules_harmless[OF u] run by (auto simp: may_run_def)
  have d: "pasObjectAbs aag x \<in> U" "only_channels aag ?C (pasObjectAbs aag x) st" "one_thread aag (pasObjectAbs aag x) st"
    using plan x unfolding on_plan_def by blast+
  have tcb: "tcb_at ?t st" using basics(2) by (simp add: tcb_at_invs)
  have plain: "plain_thread aag ?C ?t (view st)"
    unfolding plain_thread_def view_def prod.case
  proof (intro allI impI, elim conjE)
    fix q b g i c assume c: "caps_of_state st (?t, tcb_cnode_index 0) = Some (CNodeCap q b g)" "caps_of_state st (q, i) = Some c"
    have "(pasObjectAbs aag ?t, Types.Control, pasObjectAbs aag q) \<in> authority aag st"
      by (rule held[OF c(1)]) (auto simp: cap_auth_conferred_def)
    then have "pasObjectAbs aag q = pasObjectAbs aag x" using rules t(2) d(1) by fastforce
    then show "plain_cap aag ?C c" using d(2) c(2) cnode_not_thread[OF basics(2) c(1)] unfolding only_channels_def by blast
  qed
  have "alone aag st" using d(3) tcb t(2) unfolding alone_def one_thread_def by metis
  then have answer: "may_answer st" if "ct_active st" using answer_allowed[OF rules _ basics(2) that] by blast
  show "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. frozen F T\<rbrace>, \<lbrace>\<lambda>_ s. frozen F T s \<and> no_vcpu_active (arch_state s)\<rbrace>"
    by (rule hoare_strengthen_postE[OF plain_event_frozen[OF start basics(1,4,3) limit kept_start[OF plan refl] plain answer]]; simp)
qed

end

section \<open>The access stays as it is until the next call\<close>

text \<open>
  \<open>still_step\<close> is a step of the monitor in which it computes, or makes any call on the list but one
  to map or unmap. \<open>other_step\<close> in \<open>Agentic_Grants.thy\<close> is the same for the calls that change slots.
\<close>

definition still_step :: "'a PAS \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref
    \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "still_step aag use mt = {(((tc, s), m, e), g'). (\<exists>uop. (((tc, s), m, e), g') \<in> Step (ADT_A uop) ())
     \<and> (ct_running s \<longrightarrow> cur_thread s = mt)
     \<and> (\<forall>ev r s1. m = KernelMode \<and> e = Some ev \<and> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)
          \<longrightarrow> no_vcpu_active (arch_state s1)
            \<and> (ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1 \<and> \<not> changes_maps c)))}"

abbreviation still_steps :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref
    \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "still_steps aag U use mt \<equiv> untrusted_step aag U \<union> still_step aag use mt"

lemma still_step_planned: "still_step aag use mt \<subseteq> planned_step aag use mt"
  by (rule subsetI, simp only: still_step_def planned_step_def mem_Collect_eq split_beta) blast

lemma saved_frozen: "save_registers tc t \<lbrace>frozen F T\<rbrace>"
  by (rule thread_set_frozen) (simp add: tcb_cnode_map_def)

lemma view_caps: "view x = view y \<Longrightarrow> caps_of_state x = caps_of_state y"
  by (simp add: view_def)

lemma entry_cnode: "on_plan aag U use cn bits mt st \<Longrightarrow> invs st \<Longrightarrow> \<not> tcb_at cn st"
  using cnode_not_thread unfolding on_plan_def slots_planned_def own_cspace_def by blast

lemma slots_stay:
  assumes step: "(g, g') \<in> untrusted_step aag U \<union> planned_step aag use mt" and go: "may_go_on aag U g"
    and plan: "on_plan aag U use cn bits mt (snd (fst g))" and some: "U \<noteq> {}"
    and cap: "caps_of_state (snd (fst g)) (cn, i) = Some (ArchObjectCap a)"
  shows "\<exists>c. caps_of_state (snd (fst g')) (cn, i) = Some c"
proof -
  let ?s = "snd (fst g)"
  have inv: "invs ?s" using go by (cases "(aag, U, g)" rule: may_go_on.cases) (auto simp: may_run_def)
  have p: "slots_planned aag U (channels aag U ?s) use cn bits mt ?s" using plan unfolding on_plan_def by blast
  then have cn: "pasObjectAbs aag cn \<notin> U" unfolding slots_planned_def by blast
  have "\<not> changing_slot use cn bits ?s (cn, i)" using changing_holds_channel[OF p] cap by fastforce
  from step_slots(1)[OF step go plan subset_refl some cn entry_cnode[OF plan inv] this]
  show ?thesis using cap unfolding may_become_def by auto
qed

context pages_planned begin

text \<open>What \<open>placed\<close> looks at.\<close>

definition same_spaces :: "det_state \<Rightarrow> det_state \<Rightarrow> bool" where
  "same_spaces st s \<longleftrightarrow>
     (\<forall>d. space_held st d \<longrightarrow> roots s (number d) = roots st (number d)
        \<and> space_shows s (number d) = space_shows st (number d)
        \<and> (\<forall>tcb a. kheap st (thread d) = Some (TCB tcb) \<and> tcb_vtable tcb = ArchObjectCap a
             \<longrightarrow> (\<exists>tcb'. kheap s (thread d) = Some (TCB tcb') \<and> tcb_vtable tcb' = ArchObjectCap a)))
   \<and> (\<forall>i a. caps_of_state st (cn, i) = Some (ArchObjectCap a) \<longrightarrow> caps_of_state s (cn, i) = Some (ArchObjectCap a))
   \<and> (\<forall>i x b h. caps_of_state st (cn, i) = Some (CNodeCap x b h) \<longrightarrow> caps_of_state s (cn, i) = Some (CNodeCap x b h))"

lemma placed_same:
  assumes "placed st access" "same_spaces st s" shows "placed s access"
proof -
  have nodes: "domain_cnodes use cn bits st \<subseteq> domain_cnodes use cn bits s"
    using assms(2) unfolding same_spaces_def domain_cnodes_def by blast
  have held: "space_held s d" if h: "space_held st d" for d
  proof -
    obtain pt x tcb y where p: "caps_of_state st (cn, place bits (space d)) = Some (ArchObjectCap (PageTableCap pt VSRootPT_T (Some (number d, x))))"
      "roots st (number d) = Some pt" "pasObjectAbs aag pt = label d" "kheap st (thread d) = Some (TCB tcb)"
      "tcb_vtable tcb = ArchObjectCap (PageTableCap pt VSRootPT_T (Some (number d, y)))"
      using h unfolding space_held_def by blast
    have "label d \<in> pasObjectAbs aag ` domain_cnodes use cn bits s" "pasObjectAbs aag (thread d) = label d"
      using h nodes unfolding space_held_def by blast+
    moreover have "caps_of_state s (cn, place bits (space d)) = Some (ArchObjectCap (PageTableCap pt VSRootPT_T (Some (number d, x))))"
      using assms(2) p(1) unfolding same_spaces_def by blast
    moreover have "roots s (number d) = Some pt" using assms(2) h p(2) unfolding same_spaces_def by simp
    moreover obtain tcb' where "kheap s (thread d) = Some (TCB tcb')"
        "tcb_vtable tcb' = ArchObjectCap (PageTableCap pt VSRootPT_T (Some (number d, y)))"
      using assms(2) h p(4,5) unfolding same_spaces_def by blast
    ultimately show ?thesis using p(3) unfolding space_held_def by blast
  qed
  show ?thesis
    unfolding placed_def
  proof (intro conjI allI ballI, use held assms(1) placed_def in blast)
    have "space_shows s (number d) = space_shows st (number d)" for d
      using assms unfolding same_spaces_def placed_def by blast
    then show "unshared s" using assms(1) unfolding placed_def unshared_def by simp
  next
    fix y assume "y \<in> shared"
    moreover obtain ob d where y: "y = (ob, d)" by (cases y)
    ultimately have i: "(ob, d) \<in> shared" by simp
    show "case y of (ob, d) \<Rightarrow> frame_held s ob d (access ob d) \<and> access_shown (space_shows s (number d)) (page ob) (at ob d) (access ob d)"
      unfolding y prod.case
    proof -
    have old: "space_held st d" "frame_held st ob d (access ob d)"
        "access_shown (space_shows st (number d)) (page ob) (at ob d) (access ob d)"
      using assms(1) i unfolding placed_def by blast+
    have "space_shows s (number d) = space_shows st (number d)" using assms(2) old(1) unfolding same_spaces_def by blast
    moreover have "frame_held s ob d (access ob d)" using assms(2) old(2) unfolding same_spaces_def frame_held_def by blast
    ultimately show "frame_held s ob d (access ob d) \<and> access_shown (space_shows s (number d)) (page ob) (at ob d) (access ob d)"
      using old(3) by simp
    qed
  qed
qed

lemma frozen_same_spaces:
  assumes f: "frozen (parts st) (arm_asid_table (arch_state st)) s"
    and slots: "\<And>i a. caps_of_state st (cn, i) = Some (ArchObjectCap a) \<Longrightarrow> \<exists>c. caps_of_state s (cn, i) = Some c"
    and nodes: "\<And>i x b h. caps_of_state st (cn, i) = Some (CNodeCap x b h) \<Longrightarrow> caps_of_state s (cn, i) = Some (CNodeCap x b h)"
  shows "same_spaces st s"
proof -
  have p: "parts s = parts st" "arm_asid_table (arch_state s) = arm_asid_table (arch_state st)" using f by (simp_all add: frozen_def)
  note t = parts_tables[OF p]
  have thread: "\<exists>tcb'. kheap s q = Some (TCB tcb') \<and> tcb_vtable tcb' = ArchObjectCap a"
    if "kheap st q = Some (TCB tcb)" "tcb_vtable tcb = ArchObjectCap a" for q tcb a
  proof -
    have e: "parts s q = Some (memory_part (TCB tcb))" using fun_cong[OF p(1), of q] that(1) by (simp add: parts_def)
    then obtain ko where ko: "kheap s q = Some ko" "memory_part ko = memory_part (TCB tcb)" by (auto simp: parts_def)
    then obtain tcb' where tcb': "ko = TCB tcb'"
      by (cases ko) (auto simp: memory_part_def split: arch_kernel_obj.splits)
    have "(\<lambda>i. arch_part (tcb_cnode_map tcb' i)) = (\<lambda>i. arch_part (tcb_cnode_map tcb i))"
      using ko(2) tcb' by (simp add: memory_part_def)
    from fun_cong[OF this, of "tcb_cnode_index 1"]
    show ?thesis using that(2) ko(1) tcb' by (auto simp: tcb_cnode_map_def arch_part_def split: cap.splits)
  qed
  have cap: "caps_of_state s (cn, i) = Some (ArchObjectCap a)" if c: "caps_of_state st (cn, i) = Some (ArchObjectCap a)" for i a
  proof -
    obtain c where c': "caps_of_state s (cn, i) = Some c" using slots[OF c] by blast
    have "arch_part (Some c) = arch_part (Some (ArchObjectCap a))"
      using part_at_slot[OF f c'] part_at_slot[OF frozen_self c] by simp
    then show ?thesis using c' by (auto simp: arch_part_def split: cap.splits)
  qed
  have r: "vspace_for_asid a s = vspace_for_asid a st" for a using fun_cong[OF t(2)] .
  show ?thesis
    unfolding same_spaces_def t(1) r using cap nodes thread by blast
qed

lemma party_same_spaces:
  assumes run: "may_run aag U st" and u: "u \<in> U" "u \<notin> pasObjectAbs aag ` domain_cnodes use cn bits st"
    and plan: "on_plan aag U use cn bits mt st" and inv: "invs st" "invs s"
    and int: "integrity (for_state (running aag u) st) X st s"
    and refined: "pas_refined (for_state (running aag u) st) st"
    and nodes: "\<And>i x b h. caps_of_state st (cn, i) = Some (CNodeCap x b h) \<Longrightarrow> caps_of_state s (cn, i) = Some (CNodeCap x b h)"
  shows "same_spaces st s"
proof -
  let ?aag = "for_state (running aag u) st"
  have cn: "pasObjectAbs aag cn \<noteq> u" using plan u(1) unfolding on_plan_def slots_planned_def by blast
  have sub: "pasObjectAbs ?aag p \<noteq> pasSubject ?aag" if "pasObjectAbs aag p \<noteq> u" for p using that by (simp add: for_state_def)
  have cap: "caps_of_state s (cn, i) = Some (ArchObjectCap a)" if c: "caps_of_state st (cn, i) = Some (ArchObjectCap a)" for i a
  proof -
    have "\<not> tcb_at cn st"
      using entry_cnode[OF plan inv(1)] .
    then obtain n f where k: "kheap st cn = Some (CNode n f)" "f i = Some (ArchObjectCap a)" "well_formed_cnode_n n f"
      using c by (auto simp: caps_of_state_cte_wp_at cte_wp_at_cases obj_at_def is_tcb split: if_split_asm)
    from objects_after(3)[OF int sub[OF cn] k(1,2)] obtain f' where k': "kheap s cn = Some (CNode n f')" "f' i = Some (ArchObjectCap a)" by blast
    have "well_formed_cnode_n n f'"
      by (rule valid_objsE[OF invs_valid_objs[OF inv(2)] k'(1)]) (simp add: valid_obj_def valid_cs_def valid_cs_size_def)
    then show ?thesis using k' by (auto simp: caps_of_state_cte_wp_at cte_wp_at_cases)
  qed
  have spaces: "roots s (number d) = roots st (number d) \<and> space_shows s (number d) = space_shows st (number d)
        \<and> (\<forall>tcb a. kheap st (thread d) = Some (TCB tcb) \<and> tcb_vtable tcb = ArchObjectCap a
             \<longrightarrow> (\<exists>tcb'. kheap s (thread d) = Some (TCB tcb') \<and> tcb_vtable tcb' = ArchObjectCap a))" if h: "space_held st d" for d
  proof -
    obtain x pt where x: "x \<in> domain_cnodes use cn bits st" "label d = pasObjectAbs aag x"
      and pt: "roots st (number d) = Some pt" "pasObjectAbs aag pt = label d" and t: "pasObjectAbs aag (thread d) = label d"
      using h unfolding space_held_def by blast
    have me: "label d \<in> U" "u \<noteq> label d" using plan x u(2) unfolding on_plan_def by auto
    note a = root_after[OF run u(1) me int refined pt] shown_after[OF run u(1) me int refined pt]
    show ?thesis using a pt(1) objects_after(4)[OF int sub, of "thread d"] t me(2) by (auto intro!: ext)
  qed
  show ?thesis unfolding same_spaces_def using spaces cap nodes by blast
qed

end

context pages_planned begin

lemma entry_same_spaces:
  assumes run: "may_run aag U st" and u: "u \<in> U" and plan: "on_plan aag U use cn bits mt st" "on_plan aag U use cn bits mt s"
    and step: "(r, s) \<in> fst (call_kernel ev st)" and enters: "enters aag u ev st"
    and nodes: "\<And>i x b h. caps_of_state st (cn, i) = Some (CNodeCap x b h) \<Longrightarrow> caps_of_state s (cn, i) = Some (CNodeCap x b h)"
    and slots: "\<And>i a. caps_of_state st (cn, i) = Some (ArchObjectCap a) \<Longrightarrow> \<exists>c. caps_of_state s (cn, i) = Some c"
  shows "same_spaces st s"
proof -
  have running: "ev \<noteq> event.Interrupt \<longrightarrow> ct_running st" using enters by (simp add: enters_def)
  have inv: "invs st" using run by (simp add: may_run_def)
  note f = frozen_same_spaces[OF _ slots nodes]
  show ?thesis
  proof (cases "ct_running st")
    case False
    then have i: "ct_idle st" "ev = event.Interrupt" using run running by (auto simp: may_run_def)
    have "no_vcpu_active (arch_state st)"
      by (rule idle_no_vcpu[OF inv _ i(1)]) (use run in \<open>simp add: may_run_def\<close>)
    from f[OF quiet_interrupt_frozen[OF u run plan(1) step running i(2) this frozen_self]] show ?thesis .
  next
    case True
    then have t: "pasObjectAbs aag (cur_thread st) = u" using enters by (simp add: enters_def)
    show ?thesis
    proof (cases "u \<in> pasObjectAbs aag ` domain_cnodes use cn bits st")
      case True
      then obtain x where "x \<in> domain_cnodes use cn bits st" "pasObjectAbs aag (cur_thread st) = pasObjectAbs aag x" using t by auto
      from f[OF domain_entry_frozen[OF u run plan(1) step running this(1) \<open>ct_running st\<close> this(2) frozen_self]] show ?thesis .
    next
      case False
      note after = after_untrusted[OF u run plan(1) step running enters]
      show ?thesis
        by (rule party_same_spaces[OF run u False plan(1) inv after(1,3) may_run_refined[OF run u] nodes])
    qed
  qed
qed

lemma still_step_placed:
  assumes step: "(g, g') \<in> still_steps aag U use mt" and here: "pages_in_place g access"
  shows "pages_in_place g' access"
proof -
  obtain tc s m e tc' s' m' e' where g: "g = ((tc, s), m, e)" "g' = ((tc', s'), m', e')" by (metis prod.exhaust)
  have go: "may_go_on aag U g" and plan: "on_plan aag U use cn bits mt (snd (fst g))" using here unfolding pages_in_place_def by blast+
  have any: "(g, g') \<in> untrusted_step aag U \<union> planned_step aag use mt" using step still_step_planned by blast
  have next': "may_go_on aag U g' \<and> on_plan aag U use cn bits mt (snd (fst g'))"
    by (rule planned_run_keeps_plan[OF _ go plan some]) (use any in blast)
  note nodes = step_nodes(2)[OF any go plan some]
  have ok: "may_run aag U s" "may_run aag U s'" and plan': "on_plan aag U use cn bits mt s" "on_plan aag U use cn bits mt s'"
    using go plan next' g by simp_all
  have old: "placed s access" using here g by (simp add: pages_in_place_def)
  have slots: "\<exists>c. caps_of_state s' (cn, i) = Some c" if "caps_of_state st (cn, i) = Some (ArchObjectCap x)" "view st = view s" for i x st
    by (rule slots_stay[OF any go plan some, unfolded g fst_conv snd_conv, OF that(1)[unfolded view_caps[OF that(2)]]])
  have machine: "placed s' access" if "only_machine s s'"
  proof -
    have "kheap s' = kheap s" "arch_state s' = arch_state s" using that unfolding only_machine_def by auto
    then have "frozen (parts s) (arm_asid_table (arch_state s)) s'" by (simp add: frozen_def parts_def fun_eq_iff)
    from frozen_same_spaces[OF this] show ?thesis
      by (rule placed_same[OF old]) (use machine_view_same[OF that] in \<open>simp_all add: view_def\<close>)
  qed
  have saved: "placed s1 access \<and> view s1 = view s" if "(r, s1) \<in> fst (save_registers tc (cur_thread s) s)" for r s1
  proof
    show v: "view s1 = view s" by (rule saved_view[OF that])
    have "frozen (parts s) (arm_asid_table (arch_state s)) s1" by (rule use_valid[OF that saved_frozen frozen_self])
    from frozen_same_spaces[OF this] show "placed s1 access"
      by (rule placed_same[OF old]) (use v in \<open>simp_all add: view_def\<close>)
  qed
  from step have "placed s' access"
  proof
    assume "(g, g') \<in> untrusted_step aag U"
    from this[unfolded g] go[unfolded g(1)] show ?thesis
    proof (cases rule: step_cases)
      case (enter u ev s1 r r1)
      note s1 = saved[OF enter(2)]
      show ?thesis
        by (rule placed_same[OF conjunct1[OF s1]],
            rule entry_same_spaces[OF enter(4,1) saved_on_plan[OF plan'(1) ok(1) enter(1,2)] plan'(2) enter(3,5)])
           (use slots[OF _ conjunct2[OF s1]] nodes[unfolded g, simplified] view_caps[OF conjunct2[OF s1]] in auto)
    next
      case (compute u uop r)
      show ?thesis by (rule machine, rule use_valid[OF compute(4) program_only_machine]) (rule only_machine_refl)
    next
      case (interrupt r)
      show ?thesis by (rule machine, rule use_valid[OF interrupt(1) irq_only_machine]) (rule only_machine_refl)
    qed
  next
    assume "(g, g') \<in> still_step aag use mt"
    then obtain uop where uop: "(((tc, s), m, e), ((tc', s'), m', e')) \<in> Step (ADT_A uop) ()"
      and mt: "ct_running s \<Longrightarrow> cur_thread s = mt"
      and entry: "\<And>ev r s1. m = KernelMode \<Longrightarrow> e = Some ev \<Longrightarrow> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)
            \<Longrightarrow> no_vcpu_active (arch_state s1)
              \<and> (ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1 \<and> \<not> changes_maps c))"
      unfolding still_step_def g by auto
    obtain u where u: "u \<in> U" using some by blast
    from uop go[unfolded g(1)] show ?thesis
    proof (cases rule: step_shape)
      case (enter ev r1 s1 r)
      note now = entry[OF enter(1,2,4)] and s1 = saved[OF enter(4)]
      note run = saved_may_run[OF ok(1) u enter(4)] saved_on_plan[OF plan'(1) ok(1) u enter(4)]
      have r: "may_run aag U s1" "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s1" "ct_running s1 \<Longrightarrow> cur_thread s1 = mt"
        using enter(3) run(1) mt by auto
      have f: "frozen (parts s1) (arm_asid_table (arch_state s1)) s'"
        by (rule monitor_entry_frozen[OF u r(1) run(2) enter(5) r(2,3) conjunct1[OF now] conjunct2[OF now] frozen_self])
      show ?thesis
        by (rule placed_same[OF conjunct1[OF s1]], rule frozen_same_spaces[OF f])
           (use slots[OF _ conjunct2[OF s1]] nodes[unfolded g, simplified] view_caps[OF conjunct2[OF s1]] in auto)
    next
      case machine': machine
      show ?thesis by (rule machine[OF machine'(1)])
    qed
  qed
  then show ?thesis using next' g by (simp add: pages_in_place_def)
qed

end

section \<open>Mapping and unmapping\<close>

text \<open>
  \<open>tries c ok\<close> is all that happens from before the monitor's call \<open>c\<close> until its next call to map or
  unmap. It is as \<open>does\<close> in \<open>Agentic_Grants.thy\<close>, but between the calls the monitor may make any
  other call on the list.
\<close>

definition tries :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> kernel_call \<Rightarrow> bool
    \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "tries aag U use mt c ok =
     (still_steps aag U use mt \<union> {(g, g') \<in> call_step aag use mt c. answer_is mt (asked_word c) g'})\<^sup>*
     O {(g, g') \<in> call_step aag use mt c. if ok then answer_is mt 0 g'
          else \<not> answer_is mt 0 g' \<and> \<not> answer_is mt (asked_word c) g'}
     O (still_steps aag U use mt)\<^sup>*"

lemma tries_cases:
  assumes d: "(g, g') \<in> tries aag U use mt c ok" and start: "P g" and word: "asked_word c \<noteq> 0"
    and other: "\<And>x y. (x, y) \<in> still_steps aag U use mt \<Longrightarrow> P x \<Longrightarrow> P y"
      "\<And>x y. (x, y) \<in> still_steps aag U use mt \<Longrightarrow> Q x \<Longrightarrow> Q y"
    and call: "\<And>x y. (x, y) \<in> call_step aag use mt c \<Longrightarrow> P x \<Longrightarrow> if answer_is mt 0 y then Q y else P y"
  shows "if ok then Q g' else P g'"
    and "(\<And>x y. (x, y) \<in> call_step aag use mt c \<Longrightarrow> P x \<Longrightarrow> answer_is mt 0 y) \<Longrightarrow> ok"
proof -
  obtain h h' where h: "(g, h) \<in> (still_steps aag U use mt \<union> {(g, g') \<in> call_step aag use mt c. answer_is mt (asked_word c) g'})\<^sup>*"
      "(h, h') \<in> call_step aag use mt c" "if ok then answer_is mt 0 h' else \<not> answer_is mt 0 h' \<and> \<not> answer_is mt (asked_word c) h'"
      "(h', g') \<in> (still_steps aag U use mt)\<^sup>*"
    using d unfolding tries_def by auto
  from h(1) have p: "P h"
  proof (induct rule: rtrancl_induct)
    case (step x y)
    from step(2) show ?case
    proof
      assume "(x, y) \<in> {(g, g') \<in> call_step aag use mt c. answer_is mt (asked_word c) g'}"
      then have y: "(x, y) \<in> call_step aag use mt c" "answer_is mt (asked_word c) y" by auto
      then have "\<not> answer_is mt 0 y" using one_answer word by blast
      then show ?thesis using call[OF y(1) step(3)] by simp
    qed (rule other(1)[OF _ step(3)])
  qed (rule start)
  have after: "R g'" if "R h'" "\<And>x y. (x, y) \<in> still_steps aag U use mt \<Longrightarrow> R x \<Longrightarrow> R y" for R
    using h(4) by (induct rule: rtrancl_induct) (use that in blast)+
  show "if ok then Q g' else P g'"
    using call[OF h(2) p] h(3) after[of Q] after[of P] other by (cases ok) simp_all
  assume "\<And>x y. (x, y) \<in> call_step aag use mt c \<Longrightarrow> P x \<Longrightarrow> answer_is mt 0 y"
  from this[OF h(2) p] show ok using h(3) by (cases ok) auto
qed

context pages_planned begin

text \<open>What the C code asks for: \<open>agentic_plat_map\<close> and \<open>agentic_plat_unmap\<close>.\<close>

definition map_request :: "32 word \<Rightarrow> 'd \<Rightarrow> 32 word \<Rightarrow> kernel_call" where
  "map_request ob d rights = page_map (frame ob d) (space d) (at ob d) rights"

lemma nothing_reached [simp]: "\<not> reaches None q x R"
  by (simp add: reaches_def leads_def)

lemma small_shown:
  assumes a: "access_shown f q va r" and r: "r \<noteq> 0"
  shows "leads_to (f va) q ARMSmallPage"
proof -
  have "same_small va va" by simp
  then obtain attrs where "f va = Some (addrFromPPtr q, pageBits, attrs, page_access r)"
    using a r unfolding access_shown_def by blast
  then show ?thesis by (simp add: leads_to_def small_page)
qed

lemma with_page_shown:
  assumes other: "(ob', d') \<in> shared" "(ob, d) \<in> shared" "(ob', d') \<noteq> (ob, d)" and al: "is_aligned (page ob) pageBits"
    and old: "access_shown (f (number d')) (page ob') (at ob' d') r'"
  shows "access_shown (with_page (number d) (at ob d) ARMSmallPage (addrFromPPtr (page ob), pageBits, attrs, R) f (number d'))
     (page ob') (at ob' d') r'"
proof (cases "d' = d")
  case False
  then have "number d' \<noteq> number d" using numbers by (auto dest: injD)
  then show ?thesis using old by (simp add: with_page_def)
next
  case True
  then have ob: "ob' \<noteq> ob" using other(3) by simp
  have pg: "page ob' \<noteq> page ob" using own_page[OF other(1,2)] ob by blast
  have far: "\<not> same_small x (at ob d)" if "same_small x (at ob' d')" for x
    using same_page_trans[OF that] own_place[of ob' d ob] other ob True by blast
  show ?thesis
    unfolding access_shown_def
  proof (intro conjI allI impI)
    fix x R' assume r: "reaches (with_page (number d) (at ob d) ARMSmallPage (addrFromPPtr (page ob), pageBits, attrs, R) f (number d') x) (page ob') x R'"
    then have "\<not> same_small x (at ob d)" using reaches_page[OF al] pg True by (auto simp: with_page_def)
    then have "reaches (f (number d') x) (page ob') x R'" using r by (simp add: with_page_def)
    then show "r' \<noteq> 0" "same_small x (at ob' d')" using old unfolding access_shown_def by blast+
  next
    fix x assume "r' \<noteq> 0" "same_small x (at ob' d')"
    then show "\<exists>attrs'. with_page (number d) (at ob d) ARMSmallPage (addrFromPPtr (page ob), pageBits, attrs, R) f (number d') x
        = Some (addrFromPPtr (page ob'), pageBits, attrs', page_access r')"
      using old far unfolding access_shown_def with_page_def by auto
  qed
qed

lemma new_page_shown:
  assumes i: "(ob, d) \<in> shared" and r: "r \<noteq> 0"
    and old: "access_shown (f (number d)) (page ob) (at ob d) r0" and R: "R = page_access r"
  shows "access_shown (with_page (number d) (at ob d) ARMSmallPage (addrFromPPtr (page ob), pageBits, attrs, R) f (number d))
     (page ob) (at ob d) r"
  using old r unfolding access_shown_def with_page_def R by (auto split: if_splits)

lemma no_page_shown:
  assumes i: "(ob, d) \<in> shared" and old: "access_shown (f (number d)) (page ob) (at ob d) r"
  shows "access_shown (without_page (page ob) ARMSmallPage (if r = 0 then None else Some (number d, at ob d)) f (number d))
     (page ob) (at ob d) 0"
proof (cases "r = 0")
  case True
  then show ?thesis using old by (simp add: without_page_def)
next
  case False
  then show ?thesis using old small_shown[OF old False] unfolding access_shown_def without_page_def by (auto split: if_splits)
qed

lemma without_page_shown:
  assumes other: "(ob', d') \<in> shared" "(ob, d) \<in> shared" "(ob', d') \<noteq> (ob, d)"
    and old: "access_shown (f (number d')) (page ob') (at ob' d') r'"
  shows "access_shown (without_page (page ob) ARMSmallPage (if r = 0 then None else Some (number d, at ob d)) f (number d'))
     (page ob') (at ob' d') r'"
proof (cases "d' = d")
  case False
  then have "number d' \<noteq> number d" using numbers by (auto dest: injD)
  then show ?thesis using old by (simp add: without_page_def)
next
  case True
  then have ob: "ob' \<noteq> ob" using other(3) by simp
  have far: "\<not> same_small x (at ob d)" if "same_small x (at ob' d')" for x
    using same_page_trans[OF that] own_place[of ob' d ob] other ob True by blast
  show ?thesis
    unfolding access_shown_def
  proof (intro conjI allI impI)
    fix x R' assume r: "reaches (without_page (page ob) ARMSmallPage (if r = 0 then None else Some (number d, at ob d)) f (number d') x) (page ob') x R'"
    then have "reaches (f (number d') x) (page ob') x R'" by (auto simp: without_page_def reaches_def leads_def split: if_splits)
    then show "r' \<noteq> 0" "same_small x (at ob' d')" using old unfolding access_shown_def by blast+
  next
    fix x assume "r' \<noteq> 0" "same_small x (at ob' d')"
    then show "\<exists>attrs'. without_page (page ob) ARMSmallPage (if r = 0 then None else Some (number d, at ob d)) f (number d') x
        = Some (addrFromPPtr (page ob'), pageBits, attrs', page_access r')"
      using old far unfolding access_shown_def without_page_def by auto
  qed
qed

text \<open>A page that a domain does not share stays out of its space, whichever shared page is mapped or unmapped.\<close>

lemma with_page_unshared:
  assumes old: "unshared st" and i: "(ob, d) \<in> shared" and al: "is_aligned (page ob) pageBits"
    and new: "space_shows s = with_page (number d) (at ob d) ARMSmallPage (addrFromPPtr (page ob), pageBits, attrs, R) (space_shows st)"
  shows "unshared s"
  unfolding unshared_def
proof (intro ballI allI impI notI)
  fix ob' d' x R' assume o: "ob' \<in> fst ` shared" "(ob', d') \<notin> shared" and r: "reaches (space_shows s (number d') x) (page ob') x R'"
  have no: "\<not> reaches (space_shows st (number d') x) (page ob') x R'" using old o unfolding unshared_def by blast
  then have d: "d' = d" and x: "same_small x (at ob d)"
    using r numbers unfolding new with_page_def by (auto dest: injD split: if_splits)
  then have "page ob' = page ob" using r reaches_page[OF al] unfolding new with_page_def by auto
  moreover obtain d2 where "(ob', d2) \<in> shared" using o(1) by force
  ultimately have "ob' = ob" using own_page[OF _ i] by blast
  then show False using o(2) i d by simp
qed

lemma without_page_unshared:
  assumes old: "unshared st" and new: "space_shows s = without_page q ARMSmallPage m (space_shows st)"
  shows "unshared s"
  using old unfolding unshared_def new by (auto simp: without_page_def reaches_def leads_def split: if_splits option.splits)

text \<open>The other parts of \<open>placed\<close> after a call that changes only the capability to one frame.\<close>

lemma placed_after:
  assumes old: "placed st access" and i: "(ob, d) \<in> shared" and plan: "on_plan aag U use cn bits mt st"
    and roots: "roots s = roots st"
    and caps: "caps_of_state s = (caps_of_state st)((cn, place bits (frame ob d)) \<mapsto>
        ArchObjectCap (FrameCap (page ob) (if writable ob then vm_read_write else vm_read_only) ARMSmallPage False
          (if r = 0 then None else Some (number d, at ob d))))"
    and threads: "\<And>d tcb a. kheap st (thread d) = Some (TCB tcb) \<Longrightarrow> tcb_vtable tcb = ArchObjectCap a
        \<Longrightarrow> \<exists>tcb'. kheap s (thread d) = Some (TCB tcb') \<and> tcb_vtable tcb' = ArchObjectCap a"
    and shows_new: "access_shown (space_shows s (number d)) (page ob) (at ob d) r"
    and shows_old: "\<And>ob' d'. (ob', d') \<in> shared \<Longrightarrow> (ob', d') \<noteq> (ob, d)
        \<Longrightarrow> access_shown (space_shows s (number d')) (page ob') (at ob' d') (access ob' d')"
    and none: "unshared s"
  shows "placed s (access(ob := (access ob)(d := r)))"
proof -
  have p: "slots_planned aag U (channels aag U st) use cn bits mt st" using plan unfolding on_plan_def by blast
  have small: "x < 2 ^ bits" if "use x \<noteq> Other" for x using p that unfolding slots_planned_def slot_fits_def by blast
  have b: "bits < 64" using p unfolding slots_planned_def by blast
  have apart: "place bits x \<noteq> place bits (frame ob d)" if "use x \<noteq> use (frame ob d) \<or> x \<noteq> frame ob d" "use x \<noteq> Other" for x
    using place_inj[OF small[OF that(2)] small[of "frame ob d"] b] that(1) frames[OF i] by auto
  have other: "caps_of_state s (cn, place bits x) = caps_of_state st (cn, place bits x)" if "x \<noteq> frame ob d" "use x \<noteq> Other" for x
    using caps apart that by simp
  have nodes: "domain_cnodes use cn bits s = domain_cnodes use cn bits st"
  proof -
    have "caps_of_state s (cn, place bits x) = caps_of_state st (cn, place bits x)" if "use x = DomainCNode g r" for x g r
      by (rule other) (use that frames[OF i] in auto)
    then show ?thesis unfolding domain_cnodes_def by (intro Collect_cong) (simp cong: conj_cong)
  qed
  show ?thesis
    unfolding placed_def
  proof (intro conjI allI ballI)
    fix d' have h: "space_held st d'" using old unfolding placed_def by blast
    have "caps_of_state s (cn, place bits (space d')) = caps_of_state st (cn, place bits (space d'))"
      by (rule other) (use spaces[of d'] frames[OF i] in auto)
    moreover obtain pt x tcb y where q: "caps_of_state st (cn, place bits (space d')) = Some (ArchObjectCap (PageTableCap pt VSRootPT_T (Some (number d', x))))"
      "roots st (number d') = Some pt" "pasObjectAbs aag pt = label d'" "kheap st (thread d') = Some (TCB tcb)"
      "tcb_vtable tcb = ArchObjectCap (PageTableCap pt VSRootPT_T (Some (number d', y)))"
      using h unfolding space_held_def by blast
    moreover obtain tcb' where "kheap s (thread d') = Some (TCB tcb')"
        "tcb_vtable tcb' = ArchObjectCap (PageTableCap pt VSRootPT_T (Some (number d', y)))"
      using threads[OF q(4,5)] by blast
    moreover have "label d' \<in> pasObjectAbs aag ` domain_cnodes use cn bits s" "pasObjectAbs aag (thread d') = label d'"
      using h unfolding space_held_def nodes by blast+
    moreover have "roots s (number d') = Some pt" using fun_cong[OF roots, of "number d'"] q(2) by simp
    ultimately show "space_held s d'" unfolding space_held_def by auto
  next
    show "unshared s" by (rule none)
  next
    fix x assume x: "x \<in> shared"
    obtain ob' d' where x': "x = (ob', d')" by (cases x)
    show "case x of (ob', d') \<Rightarrow> frame_held s ob' d' ((access(ob := (access ob)(d := r))) ob' d')
        \<and> access_shown (space_shows s (number d')) (page ob') (at ob' d') ((access(ob := (access ob)(d := r))) ob' d')"
    proof (cases "(ob', d') = (ob, d)")
      case True
      then show ?thesis using shows_new by (simp add: x' frame_held_def caps)
    next
      case False
      have "frame ob' d' \<noteq> frame ob d" using own_frame[OF x[unfolded x'] i] False by blast
      then have c: "caps_of_state s (cn, place bits (frame ob' d')) = caps_of_state st (cn, place bits (frame ob' d'))"
        by (rule other) (use frames[OF x[unfolded x']] in simp)
      have e: "(access(ob := (access ob)(d := r))) ob' d' = access ob' d'" using False by auto
      have "frame_held st ob' d' (access ob' d')" using old x unfolding placed_def x' by blast
      then show ?thesis using shows_old[OF x[unfolded x'] False] unfolding x' prod.case e frame_held_def c by blast
    qed
  qed
qed

end

context Arch begin

lemma root_slot: "kheap s t = Some (TCB tcb) \<Longrightarrow> caps_of_state s (t, tcb_cnode_index 1) = Some (tcb_vtable tcb)"
  by (simp add: caps_of_state_tcb_index_trans get_tcb_def tcb_cnode_map_def)

lemma threads_from_view:
  assumes v: "view s = ((fst (view st))((q, i) \<mapsto> c), snd (view st))" and q: "\<not> tcb_at q st"
    and t: "kheap st t = Some (TCB tcb)" "tcb_vtable tcb = ArchObjectCap a"
  shows "\<exists>tcb'. kheap s t = Some (TCB tcb') \<and> tcb_vtable tcb' = ArchObjectCap a"
proof -
  have at: "tcb_at t st" using t(1) by (simp add: obj_at_def is_tcb)
  have "(\<lambda>p. tcb_at p s) = (\<lambda>p. tcb_at p st)" using v by (simp add: view_def)
  then have "tcb_at t s" using at by metis
  then obtain tcb' where tcb': "kheap s t = Some (TCB tcb')" by (auto simp: obj_at_def is_tcb)
  have "caps_of_state s (t, tcb_cnode_index 1) = caps_of_state st (t, tcb_cnode_index 1)"
    using v at q by (auto simp: view_def)
  then show ?thesis using root_slot[OF t(1)] root_slot[OF tcb'] t(2) tcb' by simp
qed

lemma same_view_threads:
  assumes v: "view s = view st" and t: "kheap st t = Some (TCB tcb)" "tcb_vtable tcb = ArchObjectCap a"
  shows "\<exists>tcb'. kheap s t = Some (TCB tcb') \<and> tcb_vtable tcb' = ArchObjectCap a"
proof -
  have at: "tcb_at t st" using t(1) by (simp add: obj_at_def is_tcb)
  have "(\<lambda>p. tcb_at p s) = (\<lambda>p. tcb_at p st)" using v by (simp add: view_def)
  then have "tcb_at t s" using at by metis
  then obtain tcb' where tcb': "kheap s t = Some (TCB tcb')" by (auto simp: obj_at_def is_tcb)
  have "caps_of_state s (t, tcb_cnode_index 1) = caps_of_state st (t, tcb_cnode_index 1)"
    using v by (simp add: view_def)
  then show ?thesis using root_slot[OF t(1)] root_slot[OF tcb'] t(2) tcb' by simp
qed

end

context pages_planned begin

lemma page_call_enters:
  assumes step: "(g, g') \<in> call_step aag use mt c" and here: "pages_in_place g access"
  obtains s1 r u where "u \<in> U" "may_run aag U s1" "on_plan aag U use cn bits mt s1" "placed s1 access"
    "(r, snd (fst g')) \<in> fst (call_kernel (call_event c) s1)" "ct_running s1" "cur_thread s1 = mt"
    "no_vcpu_active (arch_state s1)" "listed use c" "carries c s1"
    "may_go_on aag U g'" "on_plan aag U use cn bits mt (snd (fst g'))"
proof -
  obtain tc s m e tc' s' m' e' where g: "g = ((tc, s), m, e)" "g' = ((tc', s'), m', e')" by (metis prod.exhaust)
  obtain u where u: "u \<in> U" using some by blast
  have go: "may_go_on aag U g" and plan0: "on_plan aag U use cn bits mt (snd (fst g))" and old: "placed s access"
    using here g unfolding pages_in_place_def by simp_all
  have ok: "may_run aag U s" and plan: "on_plan aag U use cn bits mt s" using go plan0 g by simp_all
  have c: "m = KernelMode" "e = Some (call_event c)" "listed use c"
      "\<And>r s1. (r, s1) \<in> fst (save_registers tc (cur_thread s) s) \<Longrightarrow> carries c s1"
      "(((tc, s), m, e), ((tc', s'), m', e')) \<in> planned_step aag use mt"
    using step unfolding g call_step_def by auto
  have next': "may_go_on aag U g' \<and> on_plan aag U use cn bits mt (snd (fst g'))"
    by (rule planned_run_keeps_plan[OF _ go plan0 some]) (use c(5) g in blast)
  obtain uop where uop: "(((tc, s), m, e), ((tc', s'), m', e')) \<in> Step (ADT_A uop) ()"
    and mt: "ct_running s \<Longrightarrow> cur_thread s = mt"
    and entry: "\<And>r s1. (r, s1) \<in> fst (save_registers tc (cur_thread s) s) \<Longrightarrow> no_vcpu_active (arch_state s1)"
    using c(5) unfolding planned_step_def using c(1,2) by auto
  have event: "call_event c \<noteq> event.Interrupt" by (cases c) simp_all
  then have r: "ct_running s" using go g c(1,2) by simp
  have "(tc', s') \<in> fst (kernel_entry (call_event c) tc s)"
    using uop c(1,2) by (auto simp: ADT_A_def global_automaton_def kernel_call_A_def)
  from entry_split[OF this] obtain r1 s1 r2 where e: "(r1, s1) \<in> fst (save_registers tc (cur_thread s) s)"
      "(r2, s') \<in> fst (call_kernel (call_event c) s1)" by blast
  note saved = saved_may_run[OF ok u e(1)]
  have v: "view s1 = view s" by (rule saved_view[OF e(1)])
  have "frozen (parts s) (arm_asid_table (arch_state s)) s1" by (rule use_valid[OF e(1) saved_frozen frozen_self])
  from frozen_same_spaces[OF this] have p: "placed s1 access"
    by (rule placed_same[OF old]) (use v in \<open>simp_all add: view_def\<close>)
  show thesis
    by (rule that[OF u _ saved_on_plan[OF plan ok u e(1)] p _ _ _ entry[OF e(1)] c(3) c(4)[OF e(1)]])
       (use saved e(2) r mt g next' in simp_all)
qed

lemma asked_rights:
  assumes "rights AND 1 \<noteq> 0" "rights AND 2 \<noteq> 0 \<longrightarrow> writable ob"
  shows "mask_vm_rights (if writable ob then vm_read_write else vm_read_only) (data_to_rights (page_rights rights)) = page_access rights"
  using assms
  by (auto simp: mask_vm_rights_def validate_vm_rights_def vm_kernel_only_def vm_read_only_def vm_read_write_def
      data_to_rights_def page_rights_def page_access_def Let_def)

lemma frame_aligned:
  assumes "invs s" "frame_held s ob d r" shows "is_aligned (page ob) pageBits"
  using caps_of_state_valid[OF assms(1) assms(2)[unfolded frame_held_def]] by (simp add: valid_cap_def cap_aligned_def)

lemma map_step:
  assumes step: "(g, g') \<in> call_step aag use mt (map_request ob d rights)" and here: "pages_in_place g access"
    and i: "(ob, d) \<in> shared" and rights: "rights AND 1 \<noteq> 0" "rights AND 2 \<noteq> 0 \<longrightarrow> writable ob"
  shows "if answer_is mt 0 g' then pages_in_place g' (access(ob := (access ob)(d := rights))) else pages_in_place g' access"
proof -
  let ?s = "snd (fst g')" and ?R = "if writable ob then vm_read_write else vm_read_only"
  obtain s1 r u where e: "u \<in> U" "may_run aag U s1" "on_plan aag U use cn bits mt s1" "placed s1 access"
    "(r, ?s) \<in> fst (call_kernel (call_event (map_request ob d rights)) s1)" "ct_running s1" "cur_thread s1 = mt"
    "no_vcpu_active (arch_state s1)" "listed use (map_request ob d rights)" "carries (map_request ob d rights) s1"
    and after: "may_go_on aag U g'" "on_plan aag U use cn bits mt ?s"
    by (rule page_call_enters[OF step here])
  have inv: "invs s1" using e(2) by (simp add: may_run_def)
  have held: "frame_held s1 ob d (access ob d)" "space_held s1 d"
    using e(4) i unfolding placed_def by blast+
  have r0: "rights \<noteq> 0" using rights(1) by auto
  have c: "map_request ob d rights = Map (frame ob d) (space d) (at ob d) (page_rights rights) 7"
    by (simp add: map_request_def page_map_def)
  note call = map_call[OF e(1-3,5-10) held(1)[unfolded frame_held_def] c]
  show ?thesis
  proof (cases "answer_is mt 0 g'")
    case False
    then have "layout ?s = layout s1" using call by blast
    note l = same_layout[OF this]
    have "same_spaces s1 ?s"
      unfolding same_spaces_def l
      using same_view_threads[OF l(3)]
      by (auto simp: view_caps[OF l(3)] fun_cong[OF l(2)])
    from placed_same[OF e(4) this] show ?thesis using False after by (simp add: pages_in_place_def)
  next
    case True
    then obtain pt a x attrs where m: "caps_of_state s1 (cn, place bits (space d)) = Some (ArchObjectCap (PageTableCap pt VSRootPT_T (Some (a, x))))"
        "roots ?s = roots s1"
        "space_shows ?s = with_page a (at ob d) ARMSmallPage (addrFromPPtr (page ob), pageBitsForSize ARMSmallPage, attrs,
            mask_vm_rights ?R (data_to_rights (page_rights rights))) (space_shows s1)"
        "view ?s = ((fst (view s1))((cn, place bits (frame ob d)) \<mapsto> ArchObjectCap (FrameCap (page ob) ?R ARMSmallPage False (Some (a, at ob d)))), snd (view s1))"
      using call by blast
    have a: "a = number d" using m(1) held(2) unfolding space_held_def by auto
    note shows' = m(3)[unfolded a asked_rights[OF rights] small_page]
    have al: "is_aligned (page ob) pageBits" by (rule frame_aligned[OF inv held(1)])
    have views: "access_shown (space_shows s1 (number d')) (page ob') (at ob' d') (access ob' d')" if "(ob', d') \<in> shared" for ob' d'
      using e(4) that unfolding placed_def by blast
    have "placed ?s (access(ob := (access ob)(d := rights)))"
    proof (rule placed_after[OF e(4) i e(3) m(2)])
      show "caps_of_state ?s = (caps_of_state s1)((cn, place bits (frame ob d)) \<mapsto>
        ArchObjectCap (FrameCap (page ob) ?R ARMSmallPage False (if rights = 0 then None else Some (number d, at ob d))))"
        using m(4) r0 a by (simp add: view_def)
      show "\<exists>tcb'. kheap ?s (thread d) = Some (TCB tcb') \<and> tcb_vtable tcb' = ArchObjectCap b"
        if "kheap s1 (thread d) = Some (TCB tcb)" "tcb_vtable tcb = ArchObjectCap b" for d tcb b
        by (rule threads_from_view[OF m(4) entry_cnode[OF e(3) inv] that])
      show "access_shown (space_shows ?s (number d)) (page ob) (at ob d) rights"
        unfolding shows' by (rule new_page_shown[where f="space_shows s1", OF i r0 views[OF i] refl])
      show "access_shown (space_shows ?s (number d')) (page ob') (at ob' d') (access ob' d')"
        if "(ob', d') \<in> shared" "(ob', d') \<noteq> (ob, d)" for ob' d'
        unfolding shows' by (rule with_page_shown[where f="space_shows s1", OF that(1) i that(2) al views[OF that(1)]])
      show "unshared ?s" by (rule with_page_unshared[OF _ i al shows']) (use e(4) in \<open>simp add: placed_def\<close>)
    qed
    then show ?thesis using True after by (simp add: pages_in_place_def)
  qed
qed

lemma unmap_step:
  assumes step: "(g, g') \<in> call_step aag use mt (Unmap (frame ob d))" and here: "pages_in_place g access" and i: "(ob, d) \<in> shared"
  shows "answer_is mt 0 g' \<and> pages_in_place g' (access(ob := (access ob)(d := 0)))"
proof -
  let ?s = "snd (fst g')" and ?R = "if writable ob then vm_read_write else vm_read_only"
  obtain s1 r u where e: "u \<in> U" "may_run aag U s1" "on_plan aag U use cn bits mt s1" "placed s1 access"
    "(r, ?s) \<in> fst (call_kernel (call_event (Unmap (frame ob d))) s1)" "ct_running s1" "cur_thread s1 = mt"
    "no_vcpu_active (arch_state s1)" "listed use (Unmap (frame ob d))" "carries (Unmap (frame ob d)) s1"
    and after: "may_go_on aag U g'" "on_plan aag U use cn bits mt ?s"
    by (rule page_call_enters[OF step here])
  have inv: "invs s1" using e(2) by (simp add: may_run_def)
  have held: "frame_held s1 ob d (access ob d)" using e(4) i unfolding placed_def by blast
  note m = unmap_call[OF e(1-3,5-10) held(1)[unfolded frame_held_def] refl]
  have views: "access_shown (space_shows s1 (number d')) (page ob') (at ob' d') (access ob' d')" if "(ob', d') \<in> shared" for ob' d'
    using e(4) that unfolding placed_def by blast
  have "placed ?s (access(ob := (access ob)(d := 0)))"
  proof (rule placed_after[OF e(4) i e(3) m(2)])
    show "caps_of_state ?s = (caps_of_state s1)((cn, place bits (frame ob d)) \<mapsto>
      ArchObjectCap (FrameCap (page ob) ?R ARMSmallPage False (if (0 :: 32 word) = 0 then None else Some (number d, at ob d))))"
      using m(4) by (simp add: view_def)
    show "\<exists>tcb'. kheap ?s (thread d) = Some (TCB tcb') \<and> tcb_vtable tcb' = ArchObjectCap b"
      if "kheap s1 (thread d) = Some (TCB tcb)" "tcb_vtable tcb = ArchObjectCap b" for d tcb b
      by (rule threads_from_view[OF m(4) entry_cnode[OF e(3) inv] that])
    show "access_shown (space_shows ?s (number d)) (page ob) (at ob d) 0"
      unfolding m(3) by (rule no_page_shown[where f="space_shows s1", OF i views[OF i]])
    show "access_shown (space_shows ?s (number d')) (page ob') (at ob' d') (access ob' d')"
      if "(ob', d') \<in> shared" "(ob', d') \<noteq> (ob, d)" for ob' d'
      unfolding m(3) by (rule without_page_shown[where f="space_shows s1", OF that(1) i that(2) views[OF that(1)]])
    show "unshared ?s" by (rule without_page_unshared[OF _ m(3)]) (use e(4) in \<open>simp add: placed_def\<close>)
  qed
  then show ?thesis using m(1) after by (simp add: pages_in_place_def)
qed

lemma page_words: "asked_word (map_request ob d rights) \<noteq> 0" "asked_word (Unmap f) \<noteq> 0"
  by (simp_all add: asked_word_def message_word_def map_request_def page_map_def)

text \<open>
  \<open>agentic_plat_map\<close> and \<open>agentic_plat_unmap\<close>. If the call to map works, the domain has exactly the
  access that the core asked for, as \<open>plat_do_map\<close> says. If the kernel refuses it, nothing has
  changed. The call to unmap always works, and then the domain has no access, as \<open>plat_do_unmap\<close>
  says. All other domains and objects keep the access they had. This lasts until the monitor's next
  call to map or unmap, whatever the other parties do.
\<close>

theorem map_as_assumed:
  assumes "pages_in_place g access" "(ob, d) \<in> shared" "rights AND 1 \<noteq> 0" "rights AND 2 \<noteq> 0 \<longrightarrow> writable ob"
    and "(g, g') \<in> tries aag U use mt (map_request ob d rights) ok"
  shows "if ok then pages_in_place g' (access(ob := (access ob)(d := rights))) else pages_in_place g' access"
  by (rule tries_cases(1)[OF assms(5), where P="\<lambda>g. pages_in_place g access", OF assms(1) page_words(1) still_step_placed still_step_placed])
     (use map_step[OF _ _ assms(2-4)] in blast)+

theorem unmap_as_assumed:
  assumes "pages_in_place g access" "(ob, d) \<in> shared"
    and "(g, g') \<in> tries aag U use mt (Unmap (frame ob d)) ok"
  shows "ok" and "pages_in_place g' (access(ob := (access ob)(d := 0)))"
proof -
  note t = tries_cases[OF assms(3), where P="\<lambda>g. pages_in_place g access"
      and Q="\<lambda>g. pages_in_place g (access(ob := (access ob)(d := 0)))", OF assms(1) page_words(2) still_step_placed still_step_placed]
  show ok: ok by (rule t(2)) (use unmap_step[OF _ _ assms(2)] in \<open>auto split: if_splits\<close>)
  show "pages_in_place g' (access(ob := (access ob)(d := 0)))"
    using t(1) unmap_step[OF _ _ assms(2)] ok by (auto split: if_splits)
qed

theorem access_lasts:
  "(g, g') \<in> (still_steps aag U use mt)\<^sup>* \<Longrightarrow> pages_in_place g access \<Longrightarrow> pages_in_place g' access"
  by (induct rule: rtrancl_induct) (blast intro: still_step_placed)+

end

section \<open>What a program of a domain sees\<close>

text \<open>
  \<open>ptable_lift\<close> and \<open>ptable_rights\<close> are l4v's own definitions of where the processor takes an address
  of a thread, and with which rights. Its machine runs programs with them (\<open>do_user_op\<close>). So the
  results above are about what the program of a domain can read and write.
\<close>

context Arch begin

lemma thread_view:
  assumes inv: "invs s" and t: "kheap s t = Some (TCB tcb)" "tcb_vtable tcb = ArchObjectCap (PageTableCap pt VSRootPT_T (Some (a, y)))"
    and root: "vspace_for_asid a s = Some pt"
  shows "ptable_lift t s x = map_option fst (leads (space_shows s a x) x)"
    and "ptable_rights t s x = (case leads (space_shows s a x) x of None \<Rightarrow> {} | Some (_, R) \<Rightarrow> R)"
proof -
  have "get_vspace_of_thread (kheap s) (arch_state s) t = pt"
    using t root by (simp add: get_vspace_of_thread_def)
  then show "ptable_lift t s x = map_option fst (leads (space_shows s a x) x)"
    and "ptable_rights t s x = (case leads (space_shows s a x) x of None \<Rightarrow> {} | Some (_, R) \<Rightarrow> R)"
    unfolding ptable_lift_def ptable_rights_def page_at_info shown_def leads_def root
    by (auto split: option.splits)
qed

end

context pages_planned begin

theorem program_access:
  assumes placed: "placed s access" and i: "(ob, d) \<in> shared" and inv: "invs s"
  shows "(\<exists>p. ptable_lift (thread d) s x = Some p \<and> p && ~~ mask pageBits = addrFromPPtr (page ob) \<and> ptable_rights (thread d) s x = R)
     \<longleftrightarrow> access ob d \<noteq> 0 \<and> same_page ARMSmallPage x (at ob d) \<and> R = page_access (access ob d)"
proof -
  have held: "space_held s d" "frame_held s ob d (access ob d)" using placed i unfolding placed_def by blast+
  then obtain pt tcb y where t: "kheap s (thread d) = Some (TCB tcb)" "tcb_vtable tcb = ArchObjectCap (PageTableCap pt VSRootPT_T (Some (number d, y)))"
      "roots s (number d) = Some pt" unfolding space_held_def by blast
  have "(\<exists>p. ptable_lift (thread d) s x = Some p \<and> p && ~~ mask pageBits = addrFromPPtr (page ob) \<and> ptable_rights (thread d) s x = R)
      \<longleftrightarrow> reaches (space_shows s (number d) x) (page ob) x R"
    unfolding thread_view[OF inv t] reaches_def by (cases "leads (space_shows s (number d) x) x") auto
  then show ?thesis using access_exact[OF placed i frame_aligned[OF inv held(2)]] by simp
qed

text \<open>
  A wipe is no call to the kernel. The monitor writes zeros through its own mapping, and the C proof
  shows that it writes them to the whole page. In l4v's machine there is one memory, and every
  mapping of a page leads to it. So all domains see the zeros. That caches and the TLB of the
  processor behave like this is an assumption (\<open>docs/spec/proofs.md\<close>).
\<close>

theorem wipe_seen_everywhere:
  assumes held: "placed s access" "(ob, d) \<in> shared" "invs s"
    and wiped: "\<And>p. p && ~~ mask pageBits = page ob \<Longrightarrow> underlying_memory (machine_state s) p = 0"
    and here: "ptable_lift (thread d) s x = Some p" "p && ~~ mask pageBits = addrFromPPtr (page ob)"
  shows "underlying_memory (machine_state s) (ptrFromPAddr p) = 0"
proof (rule wiped)
  show "ptrFromPAddr p && ~~ mask pageBits = page ob"
  proof -
    have al: "is_aligned (page ob) pageBits"
      by (rule frame_aligned[OF held(3)]) (use held(1,2) in \<open>auto simp: placed_def\<close>)
    have "ptrFromPAddr p = ptrFromPAddr (p && ~~ mask pageBits) + (p && mask pageBits)"
      by (simp add: ptrFromPAddr_def word_plus_and_or_coroll2 add.commute add.left_commute)
    then have "ptrFromPAddr p = page ob + (p && mask pageBits)" using here(2) by simp
    moreover have "p && mask pageBits < 2 ^ pageBits" by (rule and_mask_less') (simp add: pageBits_def)
    ultimately show ?thesis using is_aligned_add_helper[OF al] by metis
  qed
qed

end

section \<open>The conditions can hold\<close>

context Arch begin

text \<open>
  In the example state the monitor is about to map a page of a tool for the agent, to be read only,
  as it does when it gives the agent a buffer. The agent's own page is the only one that is mapped.
\<close>

lemma same_parts: "parts (monitor_at_work c) = parts agent_at_work"
  by (rule ext) (simp add: parts_def memory_part_def monitor_running_def tcb_cnode_map_def)

lemma agent_space: "roots agent_at_work 1 = Some agent_root"
proof -
  have low: "asid_low_bits_of 1 = 1" "asid_high_bits_of 1 = 0"
    by (simp_all add: asid_low_bits_of_def asid_high_bits_of_def asid_low_bits_def)
  show ?thesis
    by (simp add: vspace_for_asid_def entry_for_asid_def pool_for_asid_def entry_for_pool_def low tables
        pool_entries_def in_omonad obind_def)
qed

lemma only_agent_page:
  assumes "space_shows agent_at_work 1 x = Some i"
  shows "i = (addrFromPPtr agent_page, pageBitsForSize ARMHugePage, {}, vm_read_write)"
proof -
  have top: "0 < max_pt_level" by (simp add: levels)
  have walk: "pt_walk max_pt_level 0 agent_root x (ptes_of agent_at_work) =
      (if ucast (pt_index max_pt_level x) = (0 :: vs_index) then Some (2, agent_table) else Some (max_pt_level, agent_root))"
    using root_entry[of x] top
    by (subst pt_walk.simps) (simp add: in_omonad obind_def pptr_from_pte_def pte_base_addr_def
      table_places second_walk below_top)
  have types: "level_type max_pt_level = VSRootPT_T" "level_type 2 = NormalPT_T" by (simp_all add: level_type_def levels)
  have slot: "pt_lookup_slot agent_root x (ptes_of agent_at_work) =
      (if ucast (pt_index max_pt_level x) = (0 :: vs_index) then Some (2, pt_slot_offset 2 agent_table x)
       else Some (max_pt_level, pt_slot_offset max_pt_level agent_root x))"
    by (simp add: pt_lookup_slot_def pt_lookup_slot_from_level_def obind_def walk)
  have not_pool: "asid_pool_level \<noteq> 2"
  proof
    assume "asid_pool_level = 2"
    then have "max_pt_level = (2 :: vm_level) - 1" by (simp only: max_pt_level_def)
    then show False by (simp add: levels)
  qed
  have size: "pt_bits_left 2 = pageBitsForSize ARMHugePage"
    using not_pool by (simp add: pt_bits_left_def bit_simps levels)
  show ?thesis
    using assms root_entry[of x] second_entry[of x]
    unfolding shown_def agent_space page_at_def slot option.case
    by (simp add: types pte_info_def size not_pool split: if_split_asm)
qed

lemma tool_page_hidden: "\<not> reaches (space_shows agent_at_work 1 x) tool_page x R"
proof
  assume "reaches (space_shows agent_at_work 1 x) tool_page x R"
  then obtain i p where i: "space_shows agent_at_work 1 x = Some i" "leads (Some i) x = Some (p, R)"
      "p && ~~ mask pageBits = addrFromPPtr tool_page" unfolding reaches_def by (auto simp: leads_def split: option.splits)
  have p: "p = addrFromPPtr agent_page + (x && mask 30)"
    using i(2) unfolding only_agent_page[OF i(1)] by (simp add: leads_def bit_simps)
  have places': "addrFromPPtr agent_page = 0x40000000" "addrFromPPtr tool_page = 0xC000"
    by (simp_all add: places addrFromPPtr_def pptrBaseOffset_def pptrBase_def paddrBase_def)
  have "x && mask 30 < 2 ^ 30" by (rule and_mask_less') simp
  then have "p = 0x40000000 || (x && mask 30)"
    unfolding p places' by (rule is_aligned_add_or[rotated]) (simp add: is_aligned_def)
  then have "(p && ~~ mask pageBits) !! 30" by (simp add: word_ops_nth_size word_size neg_mask_test_bit pageBits_def nth_ucast)
  then show False unfolding i(3) places' by simp
qed

text \<open>This holds while the monitor makes any call on its list, and whatever number the page's object has.\<close>

lemma example_pages:
  assumes listed: "listed example_use c"
  defines "g \<equiv> ((call_context c, monitor_at_work c), KernelMode, Some (call_event c))"
  shows "pages_planned {Agent} example_use (\<lambda>_ :: unit. 1) (\<lambda>_. 9) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) {(ob, ())}"
    and "pages_planned.pages_in_place example {Agent} example_use monitor_cnode 4 monitor_thread (\<lambda>_ :: unit. 1) (\<lambda>_. 9)
      (\<lambda>_. agent_thread) (\<lambda>_. Agent) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) (\<lambda>_. False) {(ob, ())} g (\<lambda>_ _. 0)"
proof -
  show planned: "pages_planned {Agent} example_use (\<lambda>_ :: unit. 1) (\<lambda>_. 9) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) {(ob, ())}"
    by unfold_locales (simp_all add: example_use_def inj_on_def)
  then interpret ex: pages_planned example "{Agent}" example_use monitor_cnode 4 monitor_thread "\<lambda>_ :: unit. 1" "\<lambda>_. 9"
    "\<lambda>_. agent_thread" "\<lambda>_. Agent" "\<lambda>_ _. 8" "\<lambda>_ _. 0x40000000" "\<lambda>_. tool_page" "\<lambda>_. False" "{(ob, ())}" .
  note w = monitor_call_witness(1)[OF listed]
  have "AARCH64_A.arm_asid_table (arch_state (monitor_at_work c)) = AARCH64_A.arm_asid_table (arch_state agent_at_work)" by simp
  note same = parts_tables[OF same_parts this]
  have nodes: "agent_cnode \<in> domain_cnodes example_use monitor_cnode 4 (monitor_at_work c)"
    by (auto simp: domain_cnodes_def example_use_def example_places monitor_slots intro!: exI[of _ "4 :: cptr"])
  have space: "ex.space_held (monitor_at_work c) d" for d
    unfolding ex.space_held_def same
    using agent_space nodes fun_cong[OF same(2), of 1]
    by (auto simp: example_places monitor_slots root_cap_def kinds agent_tcb_def default_tcb_def intro!: image_eqI[OF _ nodes])
  have frame: "ex.frame_held (monitor_at_work c) ob () 0"
    unfolding ex.frame_held_def by (simp add: example_places monitor_slots tool_page_cap_def)
  have hidden: "ex.access_shown (space_shows (monitor_at_work c) 1) tool_page (0x40000000 :: vspace_ref) 0"
    unfolding ex.access_shown_def same using tool_page_hidden by simp
  have "ex.placed (monitor_at_work c) (\<lambda>_ _. 0)"
    unfolding ex.placed_def
  proof (intro conjI allI ballI)
    show "ex.space_held (monitor_at_work c) d" for d by (rule space)
    show "ex.unshared (monitor_at_work c)" by (simp add: ex.unshared_def)
  next
    fix x :: "32 word \<times> unit" assume "x \<in> {(ob, ())}"
    then have x: "x = (ob, ())" by simp
    show "case x of (y, d) \<Rightarrow> ex.frame_held (monitor_at_work c) y d 0
        \<and> ex.access_shown (space_shows (monitor_at_work c) 1) tool_page 0x40000000 0"
      unfolding x prod.case using frame hidden by blast
  qed
  then show "ex.pages_in_place g (\<lambda>_ _. 0)" unfolding ex.pages_in_place_def using w by (simp add: g_def)
qed

theorem memory_witness:
  fixes c defines "c \<equiv> page_map 8 9 0x40000000 1"
  defines "g \<equiv> ((call_context c, monitor_at_work c), KernelMode, Some (call_event c))"
  shows "pages_planned {Agent} example_use (\<lambda>_ :: unit. 1) (\<lambda>_. 9) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) {(0, ())}"
    and "pages_planned.pages_in_place example {Agent} example_use monitor_cnode 4 monitor_thread (\<lambda>_ :: unit. 1) (\<lambda>_. 9)
      (\<lambda>_. agent_thread) (\<lambda>_. Agent) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) (\<lambda>_. False) {(0, ())} g (\<lambda>_ _. 0)"
    and "listed example_use c" and "c = pages_planned.map_request (\<lambda>_ :: unit. 9) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) 0 () 1"
proof -
  show listed: "listed example_use c" by (simp add: c_def page_map_def example_use_def)
  show planned: "pages_planned {Agent} example_use (\<lambda>_ :: unit. 1) (\<lambda>_. 9) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) {(0, ())}"
    by (rule example_pages(1)[OF listed])
  show "c = pages_planned.map_request (\<lambda>_ :: unit. 9) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) 0 () 1"
    by (simp add: c_def pages_planned.map_request_def[OF planned])
  show "pages_planned.pages_in_place example {Agent} example_use monitor_cnode 4 monitor_thread (\<lambda>_ :: unit. 1) (\<lambda>_. 9)
      (\<lambda>_. agent_thread) (\<lambda>_. Agent) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) (\<lambda>_. False) {(0, ())} g (\<lambda>_ _. 0)"
    unfolding g_def by (rule example_pages(2)[OF listed])
qed

end

end
