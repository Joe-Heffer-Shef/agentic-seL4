(*
 * What happens to a call that waits while its caller is suspended: the caller makes it again.
 *
 * Proved from seL4's abstract specification, for issue 120.
 *)

theory Agentic_Call_Again
  imports Agentic_Suspend
begin

section \<open>A call that is made again\<close>

text \<open>
  A domain that is suspended while its call waits, for the server to take it or to answer it, makes
  the same call again once it is resumed. The kernel keeps the thread's registers, and when the
  thread runs again it sets the program counter back to the instruction that made the call.
  So a server can receive a call twice, and the servers' request numbers are there for that.
\<close>

definition saved_context :: "obj_ref \<Rightarrow> 'z::state_ext state \<Rightarrow> user_context option" where
  "saved_context t s = map_option (arch_tcb_context_get \<circ> tcb_arch) (get_tcb t s)"

context Arch begin

lemma context_state [wp]: "set_thread_state t ts \<lbrace>\<lambda>s. P (saved_context x s)\<rbrace>"
  unfolding set_thread_state_def set_thread_state_act_def set_scheduler_action_def
  by (wpsimp wp: set_object_wp simp: saved_context_def get_tcb_def split: option.splits kernel_object.splits)

lemma context_plain [simp]:
  "saved_context t (cdt_update a s) = saved_context t s"
  "saved_context t (is_original_cap_update b s) = saved_context t s"
  "saved_context t (scheduler_action_update c s) = saved_context t s"
  "saved_context t (ready_queues_update d s) = saved_context t s"
  "saved_context t (cur_thread_update e s) = saved_context t s"
  "saved_context t (machine_state_update f s) = saved_context t s"
  "saved_context t (interrupt_states_update g s) = saved_context t s"
  by (simp_all add: saved_context_def get_tcb_def)

lemma context_exst [simp]: "saved_context t (exst_update h s) = saved_context t s" "saved_context t (trans_state w s) = saved_context t s"
  by (simp_all add: saved_context_def get_tcb_def)

lemma context_bound [wp]: "set_bound_notification t n \<lbrace>\<lambda>s. P (saved_context x s)\<rbrace>"
  unfolding set_bound_notification_def
  by (wpsimp wp: set_object_wp simp: saved_context_def get_tcb_def split: option.splits kernel_object.splits)

lemma context_lists [wp]: "do_extended_op f \<lbrace>\<lambda>s. P (saved_context x s)\<rbrace>"
  by (wpsimp wp: dxo_wp_weak)

lemma context_thread_set:
  assumes "\<And>tcb. tcb_arch (f tcb) = tcb_arch tcb"
  shows "thread_set f t \<lbrace>\<lambda>s. P (saved_context x s)\<rbrace>"
  unfolding thread_set_def
  by (wpsimp wp: set_object_wp simp: saved_context_def get_tcb_def assms split: option.splits kernel_object.splits)

lemma context_fault [wp]: "thread_set (tcb_fault_update f) t \<lbrace>\<lambda>s. P (saved_context x s)\<rbrace>"
  by (rule context_thread_set) simp

lemma context_simple_ko [wp]:
  "set_simple_ko kernel_object.Endpoint p v \<lbrace>\<lambda>s. P (saved_context x s)\<rbrace>"
  "set_simple_ko kernel_object.Notification p w \<lbrace>\<lambda>s. P (saved_context x s)\<rbrace>"
  unfolding set_simple_ko_def
  by (wpsimp wp: set_object_wp get_object_wp, auto simp: saved_context_def get_tcb_def obj_at_def a_type_def
        split: option.splits kernel_object.splits if_splits)+

lemma context_set_cap [wp]: "set_cap c p \<lbrace>\<lambda>s. P (saved_context x s)\<rbrace>"
  unfolding set_cap_def
  by (wpsimp wp: set_object_wp get_object_wp) (auto simp: saved_context_def get_tcb_def obj_at_def)

crunch cancel_ipc, possible_switch_to, tcb_sched_action
  for context_kept [wp]: "\<lambda>s. P (saved_context x s)"
  (wp: crunch_wps dxo_wp_weak context_thread_set simp: crunch_simps ignore: thread_set set_simple_ko)

text \<open>Only the thread itself gets to \<open>Running\<close>, when it is scheduled. Cancelling its call does not do that.\<close>

lemma state_not_running:
  "\<lbrace>\<lambda>s. st_tcb_at (\<lambda>ts. ts \<noteq> Running) t s \<and> ts \<noteq> Running\<rbrace> set_thread_state u ts \<lbrace>\<lambda>_. st_tcb_at (\<lambda>ts. ts \<noteq> Running) t\<rbrace>"
  by (wpsimp wp: sts_st_tcb_at_cases)

lemma one_delete_not_running: "\<lbrace>st_tcb_at (\<lambda>ts. ts \<noteq> Running) t\<rbrace> cap_delete_one p \<lbrace>\<lambda>_. st_tcb_at (\<lambda>ts. ts \<noteq> Running) t\<rbrace>"
proof -
  have cap: "\<lbrace>st_tcb_at (\<lambda>ts. ts \<noteq> Running) t\<rbrace> fast_finalise cap final \<lbrace>\<lambda>_. st_tcb_at (\<lambda>ts. ts \<noteq> Running) t\<rbrace>" for cap final
    by (cases cap; simp add: cancel_all_ipc_def cancel_all_signals_def unbind_maybe_notification_def;
        wpsimp wp: mapM_x_wp' state_not_running get_simple_ko_wp hoare_drop_imps hoare_vcg_all_lift simp: get_ep_queue_def)
  show ?thesis unfolding cap_delete_one_def unless_def by (wpsimp wp: cap hoare_drop_imps get_cap_wp)
qed

lemma cancelled_not_running:
  "\<lbrace>st_tcb_at (\<lambda>ts. ts \<noteq> Running) t\<rbrace> cancel_ipc t \<lbrace>\<lambda>_. st_tcb_at (\<lambda>ts. ts \<noteq> Running) t\<rbrace>"
  unfolding cancel_ipc_def blocked_cancel_ipc_def cancel_signal_def reply_cancel_ipc_def
  by (wpsimp wp: state_not_running one_delete_not_running thread_set_no_change_tcb_state hoare_drop_imps gts_wp
      simp: get_blocking_object_def get_ep_queue_def)

theorem suspending_keeps_the_call:
  "\<lbrace>\<lambda>s. saved_context t s = Some ctxt \<and> st_tcb_at (\<lambda>ts. ts \<noteq> Running) t s\<rbrace> suspend t \<lbrace>\<lambda>_ s. saved_context t s = Some ctxt\<rbrace>"
  unfolding suspend_def
  apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. saved_context t s = Some ctxt \<and> st_tcb_at (\<lambda>ts. ts \<noteq> Running) t s"])
   apply (rule hoare_vcg_conj_lift[OF cancel_ipc_context_kept cancelled_not_running])
  apply (simp only: K_bind_def)
  apply (rule bind_wp_fwd[where Q'="\<lambda>state s. saved_context t s = Some ctxt \<and> state \<noteq> Running"])
   apply (wpsimp wp: gts_wp simp: pred_tcb_at_def obj_at_def)
  apply (rename_tac state, case_tac "state = Running", simp)
  apply (wpsimp simp: tcb_sched_action_def set_tcb_queue_def get_tcb_queue_def)
  done

theorem resuming_keeps_the_call:
  "\<lbrace>\<lambda>s. saved_context t s = Some ctxt\<rbrace> restart t \<lbrace>\<lambda>_ s. saved_context t s = Some ctxt\<rbrace>"
  unfolding restart_def setup_reply_master_def by (wpsimp wp: hoare_drop_imps gts_wp get_cap_wp)

lemma set_context:
  "\<lbrace>\<lambda>s. st_tcb_at P t s \<and> saved_context t s = Some c\<rbrace> as_user t (setNextPC pc)
   \<lbrace>\<lambda>_ s. st_tcb_at P t s \<and> saved_context t s = (case c of UserContext fpu regs \<Rightarrow> Some (UserContext fpu (regs(NextIP := pc))))\<rbrace>"
  unfolding as_user_def setNextPC_def
  apply (wpsimp wp: set_object_wp)
  apply (clarsimp simp: saved_context_def get_tcb_def pred_tcb_at_def obj_at_def setRegister_def simpler_modify_def
      arch_tcb_context_set_def arch_tcb_context_get_def split: option.splits kernel_object.splits user_context.splits)
  done

lemma get_context:
  "\<lbrace>\<lambda>s. Q s \<and> saved_context t s = Some (UserContext fpu regs)\<rbrace> as_user t getRestartPC \<lbrace>\<lambda>pc s. pc = regs FaultIP \<and> Q s \<and> saved_context t s = Some (UserContext fpu regs)\<rbrace>"
proof -
  have pc: "\<lbrace>\<lambda>s. saved_context t s = Some (UserContext fpu regs)\<rbrace> as_user t getRestartPC \<lbrace>\<lambda>pc s. pc = regs FaultIP\<rbrace>"
    unfolding as_user_def getRestartPC_def
    by (wpsimp wp: set_object_wp) (clarsimp simp: saved_context_def get_tcb_def getRegister_def simpler_gets_def)
  have same: "as_user t getRestartPC \<lbrace>P\<rbrace>" for P :: "'z::state_ext state \<Rightarrow> bool"
    unfolding getRestartPC_def by (rule user_getreg_inv)
  show ?thesis by (rule hoare_weaken_pre, rule hoare_vcg_conj_lift[OF pc same]) simp
qed

theorem call_made_again:
  "\<lbrace>\<lambda>s. cur_thread s = t \<and> st_tcb_at ((=) Restart) t s \<and> saved_context t s = Some (UserContext fpu regs)\<rbrace> activate_thread
   \<lbrace>\<lambda>_ s. st_tcb_at ((=) Running) t s \<and> saved_context t s = Some (UserContext fpu (regs(NextIP := regs FaultIP)))\<rbrace>"
  unfolding activate_thread_def
  apply (rule bind_wp_fwd[where Q'="\<lambda>u s. u = t \<and> st_tcb_at ((=) Restart) t s \<and> saved_context t s = Some (UserContext fpu regs)"])
   apply wpsimp
  apply (rename_tac u)
  apply (rule_tac Q'="\<lambda>ts s. u = t \<and> ts = Restart \<and> st_tcb_at ((=) Restart) t s \<and> saved_context t s = Some (UserContext fpu regs)" in bind_wp_fwd)
   apply (wpsimp wp: gts_wp, clarsimp simp: pred_tcb_at_def obj_at_def)
  apply (rename_tac ts)
  apply (rule_tac S="u = t \<and> ts = Restart" in hoare_gen_asm_spec, simp)
  apply simp
  apply (rule bind_wp_fwd, rule hoare_weaken_pre, rule get_context[where Q="st_tcb_at ((=) Restart) t" and fpu=fpu and regs=regs], simp)
  apply (rename_tac pc, case_tac "pc \<noteq> regs FaultIP", simp)
  apply simp
  apply (rule bind_wp_fwd, rule hoare_weaken_pre, rule set_context[where P="(=) Restart" and c="UserContext fpu regs"], simp)
  apply (wpsimp wp: sts_st_tcb_at_cases simp: fun_upd_def)
  done

end

end
