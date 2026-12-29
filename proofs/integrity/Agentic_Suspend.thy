(*
 * What seL4 does when the monitor suspends or resumes a domain's thread.
 *
 * THM-17 assumes that suspending a domain stops it, lets every other domain run on, and never
 * fails (plat_do_suspend and plat_can_stop in proofs/refinement/Agentic_C_Plat.thy). This theory
 * proves that of seL4's abstract specification. For issue 120.
 *)

theory Agentic_Suspend
  imports Agentic_Monitor_Plan
begin

section \<open>The state of every thread\<close>

definition states :: "det_state \<Rightarrow> obj_ref \<Rightarrow> thread_state option" where
  "states s t = map_option tcb_state (get_tcb t s)"

lemma states_st: "st_tcb_at Q t s \<longleftrightarrow> (\<exists>x. states s t = Some x \<and> Q x)"
  by (auto simp: states_def st_tcb_at_def obj_at_def get_tcb_def split: option.splits kernel_object.splits)

lemma states_lift:
  fixes f :: "(det_state, 'r) nondet_monad"
  assumes "\<And>P Q t. f \<lbrace>\<lambda>s. P (st_tcb_at Q t s)\<rbrace>"
  shows "f \<lbrace>\<lambda>s. P (states s)\<rbrace>"
proof (rule validI)
  fix s r s' assume p: "P (states s)" and step: "(r, s') \<in> fst (f s)"
  have same: "st_tcb_at Q t s' = st_tcb_at Q t s" for Q t by (rule use_valid[OF step assms refl])
  have "states s' t = states s t" for t
    using same[of \<top> t] same[of "(=) (the (states s t))" t] unfolding states_st by auto
  then show "P (states s')" using p by (metis ext)
qed

lemma states_kheap: "kheap s' = kheap s \<Longrightarrow> states s' = states s"
  by (rule ext) (simp add: states_def get_tcb_def)

lemma set_state [wp]: "\<lbrace>\<lambda>s. P ((states s)(t \<mapsto> x))\<rbrace> set_thread_state t x \<lbrace>\<lambda>_ s. P (states s)\<rbrace>"
proof -
  have act: "set_thread_state_act t \<lbrace>\<lambda>s. P (states s)\<rbrace>"
    by (rule states_lift) wp
  show ?thesis unfolding set_thread_state_def
    apply (wpsimp wp: act set_object_wp)
    apply (erule rsubst[where P=P])
    apply (rule ext, simp add: states_def get_tcb_def)
    done
qed

lemma states_lift_simple:
  fixes f :: "(det_state, 'r) nondet_monad"
  assumes "\<And>Q t. f \<lbrace>st_tcb_at Q t\<rbrace>" "\<And>P T t. f \<lbrace>\<lambda>s. P (typ_at T t s)\<rbrace>"
  shows "f \<lbrace>\<lambda>s. P (states s)\<rbrace>"
proof (rule validI)
  fix s r s' assume p: "P (states s)" and step: "(r, s') \<in> fst (f s)"
  have "states s' t = states s t" for t
  proof (cases "states s t")
    case (Some y)
    then have "st_tcb_at ((=) y) t s" by (simp add: states_st)
    from use_valid[OF step assms(1) this] Some show ?thesis by (auto simp: states_st)
  next
    case None
    then have "\<not> tcb_at t s" by (auto simp: states_def tcb_at_def)
    then have "\<not> tcb_at t s'" unfolding tcb_at_typ by (rule use_valid[OF step assms(2)])
    with None show ?thesis by (auto simp: states_def tcb_at_def)
  qed
  then show "P (states s')" using p by (metis ext)
qed

lemma steady_states [wp]:
  "as_user r g \<lbrace>\<lambda>s. P (states s)\<rbrace>"
  "set_mrs r buf msg \<lbrace>\<lambda>s. P (states s)\<rbrace>"
  "set_cap c p \<lbrace>\<lambda>s. P (states s)\<rbrace>"
  "tcb_sched_action act r \<lbrace>\<lambda>s. P (states s)\<rbrace>"
  "possible_switch_to r \<lbrace>\<lambda>s. P (states s)\<rbrace>"
  "set_simple_ko C r (e :: 'k) \<lbrace>\<lambda>s. P (states s)\<rbrace>"
  "do_machine_op m \<lbrace>\<lambda>s. P (states s)\<rbrace>"
  "empty_slot slot info \<lbrace>\<lambda>s. P (states s)\<rbrace>"
         apply (rule states_lift, wp)+
  apply (rule states_lift_simple; wp)
  done

lemma fault_states [wp]: "thread_set (tcb_fault_update g) r \<lbrace>\<lambda>s. P (states s)\<rbrace>"
  by (rule states_lift, rule thread_set_no_change_tcb_pred, simp add: tcb_to_itcb_def)

lemma reply_states [wp]: "reply_from_kernel r x \<lbrace>\<lambda>s. P (states s)\<rbrace>"
  unfolding reply_from_kernel_def set_message_info_def by (wpsimp simp: split_def)

section \<open>What cancelling, suspending and resuming do to the states\<close>

lemma delete_reply_states:
  "\<lbrace>\<lambda>s. P (states s) \<and> (\<exists>r m R. caps_of_state s slot = Some (ReplyCap r m R))\<rbrace>
   cap_delete_one slot \<lbrace>\<lambda>_ s. P (states s)\<rbrace>"
  unfolding cap_delete_one_def
  apply (rule bind_wp[OF _ get_cap_sp])
  apply (rule_tac S="\<exists>r m R. cap = ReplyCap r m R" in hoare_gen_asm_spec)
   apply (clarsimp simp: cte_wp_at_caps_of_state)
  apply clarsimp
  apply (wpsimp simp: is_final_cap_def)
  done

lemma cancel_states:
  "\<lbrace>\<lambda>s. P ((states s)(t \<mapsto> Structures_A.Inactive)) \<and> P (states s) \<and> invs s \<and> tcb_at t s\<rbrace>
   cancel_ipc t \<lbrace>\<lambda>_ s. P (states s)\<rbrace>"
proof -
  have reply: "\<lbrace>\<lambda>s. P (states s) \<and> invs s \<and> tcb_at t s\<rbrace> reply_cancel_ipc t \<lbrace>\<lambda>_ s. P (states s)\<rbrace>"
    unfolding reply_cancel_ipc_def
    apply (wp delete_reply_states)
     apply (rule hoare_strengthen_post[where Q'="\<lambda>_ s. P (states s) \<and> invs s \<and> tcb_at t s"])
      apply (wp thread_set_tcb_fault_reset_invs)
     apply clarsimp
     apply (frule (1) reply_cap_descends_from_master0)
     apply fastforce
    apply simp
    done
  show ?thesis
    unfolding cancel_ipc_def blocked_cancel_ipc_def cancel_signal_def
    by (wpsimp wp: reply gts_wp hoare_drop_imps) (auto simp: fun_upd_def)
qed

lemma suspend_states:
  "\<lbrace>\<lambda>s. P ((states s)(t \<mapsto> Structures_A.Inactive)) \<and> invs s \<and> tcb_at t s\<rbrace> suspend t \<lbrace>\<lambda>_ s. P (states s)\<rbrace>"
  unfolding suspend_def update_restart_pc_def
  by (wpsimp wp: hoare_drop_imps cancel_states[where P="\<lambda>f. P (f(t \<mapsto> Structures_A.Inactive))"])

text \<open>Resuming a thread that already runs, or can run, does nothing.\<close>

definition resumed :: "obj_ref \<Rightarrow> (obj_ref \<Rightarrow> thread_state option) \<Rightarrow> obj_ref \<Rightarrow> thread_state option" where
  "resumed t f = (case f t of Some x \<Rightarrow> if runnable x \<or> idle x then f else f(t \<mapsto> Structures_A.Restart) | None \<Rightarrow> f)"

lemma restart_states:
  "\<lbrace>\<lambda>s. P (resumed t (states s)) \<and> invs s \<and> tcb_at t s\<rbrace> restart t \<lbrace>\<lambda>_ s. P (states s)\<rbrace>"
proof -
  have original: "set_original p b \<lbrace>\<lambda>s. P (states s)\<rbrace>" for P p b
    unfolding set_original_def by wp (erule rsubst[where P=P], rule states_kheap, simp)
  have master: "setup_reply_master t \<lbrace>\<lambda>s. P (states s)\<rbrace>" for P
    unfolding setup_reply_master_def by (wpsimp wp: original get_cap_wp)
  show ?thesis unfolding restart_def
    apply (rule bind_wp[OF _ gts_sp])
    apply (rename_tac y, case_tac "\<not> runnable y \<and> \<not> idle y")
     apply (simp only: when_def if_True fun_app_def simp_thms)
     apply (rule hoare_weaken_pre)
      apply (wp master cancel_states[where P="\<lambda>f. P (f(t \<mapsto> Structures_A.Restart))"])
     apply (clarsimp simp: resumed_def states_st)
    apply (simp only: when_def if_False fun_app_def)
    apply wp
    apply (clarsimp simp: resumed_def states_st)
    done
qed

section \<open>Choosing the next thread\<close>

context Arch begin

crunch arch_switch_to_thread, arch_switch_to_idle_thread, arch_activate_idle_thread
  for its_states: "\<lambda>s :: det_state. P (st_tcb_at Q t s)"
  (wp: crunch_wps simp: crunch_simps)

end

crunch Schedule_A.schedule
  for its_states: "\<lambda>s :: det_state. P (st_tcb_at Q t s)"
  (wp: crunch_wps dxo_wp_weak Arch.arch_switch_to_thread_its_states
     Arch.arch_switch_to_idle_thread_its_states simp: crunch_simps)

lemmas schedule_states [wp] = states_lift[OF schedule_its_states]

text \<open>
  A thread that is to run after a call or a resume is in the state \<open>Restart\<close>. When its turn comes,
  the kernel changes that to \<open>Running\<close>. \<open>same_but_for_turns\<close> allows for this.
\<close>

definition same_but_for_turns :: "(obj_ref \<Rightarrow> thread_state option) \<Rightarrow> (obj_ref \<Rightarrow> thread_state option) \<Rightarrow> bool" where
  "same_but_for_turns f g \<longleftrightarrow>
     (\<forall>t. g t = f t \<or> f t = Some Structures_A.Restart \<and> g t = Some Structures_A.Running)"

lemma activate_states:
  "\<lbrace>\<lambda>s. states s = f\<rbrace> activate_thread \<lbrace>\<lambda>_ s. same_but_for_turns f (states s)\<rbrace>"
  unfolding activate_thread_def
  apply (wpsimp wp: states_lift[OF Arch.arch_activate_idle_thread_its_states] gts_wp)
  apply (auto simp: same_but_for_turns_def states_st)
  done


section \<open>The answer to the call\<close>

text \<open>
  The kernel answers in the registers of the thread that called. The word about the message has
  the result: seL4's library returns bits 12 and up, and 0 there is \<open>seL4_NoError\<close>.
\<close>

definition answered :: "obj_ref \<Rightarrow> machine_word \<Rightarrow> det_state \<Rightarrow> bool" where
  "answered t w s \<longleftrightarrow> (\<exists>r. registers_in t s = Some r \<and> r AARCH64_A.msg_info_register = w)"

lemma answer_lift: "(\<And>P. f \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>) \<Longrightarrow> f \<lbrace>answered t w\<rbrace>"
  unfolding answered_def .

lemma set_info_answers:
  "\<lbrace>\<top>\<rbrace> set_message_info t i \<lbrace>\<lambda>_. answered t (message_info_to_data i)\<rbrace>"
  unfolding set_message_info_def as_user_def answered_def
  apply (wpsimp wp: set_object_wp simp: split_def)
  apply (clarsimp simp: registers_in_def get_tcb_def AARCH64.setRegister_def AARCH64_A.arch_tcb_get_registers_def
      AARCH64_A.arch_tcb_context_set_def AARCH64_A.arch_tcb_context_get_def select_f_def in_monad
      modify_def get_def put_def bind_def AARCH64.user_context.sel split: AARCH64.user_context.splits)
  done

lemma set_no_words: "\<lbrace>\<top>\<rbrace> set_mrs t buf [] \<lbrace>\<lambda>n _. n = 0\<rbrace>"
  unfolding set_mrs_def by (wpsimp wp: hoare_vcg_prop simp: AARCH64_A.nat_to_len_def split_del: if_split)

lemma reply_answers: "\<lbrace>\<top>\<rbrace> reply_from_kernel t (0, []) \<lbrace>\<lambda>_. answered t 0\<rbrace>"
  unfolding reply_from_kernel_def
  apply (simp add: split_def)
  apply (rule bind_wp_fwd[where Q'="\<top>\<top>"], wp)
  apply (rule bind_wp_fwd[where Q'="\<top>\<top>"], wp)
  apply (rule bind_wp_fwd[OF set_no_words[THEN hoare_weaken_pre]], simp)
  apply (rename_tac n, case_tac "n = 0"; simp)
  apply (rule hoare_strengthen_post[OF set_info_answers])
  apply simp
  done

context Arch begin

lemma as_user_fpu_registers: "as_user r (setFPUState f) \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding as_user_def setFPUState_def
  apply (wpsimp wp: set_object_registers simp: split_def)
  apply (auto simp: registers_in_def get_tcb_def arch_tcb_get_registers_def arch_tcb_context_set_def
      arch_tcb_context_get_def select_f_def in_monad modify_def get_def put_def bind_def split: user_context.splits)
  done

lemma read_fpu_registers: "as_user r getFPUState \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  by (rule as_user_inv) (wpsimp simp: getFPUState_def)

lemma arch_thread_set_registers:
  assumes "\<And>a. arch_tcb_get_registers (f a) = arch_tcb_get_registers a"
  shows "arch_thread_set f r \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding arch_thread_set_def by (wpsimp wp: set_object_registers simp: assms) (simp add: registers_in_def)

lemma set_vcpu_registers: "set_vcpu v c \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding set_vcpu_def
  apply (wpsimp wp: set_object_wp_strong)
  apply (erule rsubst[where P=P])
  apply (auto simp: registers_in_def get_tcb_def obj_at_def a_type_def split: kernel_object.splits if_splits)
  done

lemma set_asid_pool_registers: "set_asid_pool p ap \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding set_asid_pool_def
  by (wpsimp wp: set_object_registers get_object_wp) (auto simp: registers_in_def get_tcb_def obj_at_def in_omonad)

lemma switch_fpu_registers: "switch_local_fpu_owner x \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding switch_local_fpu_owner_def set_arm_current_fpu_owner_def save_fpu_state_def load_fpu_state_def maybeM_def
  by (wpsimp wp: as_user_fpu_registers read_fpu_registers arch_thread_set_registers memory_registers
      simp: kept_registers arch_tcb_get_registers_def)

crunch arch_prepare_next_domain, arch_switch_to_thread, arch_switch_to_idle_thread, arch_activate_idle_thread
  for its_registers: "\<lambda>s. P (registers_in t s)"
  (wp: crunch_wps switch_fpu_registers set_vcpu_registers set_asid_pool_registers memory_registers
   simp: crunch_simps kept_registers)

end

crunch Schedule_A.schedule
  for its_registers: "\<lambda>s. P (registers_in t s)"
  (wp: crunch_wps dxo_wp_weak Arch.arch_prepare_next_domain_its_registers Arch.arch_switch_to_thread_its_registers
     Arch.arch_switch_to_idle_thread_its_registers simp: crunch_simps kept_registers get_tcb_queue_def)

lemma activate_registers:
  "\<lbrace>\<lambda>s. answered t w s \<and> (\<exists>x. states s t = Some x \<and> x \<noteq> Structures_A.Restart)\<rbrace>
   activate_thread \<lbrace>\<lambda>_. answered t w\<rbrace>"
  unfolding activate_thread_def
  apply (rule bind_wp[OF _ gets_sp])
  apply (rule bind_wp[OF _ gts_sp])
  apply (rename_tac r x)
  apply (rule_tac S="r = t \<longrightarrow> x \<noteq> Structures_A.Restart" in hoare_gen_asm_spec)
   apply (auto simp: states_st)[1]
  apply (rule hoare_weaken_pre)
   apply (rule answer_lift)
   apply (case_tac x; simp)
          apply (wp as_user_registers set_thread_state_registers Arch.arch_activate_idle_thread_its_registers | simp)+
  done

section \<open>One call to suspend or resume\<close>

fun on_thread :: "kernel_call \<Rightarrow> cptr \<Rightarrow> obj_ref \<Rightarrow> tcb_invocation \<Rightarrow> bool" where
  "on_thread (Suspend p) q x i \<longleftrightarrow> p = q \<and> i = tcb_invocation.Suspend x"
| "on_thread (Resume p) q x i \<longleftrightarrow> p = q \<and> i = tcb_invocation.Resume x"
| "on_thread _ _ _ _ \<longleftrightarrow> False"

lemma thread_look_up:
  assumes own: "caps_of_state st (cur_thread st, tcb_cnode_index 0) = Some (own_cspace cn bits)"
    and bits: "tcb_at (cur_thread st) st" "0 < bits" "bits < 64" "p < 2 ^ bits"
    and cap: "caps_of_state st (cn, place bits p) = Some cap"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> look_up (cur_thread st) info (to_bl p) \<lbrace>\<lambda>r s. s = st \<and> fst (snd r) = cap\<rbrace>, -"
  unfolding look_up_def fun_app_def cap_fault_on_failure_def validE_R_def
  apply (rule bindE_wp_fwd)
   apply (rule handleE'_wp[where F="\<lambda>_ _. True" and Q="\<lambda>r s. s = st \<and> r = (cap, (cn, place bits p))"], wpsimp)
   apply (rule hoare_strengthen_postE, rule slot_lookup(1)[OF own bits cap], assumption, simp)
  apply (rule known(2), simp)
  apply (wpsimp wp: hoare_drop_imps)
  done

lemma thread_decode:
  "\<lbrace>\<lambda>s. s = st\<rbrace> decode_invocation 11 args ptr slot (ThreadCap x) extra
     \<lbrace>\<lambda>i s. s = st \<and> i = InvokeTCB (tcb_invocation.Suspend x)\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
  "\<lbrace>\<lambda>s. s = st\<rbrace> decode_invocation 12 args ptr slot (ThreadCap x) extra
     \<lbrace>\<lambda>i s. s = st \<and> i = InvokeTCB (tcb_invocation.Resume x)\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
  by (simp_all add: decode_invocation_def decode_tcb_invocation_def kinds liftME_def validE_def valid_def
        returnOk_def return_def bindE_def bind_def lift_def)

text \<open>The kernel finds the thread, and nothing in the call can be refused.\<close>

lemma thread_request:
  assumes own: "caps_of_state st (cur_thread st, tcb_cnode_index 0) = Some (own_cspace cn bits)"
    and bits: "tcb_at (cur_thread st) st" "0 < bits" "bits < 64" "p < 2 ^ bits"
    and cap: "caps_of_state st (cn, place bits p) = Some (ThreadCap x)"
    and c: "carries c st" "on_thread c p x i"
  shows "finds_capabilities st"
    and "message info ptr st \<Longrightarrow> (Inr found, st) \<in> fst (look_up (cur_thread st) info ptr st)
      \<Longrightarrow> \<lbrace>\<lambda>s. s = st\<rbrace> decode (cur_thread st) info ptr found \<lbrace>\<lambda>j s. s = st \<and> j = InvokeTCB i\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof -
  obtain kind where kind: "sends c = (p, kind, [], [])" "has_message c"
      "kind = 11 \<and> i = tcb_invocation.Suspend x \<or> kind = 12 \<and> i = tcb_invocation.Resume x"
    using c(2) by (cases c) (auto simp: has_message_def)
  show "finds_capabilities st"
    by (rule request_found(1)[OF own bits(1-3) c(1) kind(2,1)]) (use bits(4) cap in auto)
  assume m: "message info ptr st" and f: "(Inr found, st) \<in> fst (look_up (cur_thread st) info ptr st)"
  have regs: "register_of st AARCH64_A.cap_register = p"
      "register_of st AARCH64_A.msg_info_register = message_word kind [] []"
    using c(1) kind(2) unfolding carries_def has_message_def kind(1) by auto
  have info: "mi_label info = kind" "ptr = to_bl p"
    using message_read[OF m] regs word_about_message(1)[OF kind(1)] by simp_all
  obtain slot extra buf where found: "found = (slot, ThreadCap x, extra, buf)"
    using use_validE_R[OF f thread_look_up[OF own bits cap, of info, folded info(2)] refl] by (cases found) auto
  show "\<lbrace>\<lambda>s. s = st\<rbrace> decode (cur_thread st) info ptr found \<lbrace>\<lambda>j s. s = st \<and> j = InvokeTCB i\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    unfolding decode_def found prod.case info(1)
    apply (rule bindE_wp_fwd[where Q'="\<lambda>_ s. s = st"], wpsimp)
    using kind(3) thread_decode by blast
qed

text \<open>What such a call does to the states.\<close>

fun state_after :: "tcb_invocation \<Rightarrow> (obj_ref \<Rightarrow> thread_state option) \<Rightarrow> obj_ref \<Rightarrow> thread_state option" where
  "state_after (tcb_invocation.Suspend x) f = f(x \<mapsto> Structures_A.Inactive)"
| "state_after (tcb_invocation.Resume x) f = resumed x f"
| "state_after _ f = f"

lemma thread_call_handled:
  assumes finds: "finds_capabilities st"
    and decodes: "\<And>info ptr found. message info ptr st \<Longrightarrow> (Inr found, st) \<in> fst (look_up (cur_thread st) info ptr st)
      \<Longrightarrow> \<lbrace>\<lambda>s. s = st\<rbrace> decode (cur_thread st) info ptr found \<lbrace>\<lambda>j s. s = st \<and> j = InvokeTCB i\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    and i: "i = tcb_invocation.Suspend x \<or> i = tcb_invocation.Resume x" "x \<noteq> cur_thread st" "tcb_at x st"
    and kernel: "invs st" "ct_running st"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event (SyscallEvent SysCall)
    \<lbrace>\<lambda>_ s. states s = state_after i (states st) \<and> answered (cur_thread st) 0 s\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof -
  let ?t = "cur_thread st" and ?f = "states st"
  have t: "?f ?t = Some Structures_A.Running"
    using kernel(2) by (auto simp: ct_in_state_def states_st)
  have not_idle: "?t \<noteq> idle_thread st"
    using invs_valid_idle[OF kernel(1)] kernel(2) by (auto simp: valid_idle_def ct_in_state_def pred_tcb_at_def obj_at_def)
  have has_cap: "ex_nonz_cap_to ?t st"
    using kernel by (auto simp: ct_in_state_def elim!: st_tcb_ex_cap)
  have still_tcb: "set_thread_state t y \<lbrace>tcb_at x\<rbrace>" for t y by wp
  have after: "state_after i (?f(?t \<mapsto> y)) = (state_after i ?f)(?t \<mapsto> y)" for y
    using i(1,2) by (auto simp: resumed_def fun_upd_twist split: option.splits)
  have again: "(state_after i ?f)(?t \<mapsto> Structures_A.Running) = state_after i ?f"
    using after[of Structures_A.Running] t by (simp add: fun_upd_idem)
  have perform: "\<lbrace>\<lambda>s. states s = ?f(?t \<mapsto> Structures_A.Restart) \<and> invs s \<and> tcb_at x s\<rbrace>
      perform_invocation True True (InvokeTCB i)
      \<lbrace>\<lambda>r s. r = [] \<and> states s = (state_after i ?f)(?t \<mapsto> Structures_A.Restart)\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
  proof -
    let ?h = "?f(?t \<mapsto> Structures_A.Restart)"
    have s: "\<lbrace>\<lambda>s. states s = ?h \<and> invs s \<and> tcb_at x s\<rbrace> suspend x \<lbrace>\<lambda>_ s. states s = ?h(x \<mapsto> Structures_A.Inactive)\<rbrace>"
      by (rule hoare_weaken_pre, rule suspend_states, simp)
    have r: "\<lbrace>\<lambda>s. states s = ?h \<and> invs s \<and> tcb_at x s\<rbrace> restart x \<lbrace>\<lambda>_ s. states s = resumed x ?h\<rbrace>"
      by (rule hoare_weaken_pre, rule restart_states, simp add: fun_upd_def)
    from i(1) show ?thesis unfolding after[symmetric]
      by (elim disjE; simp only: state_after.simps perform_invocation.simps invoke_tcb.simps) (wpsimp wp: s r)+
  qed
  have carry_out: "\<lbrace>\<lambda>s. s = st\<rbrace>
      doE without_preemption $ set_thread_state ?t Restart;
            reply \<leftarrow> perform_invocation True True (InvokeTCB i);
            without_preemption $ do
                state \<leftarrow> get_thread_state ?t;
                case state of
                      Restart \<Rightarrow> do
                          when True $ reply_from_kernel ?t (0, reply);
                          set_thread_state ?t Running
                      od
                    | _ \<Rightarrow> return ()
            od
       odE \<lbrace>\<lambda>_ s. states s = state_after i ?f \<and> answered ?t 0 s\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    apply (rule bindE_wp_fwd[where Q'="\<lambda>_ s. states s = ?f(?t \<mapsto> Structures_A.Restart) \<and> invs s \<and> tcb_at x s"])
     apply (subst fun_app_def, rule without_preemption_wp)
     apply (rule hoare_weaken_pre)
      apply (rule hoare_vcg_conj_lift[OF set_state hoare_vcg_conj_lift[OF sts_invs_minor2 still_tcb]])
     using kernel i(3) t not_idle has_cap
     apply (auto simp: ct_in_state_def pred_tcb_at_def obj_at_def)[1]
    apply (simp only: K_bind_def)
    apply (rule bindE_wp_fwd, rule perform)
    apply (rename_tac reply, case_tac "reply \<noteq> []", simp)
    apply (simp only: not_not simp_thms fun_app_def when_def if_True)
    apply (rule without_preemption_wp)
    apply (rule bind_wp[OF _ gts_sp])
    apply (rename_tac y, case_tac "y = Structures_A.Restart")
     prefer 2
     apply (rule hoare_pre_cont[THEN hoare_weaken_pre], clarsimp simp: states_st)
    apply simp
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. states s = (state_after i ?f)(?t \<mapsto> Structures_A.Restart) \<and> answered ?t 0 s"])
     apply (rule hoare_weaken_pre, rule hoare_vcg_conj_lift[OF reply_states reply_answers], simp)
    apply (wpsimp wp: answer_lift set_thread_state_registers)
    apply (simp add: again[unfolded fun_upd_def])
    done
  have body: "\<lbrace>\<lambda>s. s = st\<rbrace> syscall (look_up ?t info ptr)
      (\<lambda>fault. when True $ handle_fault ?t fault)
      (decode ?t info ptr)
      (\<lambda>err. when True $ reply_from_kernel ?t $ msg_from_syscall_error err)
      (\<lambda>i. doE without_preemption $ set_thread_state ?t Restart;
            reply \<leftarrow> perform_invocation True True i;
            without_preemption $ do
                state \<leftarrow> get_thread_state ?t;
                case state of
                      Restart \<Rightarrow> do
                          when True $ reply_from_kernel ?t (0, reply);
                          set_thread_state ?t Running
                      od
                    | _ \<Rightarrow> return ()
            od
       odE) \<lbrace>\<lambda>_ s. states s = state_after i ?f \<and> answered ?t 0 s\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    if m: "message info ptr st" for info ptr
  proof (rule syscall_valid[where P_flt="\<lambda>_ _. False" and P_err="\<lambda>_ _. False"
          and P_no_err="\<lambda>j s. s = st \<and> j = InvokeTCB i"
          and P_no_flt="\<lambda>found s. s = st \<and> (Inr found, st) \<in> fst (look_up ?t info ptr st)"])
    show "\<lbrace>\<lambda>s. s = st \<and> (Inr found, st) \<in> fst (look_up ?t info ptr st)\<rbrace>
        decode ?t info ptr found \<lbrace>\<lambda>j s. s = st \<and> j = InvokeTCB i\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>" for found
      by (rule known(2)) (rule decodes[OF m])
    show "\<lbrace>\<lambda>s. s = st\<rbrace> look_up ?t info ptr
        \<lbrace>\<lambda>found s. s = st \<and> (Inr found, st) \<in> fst (look_up ?t info ptr st)\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
      by (rule hoare_weaken_preE[OF hoare_strengthen_postE[OF remember_both[OF look_up_inv hoareE_R_TrueI[where P=\<top>]]]])
         (use m finds in \<open>auto simp: finds_capabilities_def\<close>)
    show "\<lbrace>\<lambda>s. s = st \<and> j = InvokeTCB i\<rbrace>
      doE without_preemption $ set_thread_state ?t Restart;
            reply \<leftarrow> perform_invocation True True j;
            without_preemption $ do
                state \<leftarrow> get_thread_state ?t;
                case state of
                      Restart \<Rightarrow> do
                          when True $ reply_from_kernel ?t (0, reply);
                          set_thread_state ?t Running
                      od
                    | _ \<Rightarrow> return ()
            od
       odE \<lbrace>\<lambda>_ s. states s = state_after i ?f \<and> answered ?t 0 s\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>" for j
      by (rule known(2)) (simp only:, rule carry_out)
  qed wpsimp+
  show ?thesis
    unfolding handle_event.simps syscall.case handle_call_def handle_invocation_alt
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

lemma thread_call_done:
  assumes handled: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_ s. states s = f \<and> answered t 0 s\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    and t: "f t = Some Structures_A.Running"
    and step: "(r, s) \<in> fst (call_kernel ev st)"
  shows "same_but_for_turns f (states s)" "answered t 0 s"
proof -
  have "\<lbrace>\<lambda>s. s = st\<rbrace> call_kernel ev \<lbrace>\<lambda>_ s. same_but_for_turns f (states s) \<and> answered t 0 s\<rbrace>"
    unfolding call_kernel_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. states s = f \<and> answered t 0 s"])
     apply (rule validE_valid, rule handleE_wp[where F="\<lambda>_ _. False"], simp)
     apply (rule handled)
    apply (simp only: K_bind_def)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. states s = f \<and> answered t 0 s"])
     apply (rule hoare_vcg_conj_lift, wp, rule answer_lift, rule schedule_its_registers)
    apply (rule hoare_weaken_pre)
     apply (rule hoare_vcg_conj_lift)
      apply (rule activate_states)
     apply (rule activate_registers)
    apply (simp add: t)
    done
  from use_valid[OF step this] show "same_but_for_turns f (states s)" "answered t 0 s" by blast+
qed

section \<open>Suspending and resuming a domain\<close>

definition stopped :: "det_state \<Rightarrow> obj_ref \<Rightarrow> bool" where
  "stopped s t \<longleftrightarrow> states s t = Some Structures_A.Inactive"

lemma turns_stopped:
  assumes "same_but_for_turns f (states s)"
  shows "stopped s t \<longleftrightarrow> f t = Some Structures_A.Inactive"
  using spec[OF assms[unfolded same_but_for_turns_def], of t] unfolding stopped_def by auto

context
  fixes aag :: "'a PAS" and U :: "'a set" and use :: "cptr \<Rightarrow> slot_use" and cn :: obj_ref and bits :: nat
    and mt :: obj_ref and st s :: det_state and p :: cptr and x :: obj_ref
  assumes plan: "on_plan aag U use cn bits mt st" "cur_thread st = mt"
    and kernel: "invs st" "ct_running st"
    and slot: "use p = Thread" "caps_of_state st (cn, place bits p) = Some (ThreadCap x)"
begin

lemma thread_known: "p < 2 ^ bits" "x \<noteq> cur_thread st" "tcb_at x st"
proof -
  have follows: "follows_plan aag U (channels aag U st) use cn bits st" using plan unfolding on_plan_def by blast
  show "p < 2 ^ bits" using used_slot[OF follows slot(1)] by blast
  have "pasObjectAbs aag x \<in> U" using planned(1)[OF follows slot(1)] slot(2) by auto
  then show "x \<noteq> cur_thread st" using plan unfolding on_plan_def by auto
  show "tcb_at x st" using caps_of_state_valid[OF kernel(1) slot(2)] by (simp add: valid_cap_simps)
qed

lemma thread_call:
  assumes c: "carries c st" "on_thread c p x i" and step: "(r, s) \<in> fst (call_kernel (SyscallEvent SysCall) st)"
  shows "same_but_for_turns (state_after i (states st)) (states s)" "answered mt 0 s"
proof -
  have own: "caps_of_state st (cur_thread st, tcb_cnode_index 0) = Some (own_cspace cn bits)"
    and bits: "0 < bits" "bits < 64" "tcb_at (cur_thread st) st"
    using plan unfolding on_plan_def slots_planned_def by blast+
  have i: "i = tcb_invocation.Suspend x \<or> i = tcb_invocation.Resume x" using c(2) by (cases c) auto
  note request = thread_request[OF own bits(3,1,2) thread_known(1) slot(2) c]
  note handled = thread_call_handled[OF request i thread_known(2,3) kernel]
  have "state_after i (states st) (cur_thread st) = Some Structures_A.Running"
    using i kernel(2) thread_known(2) by (auto simp: ct_in_state_def states_st resumed_def split: option.splits)
  from thread_call_done[OF handled this step] plan(2)
  show "same_but_for_turns (state_after i (states st)) (states s)" "answered mt 0 s" by simp_all
qed

text \<open>
  Suspending stops the thread, and every other thread stays in the state it was in. The answer to
  the monitor is zero, which is \<open>seL4_NoError\<close>, whatever the thread was doing.
\<close>

theorem suspend_stops:
  assumes "carries (Suspend p) st" "(r, s) \<in> fst (call_kernel (call_event (Suspend p)) st)"
  shows "same_but_for_turns ((states st)(x \<mapsto> Structures_A.Inactive)) (states s)"
    and "stopped s = (stopped st)(x := True)"
    and "answered mt 0 s"
proof -
  have step: "(r, s) \<in> fst (call_kernel (SyscallEvent SysCall) st)" using assms(2) by simp
  have "on_thread (Suspend p) p x (tcb_invocation.Suspend x)" by simp
  note result = thread_call[OF assms(1) this step]
  show turns: "same_but_for_turns ((states st)(x \<mapsto> Structures_A.Inactive)) (states s)" using result(1) by simp
  show "stopped s = (stopped st)(x := True)"
    by (rule ext) (simp add: turns_stopped[OF turns], simp add: stopped_def)
  show "answered mt 0 s" by (rule result(2))
qed

theorem resume_starts:
  assumes "carries (Resume p) st" "(r, s) \<in> fst (call_kernel (call_event (Resume p)) st)"
  shows "same_but_for_turns (resumed x (states st)) (states s)"
    and "stopped s = (stopped st)(x := False)"
    and "answered mt 0 s"
proof -
  have step: "(r, s) \<in> fst (call_kernel (SyscallEvent SysCall) st)" using assms(2) by simp
  have "on_thread (Resume p) p x (tcb_invocation.Resume x)" by simp
  note result = thread_call[OF assms(1) this step]
  show turns: "same_but_for_turns (resumed x (states st)) (states s)" using result(1) by simp
  show "stopped s = (stopped st)(x := False)"
    by (rule ext) (simp add: turns_stopped[OF turns], auto simp: stopped_def resumed_def split: option.splits)
  show "answered mt 0 s" by (rule result(2))
qed

end

text \<open>
  The same in the words of \<open>Agentic_C_Plat.thy\<close>. There \<open>plat_running\<close> says which domains run, and
  \<open>plat_do_suspend pd\<close> changes it to \<open>(plat_running ps)(pd := False)\<close>, \<open>plat_do_resume pd\<close> to
  \<open>(plat_running ps)(pd := True)\<close>. \<open>thread d\<close> is the thread of the domain \<open>d\<close>.
\<close>

definition domains_running :: "('d \<Rightarrow> obj_ref) \<Rightarrow> det_state \<Rightarrow> 'd \<Rightarrow> bool" where
  "domains_running thread s d \<longleftrightarrow> \<not> stopped s (thread d)"

theorem suspend_as_assumed:
  assumes "on_plan aag U use cn bits mt st" "cur_thread st = mt" "invs st" "ct_running st"
    and "use p = Thread" "caps_of_state st (cn, place bits p) = Some (ThreadCap (thread pd))"
    and "\<And>d. thread d = thread pd \<Longrightarrow> d = pd"
    and "carries (Suspend p) st" "(r, s) \<in> fst (call_kernel (call_event (Suspend p)) st)"
  shows "domains_running thread s = (domains_running thread st)(pd := False)"
  using suspend_stops(2)[OF assms(1-6,8,9)] assms(7) by (auto simp: domains_running_def fun_eq_iff)

theorem resume_as_assumed:
  assumes "on_plan aag U use cn bits mt st" "cur_thread st = mt" "invs st" "ct_running st"
    and "use p = Thread" "caps_of_state st (cn, place bits p) = Some (ThreadCap (thread pd))"
    and "\<And>d. thread d = thread pd \<Longrightarrow> d = pd"
    and "carries (Resume p) st" "(r, s) \<in> fst (call_kernel (call_event (Resume p)) st)"
  shows "domains_running thread s = (domains_running thread st)(pd := True)"
  using resume_starts(2)[OF assms(1-6,8,9)] assms(7) by (auto simp: domains_running_def fun_eq_iff)

text \<open>
  A stopped thread has no message waiting at any endpoint or notification, and nobody holds a
  capability to answer a call that it made.
\<close>

theorem stopped_waits_nowhere:
  assumes "stopped s x" "invs s"
  shows "ko_at (kernel_object.Endpoint e) ep s \<Longrightarrow> (x, k) \<notin> ep_q_refs_of e"
    and "ko_at (kernel_object.Notification n) np s \<Longrightarrow> ntfn_obj n = WaitingNtfn q \<Longrightarrow> x \<notin> set q"
    and "\<not> has_reply_cap x s"
proof -
  have st: "st_tcb_at ((=) Structures_A.Inactive) x s" using assms(1) by (auto simp: stopped_def states_st)
  have objs: "valid_objs s" "sym_refs (state_refs_of s)" using assms(2) by (auto simp: invs_def valid_state_def valid_pspace_def)
  have no: "\<not> st_tcb_at (\<lambda>y. y \<noteq> Structures_A.Inactive) x s" using st by (auto simp: st_tcb_at_def obj_at_def)
  show "(x, k) \<notin> ep_q_refs_of e" if "ko_at (kernel_object.Endpoint e) ep s"
    using ep_queued_st_tcb_at[OF that _ objs, where P="\<lambda>y. y \<noteq> Structures_A.Inactive"] no by auto
  show "x \<notin> set q" if "ko_at (kernel_object.Notification n) np s" "ntfn_obj n = WaitingNtfn q"
    using ntfn_queued_st_tcb_at[OF that(1) _ objs, where P="\<lambda>y. y \<noteq> Structures_A.Inactive"] no that(2) by auto
  show "\<not> has_reply_cap x s"
    using invs_valid_reply_caps[OF assms(2)] st unfolding valid_reply_caps_def by (auto simp: st_tcb_at_def obj_at_def)
qed

section \<open>A stopped thread stays stopped\<close>

text \<open>
  Only the monitor's own call to resume it starts a stopped thread again. First the other parties.
  For them this follows from the integrity theorem, since a thread of another party changes its
  state only if it waits for something.
\<close>

lemma stopped_heap: "stopped s x \<longleftrightarrow> (\<exists>t. kheap s x = Some (TCB t) \<and> tcb_state t = Structures_A.Inactive)"
  by (auto simp: stopped_def states_def get_tcb_def split: option.splits kernel_object.splits)

lemma stopped_st: "stopped s x \<longleftrightarrow> st_tcb_at ((=) Structures_A.Inactive) x s"
  by (auto simp: stopped_def states_st)

lemma atomic_keeps_stopped:
  assumes "integrity_obj_atomic aag activate subjects l ko ko'" "l \<notin> subjects"
    and "\<exists>t. ko = Some (TCB t) \<and> tcb_state t = Structures_A.Inactive"
  shows "\<exists>t. ko' = Some (TCB t) \<and> tcb_state t = Structures_A.Inactive"
  using assms
  by (cases rule: integrity_obj_atomic.cases)
     (auto simp: direct_send_def indirect_send_def direct_call_def call_blocked_def allowed_call_blocked_def)

lemma integrity_keeps_stopped:
  assumes "integrity aag X st s" "\<not> is_subject aag x" "stopped st x"
  shows "stopped s x"
proof -
  have "integrity_obj aag (pasMayActivate aag) {pasSubject aag} (pasObjectAbs aag x) (kheap st x) (kheap s x)"
    using assms(1) unfolding integrity_subjects_def by blast
  then show ?thesis using assms(3) unfolding integrity_obj_def stopped_heap
    by (induction rule: rtranclp_induct) (use assms(2) in \<open>auto dest: atomic_keeps_stopped\<close>)
qed

text \<open>The rest is about interrupts and the monitor. They wake only threads that wait in a queue.\<close>

abbreviation (input) rests :: "obj_ref \<Rightarrow> det_state \<Rightarrow> bool" where
  "rests x s \<equiv> st_tcb_at ((=) Structures_A.Inactive) x s"

lemma not_waiting:
  assumes "rests x s" "invs s"
  shows "ko_at (kernel_object.Endpoint (SendEP q)) ep s \<Longrightarrow> x \<notin> set q"
    and "ko_at (kernel_object.Endpoint (RecvEP q)) ep s \<Longrightarrow> x \<notin> set q"
    and "ko_at (kernel_object.Notification n) np s \<Longrightarrow> ntfn_obj n = WaitingNtfn q \<Longrightarrow> x \<notin> set q"
  using stopped_waits_nowhere[OF _ assms(2), of x] assms(1) by (fastforce simp: stopped_st)+

lemma state_rests: "\<lbrace>\<lambda>s. rests x s \<and> (t = x \<longrightarrow> y = Structures_A.Inactive)\<rbrace> set_thread_state t y \<lbrace>\<lambda>_. rests x\<rbrace>"
  by (wpsimp wp: sts_st_tcb_at_cases)

lemma cancel_rests: "\<lbrace>\<lambda>s. rests x s \<and> invs s \<and> tcb_at t s\<rbrace> cancel_ipc t \<lbrace>\<lambda>_. rests x\<rbrace>"
  unfolding states_st
  by (rule hoare_weaken_pre, rule cancel_states[where P="\<lambda>f. \<exists>y. f x = Some y \<and> Structures_A.Inactive = y"]) auto

lemma all_rests:
  assumes "x \<notin> set q"
  shows "mapM_x (\<lambda>t. do set_thread_state t Structures_A.Restart; tcb_sched_action tcb_sched_enqueue t od) q \<lbrace>rests x\<rbrace>"
  by (rule mapM_x_wp[where S="set q"]) (use assms in \<open>wpsimp wp: state_rests\<close>, simp)

lemma cancel_all_rests:
  "\<lbrace>\<lambda>s. rests x s \<and> invs s\<rbrace> cancel_all_ipc ep \<lbrace>\<lambda>_. rests x\<rbrace>"
  "\<lbrace>\<lambda>s. rests x s \<and> invs s\<rbrace> cancel_all_signals n \<lbrace>\<lambda>_. rests x\<rbrace>"
proof -
  have resched: "reschedule_required \<lbrace>rests x\<rbrace>" by wp
  show "\<lbrace>\<lambda>s. rests x s \<and> invs s\<rbrace> cancel_all_ipc ep \<lbrace>\<lambda>_. rests x\<rbrace>"
    unfolding cancel_all_ipc_def get_ep_queue_def
    apply (rule bind_wp[OF _ get_simple_ko_sp])
    apply (rename_tac e, case_tac e; simp)
      apply wpsimp
     apply (rename_tac q, rule_tac S="x \<notin> set q" in hoare_gen_asm_spec, fastforce dest: not_waiting(1))
     apply (rule bind_wp_fwd[where Q'="\<lambda>_. rests x"], wpsimp)
     apply (rule bind_wp_fwd[where Q'="\<lambda>_. rests x"], erule all_rests[unfolded K_bind_def])
     apply (rule resched)
    apply (rename_tac q, rule_tac S="x \<notin> set q" in hoare_gen_asm_spec, fastforce dest: not_waiting(2))
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. rests x"], wpsimp)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. rests x"], erule all_rests[unfolded K_bind_def])
    apply (rule resched)
    done
  show "\<lbrace>\<lambda>s. rests x s \<and> invs s\<rbrace> cancel_all_signals n \<lbrace>\<lambda>_. rests x\<rbrace>"
    unfolding cancel_all_signals_def
    apply (rule bind_wp[OF _ get_simple_ko_sp])
    apply (rename_tac e, case_tac "ntfn_obj e"; simp)
      apply wpsimp
     apply (rename_tac q, rule_tac S="x \<notin> set q" in hoare_gen_asm_spec, fastforce dest: not_waiting(3))
     apply (rule bind_wp_fwd[where Q'="\<lambda>_. rests x"], wpsimp)
     apply (rule bind_wp_fwd[where Q'="\<lambda>_. rests x"], erule all_rests[unfolded K_bind_def])
     apply (rule resched)
    apply wpsimp
    done
qed

lemma signal_rests: "\<lbrace>\<lambda>s. rests x s \<and> invs s\<rbrace> send_signal n b \<lbrace>\<lambda>_. rests x\<rbrace>"
  unfolding send_signal_def
  apply (rule bind_wp[OF _ get_simple_ko_sp])
  apply (rename_tac e, case_tac "ntfn_obj e"; simp)
    apply (case_tac "ntfn_bound_tcb e"; simp)
     apply wpsimp
    apply (rename_tac t)
    apply (rule bind_wp[OF _ gts_sp])
    apply (rename_tac y, case_tac "receive_blocked y"; simp)
     apply (rule_tac S="t \<noteq> x" in hoare_gen_asm_spec)
      apply (auto simp: st_tcb_at_def obj_at_def receive_blocked_def)[1]
     apply (wpsimp wp: state_rests cancel_rests)
     apply (auto simp: st_tcb_at_def obj_at_def is_tcb)[1]
    apply wpsimp
   apply (rename_tac q, rule_tac S="x \<notin> set q" in hoare_gen_asm_spec, fastforce dest: not_waiting(3))
   apply (simp add: update_waiting_ntfn_def)
   apply (rule bind_wp[OF _ assert_sp])
   apply (rule_tac S="hd q \<noteq> x" in hoare_gen_asm_spec, fastforce)
   apply (wpsimp wp: state_rests)
  apply wpsimp
  done

lemma forget_rests: "\<lbrace>\<lambda>s. rests x s \<and> invs s\<rbrace> cap_delete_one slot \<lbrace>\<lambda>_. rests x\<rbrace>"
proof -
  have fast: "\<lbrace>\<lambda>s. rests x s \<and> invs s\<rbrace> fast_finalise cap final \<lbrace>\<lambda>_. rests x\<rbrace>" for cap final
    by (cases cap; wpsimp wp: cancel_all_rests unbind_maybe_notification_invs)
  show ?thesis unfolding cap_delete_one_def by (wpsimp wp: fast get_cap_wp simp: is_final_cap_def)
qed

lemma receive_rests:
  "\<lbrace>\<lambda>s. rests x s \<and> invs s \<and> t \<noteq> x\<rbrace> receive_ipc t (EndpointCap ep b R) blocking \<lbrace>\<lambda>_. rests x\<rbrace>"
proof -
  have caller: "\<lbrace>\<lambda>s. rests x s \<and> q \<noteq> x\<rbrace> setup_caller_cap q r g \<lbrace>\<lambda>_. rests x\<rbrace>" for q r g
    unfolding setup_caller_cap_def by (wpsimp wp: state_rests)
  have complete: "complete_signal n t \<lbrace>rests x\<rbrace>" for n
    unfolding complete_signal_def by (wpsimp wp: get_simple_ko_wp)
  show ?thesis
    unfolding receive_ipc_def
    apply simp
    apply (rule hoare_gen_asm_conj)?
    apply (rule bind_wp[OF _ get_simple_ko_sp])
    apply (rule bind_wp[OF _ gbn_sp])
    apply (rename_tac e ntfnptr)
    apply (rule_tac Q'="\<lambda>_ s. rests x s \<and> invs s \<and> t \<noteq> x \<and> ko_at (kernel_object.Endpoint e) ep s" in bind_wp_fwd)
     apply (wpsimp wp: get_simple_ko_wp)
    apply (rename_tac ntfn)
    apply (rule hoare_if)
     apply (wpsimp wp: complete)
    apply (case_tac e; simp)
      apply (wpsimp wp: state_rests simp: do_nbrecv_failed_transfer_def)
     apply (rename_tac q, rule_tac S="x \<notin> set q" in hoare_gen_asm_spec, fastforce dest: not_waiting(1))
     apply (rule bind_wp[OF _ assert_sp])
     apply (rule_tac S="hd q \<noteq> x" in hoare_gen_asm_spec, fastforce)
     apply (rule bind_wp_fwd[where Q'="\<lambda>_. rests x"], wpsimp)
     apply (rule bind_wp_fwd[where Q'="\<lambda>_. rests x"], wpsimp)
     apply (rule bind_wp_fwd[where Q'="\<lambda>_. rests x"], wpsimp)
     apply (rule bind_wp_fwd[where Q'="\<lambda>_. rests x"], wpsimp)
     apply (wpsimp wp: state_rests caller)
    apply (wpsimp wp: state_rests simp: do_nbrecv_failed_transfer_def)
    done
qed

lemma reply_rests:
  "\<lbrace>\<lambda>s. rests x s \<and> (\<exists>r m R. caps_of_state s slot = Some (ReplyCap r m R))\<rbrace> do_reply_transfer t r slot False \<lbrace>\<lambda>_. rests x\<rbrace>"
proof -
  let ?P = "\<lambda>s. rests x s \<and> (\<exists>r m R. caps_of_state s slot = Some (ReplyCap r m R))"
  have delete: "\<lbrace>?P\<rbrace> cap_delete_one slot \<lbrace>\<lambda>_. rests x\<rbrace>"
    unfolding states_st by (rule delete_reply_states)
  have send: "do_ipc_transfer t None 0 False r \<lbrace>?P\<rbrace>" for r
    using transfer_view[where Q="\<lambda>(caps, _). \<exists>r m R. caps slot = Some (ReplyCap r m R)"]
    by (intro hoare_vcg_conj_lift) (wp, simp add: view_def)
  have fault: "handle_fault_reply f r l m \<lbrace>rests x\<rbrace>" for f l m
    by (cases f; wpsimp simp: AARCH64_A.handle_arch_fault_reply_def)
  show ?thesis
    unfolding do_reply_transfer_def
    apply (rule bind_wp[OF _ gts_sp])
    apply (rule bind_wp[OF _ assert_sp])
    apply (rule_tac S="r \<noteq> x" in hoare_gen_asm_spec)
     apply (auto simp: st_tcb_at_def obj_at_def)[1]
    apply (wpsimp wp: state_rests delete send fault thread_set_no_change_tcb_state thread_get_wp' split_del: if_split)
    done
qed

section \<open>The monitor's other calls leave stopped threads alone\<close>

lemma finalise_rests:
  assumes "channel_cap cap"
  shows "\<lbrace>\<lambda>s. rests x s \<and> invs s\<rbrace> finalise_cap cap final \<lbrace>\<lambda>rv s. rv = (NullCap, NullCap) \<and> rests x s\<rbrace>"
  using assms
  by (cases cap; cases final; simp add: liftM_def; wpsimp wp: cancel_all_rests unbind_maybe_notification_invs)

lemma delete_rests:
  "\<lbrace>\<lambda>s. rests x s \<and> invs s \<and> cte_wp_at channel_cap slot s\<rbrace> cap_delete slot \<lbrace>\<lambda>_. rests x\<rbrace>"
proof -
  have slot: "\<lbrace>\<lambda>s. rests x s \<and> invs s \<and> cte_wp_at channel_cap slot s\<rbrace> rec_del (FinaliseSlotCall slot exposed)
      \<lbrace>\<lambda>rv s. rv = (True, NullCap) \<and> rests x s\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>" for exposed
    apply (subst rec_del.simps[abs_def])
    apply (rule bindE_wp_fwd[where Q'="\<lambda>cap s. channel_cap cap \<and> rests x s \<and> invs s"])
     apply (wp without_preemption_wp get_cap_wp)
     apply (clarsimp simp: cte_wp_at_caps_of_state)
    apply (rename_tac cap)
    apply (case_tac "\<not> channel_cap cap", simp)
    apply (case_tac "cap = NullCap")
     apply (simp, wp, simp)
    apply (simp split del: if_split)
    apply (rule bindE_wp_fwd[where Q'="\<lambda>_ s. rests x s \<and> invs s"])
     apply (wp without_preemption_wp)
    apply (rule bindE_wp_fwd[where Q'="\<lambda>rv s. rv = (NullCap, NullCap) \<and> rests x s"])
     apply (simp only: liftE_validE)
     apply (rule finalise_rests, assumption)
    apply (case_tac "rv \<noteq> (NullCap, NullCap)", simp)
    apply (simp add: cap_removeable_def)
    apply (wp, simp)
    done
  show ?thesis
    unfolding cap_delete_def
    apply (rule validE_valid)
    apply (subst rec_del.simps[abs_def])
    apply (rule bindE_wp[where Q'="\<lambda>_. rests x"])
     apply wpsimp
    apply (rule bindE_wp_fwd)
     apply (rule hoare_strengthen_postE[OF slot], assumption, simp)
    apply (case_tac "rv \<noteq> (True, NullCap)", simp)
    apply wpsimp
    done
qed

lemma revoke_rests:
  "\<lbrace>\<lambda>s. pas_refined (limits aag U C V u) s \<and> einvs s \<and> simple_sched_action s \<and> cte_wp_at channel_cap slot s \<and> rests x s\<rbrace>
   cap_revoke slot \<lbrace>\<lambda>_. rests x\<rbrace>, \<lbrace>\<lambda>_. rests x\<rbrace>"
proof -
  let ?ok = "\<lambda>s. revoking (limits aag U C V u) \<top> slot s \<and> rests x s"
  have delete: "\<lbrace>\<lambda>s. ?ok s \<and> cte_wp_at channel_cap p s\<rbrace> cap_delete p \<lbrace>\<lambda>_. ?ok\<rbrace>" for p
    by (rule hoare_weaken_pre[OF hoare_vcg_conj_lift[OF delete_goes_on delete_rests]]) (auto simp: revoking_def)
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

lemma other_rests:
  "\<lbrace>\<lambda>s. rests x s \<and> invs s \<and> tcb_at t s\<rbrace> suspend t \<lbrace>\<lambda>_. rests x\<rbrace>"
  "\<lbrace>\<lambda>s. rests x s \<and> invs s \<and> tcb_at t s \<and> t \<noteq> x\<rbrace> restart t \<lbrace>\<lambda>_. rests x\<rbrace>"
  "set_priority t p \<lbrace>rests x\<rbrace>"
    apply -
    apply (rule hoare_weaken_pre, rule hoare_strengthen_post)
       apply (rule suspend_states[where P="\<lambda>f. f x = Some Structures_A.Inactive"])
      apply (simp add: states_st)
     apply (clarsimp simp: states_st)
   apply (rule hoare_weaken_pre, rule hoare_strengthen_post)
      apply (rule restart_states[where P="\<lambda>f. f x = Some Structures_A.Inactive"])
     apply (simp add: states_st)
    apply (clarsimp simp: states_st resumed_def split: option.splits)
  unfolding set_priority_def thread_set_priority_def
  by (wpsimp wp: thread_set_no_change_tcb_state hoare_drop_imps)

context Arch begin

lemma page_rests: "\<lbrace>rests x\<rbrace> arch_perform_invocation (InvokePage i) \<lbrace>\<lambda>_. rests x\<rbrace>"
  unfolding arch_perform_invocation_def by wpsimp

lemma asks_only_pages: "may_ask aag U C (InvokeArchObject j) s \<Longrightarrow> \<exists>p. j = InvokePage p"
  by (cases j) (simp_all add: may_ask_def)

end

lemma request_rests:
  assumes request: "may_ask aag U C i s" and x: "i \<noteq> InvokeTCB (tcb_invocation.Resume x)"
  shows "\<lbrace>\<lambda>s'. s' = s \<and> rests x s \<and> pas_refined (limits aag U C V u) s \<and> einvs s \<and> simple_sched_action s \<and> valid_invocation i s\<rbrace>
    perform_invocation blocking calling i \<lbrace>\<lambda>_. rests x\<rbrace>, \<lbrace>\<lambda>_. rests x\<rbrace>"
proof (cases i)
  case (InvokeNotification n b)
  then show ?thesis by (wpsimp wp: signal_rests)
next
  case (InvokeTCB j)
  then show ?thesis
  proof (cases j)
    case (ThreadControl t slot ep mcp prio cr vr buf)
    then have none: "ep = None" "mcp = None" "cr = None" "vr = None" "buf = None"
      using request unfolding InvokeTCB may_ask_def by (simp_all split: option.splits)
    have "\<lbrace>rests x\<rbrace> invoke_tcb (ThreadControl t slot None None prio None None None) \<lbrace>\<lambda>_. rests x\<rbrace>, \<lbrace>\<lambda>_. rests x\<rbrace>"
      by (cases prio; simp add: option_update_thread_def; wpsimp wp: other_rests)
    then show ?thesis unfolding InvokeTCB ThreadControl none
      by (simp only: perform_invocation.simps) (erule hoare_weaken_preE, simp)
  qed (use request x in \<open>simp add: may_ask_def; wpsimp wp: other_rests\<close>)+
next
  case (InvokeCNode j)
  then show ?thesis
  proof (cases j)
    case (InsertCall cap src dest)
    then show ?thesis unfolding InvokeCNode by (wpsimp simp: invoke_cnode_def)
  next
    case (DeleteCall slot)
    then show ?thesis using request unfolding InvokeCNode may_ask_def
      by (wpsimp wp: delete_rests[THEN valid_validE] simp: invoke_cnode_def)
  next
    case (RevokeCall slot)
    then show ?thesis using request unfolding InvokeCNode RevokeCall may_ask_def
      by (wpsimp wp: revoke_rests[where aag=aag and U=U and C=C and V=V and u=u] simp: invoke_cnode_def)
  qed (use request in \<open>simp add: may_ask_def\<close>)+
next
  case (InvokeArchObject j)
  then obtain p where i: "i = InvokeArchObject (AARCH64_A.InvokePage p)"
    using request Arch.asks_only_pages by blast
  show ?thesis
    unfolding i perform_invocation.simps fun_app_def
    by (rule hoare_weaken_preE, rule valid_validE, rule Arch.page_rests) simp
qed (use request in \<open>simp add: may_ask_def\<close>)+

text \<open>
  What the kernel does before and after the request itself: it sets the state of the monitor's own
  thread, and answers in its registers.
\<close>

lemma invocation_rests:
  assumes st: "rests x st" "x \<noteq> cur_thread st" "einvs st" "ct_active st" "schact_is_rct st"
      "pas_refined (limits aag U C V u) st"
    and found: "finds_capabilities st"
    and may: "\<And>i. asks st i \<Longrightarrow> may_ask aag U C i st \<and> i \<noteq> InvokeTCB (tcb_invocation.Resume x)"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking \<lbrace>\<lambda>_. rests x\<rbrace>, \<lbrace>\<lambda>_. rests x\<rbrace>"
proof -
  let ?t = "cur_thread st"
  have tell: "reply_from_kernel ?t m \<lbrace>rests x\<rbrace>" for m
    unfolding reply_from_kernel_def set_message_info_def by (wpsimp simp: split_def)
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
       odE \<lbrace>\<lambda>_. rests x\<rbrace>, \<lbrace>\<lambda>_. rests x\<rbrace>" for i
  proof (rule assume_first[where P="asks st i" and R="\<lambda>s. s = st \<and> valid_invocation i st"])
    assume "asks st i"
    note m = may[OF this]
    have v: "\<lbrace>\<lambda>s. s = st \<and> valid_invocation i st\<rbrace> set_thread_state ?t Restart
        \<lbrace>\<lambda>_ s. rests x s \<and> pas_refined (limits aag U C V u) s \<and> einvs s \<and> simple_sched_action s \<and> valid_invocation i s
          \<and> may_ask aag U C i s\<rbrace>"
      apply (wpsimp wp: state_rests set_thread_state_pas_refined sts_invs_minor2 set_thread_state_runnable_valid_sched may_ask_restart)
      using st m
      apply (auto simp: ct_in_state_def schact_is_rct_def simple_sched_action_def elim!: pred_tcb_weakenE st_tcb_ex_cap
              dest: st_tcb_at_idle_thread simp: st_tcb_at_tcb_at runnable_eq_active)
      done
    have p: "\<lbrace>\<lambda>s. rests x s \<and> pas_refined (limits aag U C V u) s \<and> einvs s \<and> simple_sched_action s \<and> valid_invocation i s
          \<and> may_ask aag U C i s\<rbrace> perform_invocation blocking calling i \<lbrace>\<lambda>_. rests x\<rbrace>, \<lbrace>\<lambda>_. rests x\<rbrace>"
      unfolding validE_def
    proof (rule pointwise, unfold validE_def[symmetric], elim conjE)
      fix s assume s: "rests x s" "pas_refined (limits aag U C V u) s" "einvs s" "simple_sched_action s"
        "valid_invocation i s" "may_ask aag U C i s"
      show "\<lbrace>\<lambda>s'. s' = s\<rbrace> perform_invocation blocking calling i \<lbrace>\<lambda>_. rests x\<rbrace>, \<lbrace>\<lambda>_. rests x\<rbrace>"
        by (rule hoare_weaken_preE[OF request_rests[OF s(6) conjunct2[OF m], where u=u]]) (use s in simp)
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
       odE \<lbrace>\<lambda>_. rests x\<rbrace>, \<lbrace>\<lambda>_. rests x\<rbrace>"
      apply (rule bindE_wp_fwd, subst fun_app_def, rule without_preemption_wp, rule v)
      apply (simp only: K_bind_def)
      apply (rule bindE_wp_fwd, rule p)
      apply (subst fun_app_def, rule without_preemption_wp)
      apply (rule bind_wp_fwd[where Q'="\<lambda>_. rests x"], wp)
      apply (rename_tac y, case_tac y; simp only: thread_state.case)
             apply (wp state_rests tell | simp add: st(2)[symmetric])+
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
       odE) \<lbrace>\<lambda>_. rests x\<rbrace>, \<lbrace>\<lambda>_. rests x\<rbrace>"
    if m: "message info ptr st" for info ptr
  proof (rule syscall_valid[where P_flt="\<lambda>_ _. False" and P_err="\<lambda>_ s. s = st"
          and P_no_err="\<lambda>i s. s = st \<and> valid_invocation i st \<and> asks st i"
          and P_no_flt="\<lambda>found s. s = st \<and> (Inr found, st) \<in> fst (look_up ?t info ptr st) \<and> decodable found st"])
    show "\<lbrace>\<lambda>s. s = st\<rbrace> when calling $ reply_from_kernel ?t $ msg_from_syscall_error err \<lbrace>\<lambda>_. rests x\<rbrace>" for err
      unfolding states_st using st(1)[unfolded states_st] by (wpsimp simp: fun_app_def)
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

section \<open>One entry of the monitor leaves a stopped thread alone\<close>

text \<open>The kernel takes a request as one to resume a thread only if the monitor makes that call.\<close>

lemma decode_resume:
  "\<lbrace>\<top>\<rbrace> decode_invocation label args ptr slot cap extra
     \<lbrace>\<lambda>i _. i = InvokeTCB (tcb_invocation.Resume x) \<longrightarrow> gen_invocation_type label = TCBResume \<and> cap = ThreadCap x\<rbrace>, -"
proof (cases cap)
  case (ThreadCap y)
  note decoders = decode_read_registers_def decode_write_registers_def decode_copy_registers_def
    decode_tcb_configure_def decode_set_priority_def decode_set_mcpriority_def decode_set_sched_params_def
    decode_set_ipc_buffer_def decode_set_space_def decode_bind_notification_def decode_unbind_notification_def
    decode_set_tls_base_def decode_set_flags_def
  show ?thesis
    unfolding ThreadCap decode_invocation_def decode_tcb_invocation_def cap.case
    by (cases "gen_invocation_type label"; simp add: liftME_def)
       (wpsimp simp: decoders split_def split_del: if_split)+
qed (wpsimp simp: decode_invocation_def liftME_def split_del: if_split)+

lemma only_resume:
  assumes plan: "follows_plan aag U C use cn bits st"
    and call: "listed use c" "carries c st" "has_message c" "c \<noteq> Yield" "tcb_at (cur_thread st) st"
    and asks: "asks st (InvokeTCB (tcb_invocation.Resume x))"
  shows "\<exists>p. c = Resume p \<and> caps_of_state st (cn, place bits p) = Some (ThreadCap x)"
proof -
  obtain address kind caps args where c: "sends c = (address, kind, caps, args)" by (cases "sends c") auto
  note p = plan[unfolded slots_planned_def]
  have own: "caps_of_state st (cur_thread st, tcb_cnode_index 0) = Some (own_cspace cn bits)" "tcb_at (cur_thread st) st"
      "0 < bits" "bits < 64"
    using p call(5) by blast+
  have cnode: "own_cnode < 2 ^ bits" "caps_of_state st (cn, place bits own_cnode) = Some (own_cspace cn bits)"
    using p by blast+
  obtain me where thread: "own_thread < 2 ^ bits" "caps_of_state st (cn, place bits own_thread) = Some (ThreadCap me)"
    using p by blast
  note slot = used_slot[OF plan]
  note holds = planned[OF plan]
  have found: "p < 2 ^ bits \<and> caps_of_state st (cn, place bits p) \<noteq> None" if "p = address \<or> p \<in> set caps" for p
    using that call c cnode thread by (cases c) (auto elim: slot)
  obtain args' extra ptr where
    dec: "(Inr (InvokeTCB (tcb_invocation.Resume x)), st) \<in> fst (decode_invocation kind args' ptr (cn, place bits address)
             (the (caps_of_state st (cn, place bits address))) extra st)"
    using request_found(2)[OF own call(2,3) c found asks] by blast
  from decoded[OF hoare_weaken_preE_R[OF decode_resume] this]
  have r: "gen_invocation_type kind = TCBResume" "the (caps_of_state st (cn, place bits address)) = ThreadCap x"
    by simp_all
  have some: "caps_of_state st (cn, place bits address) = Some (ThreadCap x)" using r(2) found[of address] by auto
  show ?thesis
    using r(1) some call(1,4) c by (cases c) (auto simp: kinds dest: holds)
qed

lemma tick_rests: "timer_tick \<lbrace>rests x\<rbrace>"
  unfolding timer_tick_def thread_set_time_slice_def dec_domain_time_def
  by (wpsimp wp: thread_set_no_change_tcb_state thread_get_wp' gts_wp split_del: if_split)

lemma interrupt_rests:
  "\<lbrace>\<lambda>s. rests x s \<and> invs s \<and> no_vcpu_active (arch_state s)\<rbrace> maybe_handle_interrupt \<lbrace>\<lambda>_. rests x\<rbrace>"
proof -
  let ?P = "\<lambda>s. rests x s \<and> invs s \<and> no_vcpu_active (arch_state s)"
  have "\<lbrace>?P\<rbrace> handle_interrupt irq \<lbrace>\<lambda>_. rests x\<rbrace>" for irq
    unfolding handle_interrupt_def AARCH64_A.arch_mask_irq_signal_def
    by (wpsimp wp: signal_rests tick_rests Arch.reserved_no_change[where P="rests x"] get_cap_wp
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

lemma wait_rests:
  assumes st: "rests x st" "invs st" "x \<noteq> cur_thread st" and may: "may_wait aag C st"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_recv blocking \<lbrace>\<lambda>_. rests x\<rbrace>"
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
  have forget: "\<lbrace>\<lambda>s. s = st\<rbrace> delete_caller_cap ?t \<lbrace>\<lambda>_ s. rests x s \<and> invs s \<and> ?t \<noteq> x\<rbrace>"
  proof -
    have "\<lbrace>\<lambda>s. rests x s \<and> invs s\<rbrace> delete_caller_cap ?t \<lbrace>\<lambda>_. rests x\<rbrace>"
      unfolding delete_caller_cap_def by (rule forget_rests)
    then show ?thesis by (rule hoare_weaken_pre[OF hoare_vcg_conj_lift], wpsimp) (use st t in auto)
  qed
  have wait: "\<lbrace>\<lambda>s. s = st\<rbrace> delete_caller_cap ?t >>= (\<lambda>_. receive_ipc ?t (EndpointCap ep b R) blocking) \<lbrace>\<lambda>_. rests x\<rbrace>"
    for ep b R by (rule bind_wp_fwd, rule forget, rule receive_rests)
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

lemma answer_rests: "\<lbrace>\<lambda>s. rests x s \<and> may_answer s\<rbrace> handle_reply \<lbrace>\<lambda>_. rests x\<rbrace>"
  unfolding handle_reply_def
  apply (rule bind_wp[OF _ gets_sp])
  apply (rule bind_wp[OF _ get_cap_sp])
  apply (case_tac caller_cap; simp; (solves wpsimp)?)
  apply (rename_tac caller master R)
  apply (case_tac master; simp)
  apply (rule_tac S="AllowGrant \<notin> R" in hoare_gen_asm_spec)
   apply (auto simp: may_answer_def cte_wp_at_caps_of_state)[1]
  apply (simp, rule hoare_weaken_pre, rule reply_rests, simp add: cte_wp_at_caps_of_state)
  done

lemma listed_event_rests:
  assumes st: "rests x st" "x \<noteq> cur_thread st" "einvs st" "ct_active st" "schact_is_rct st"
      "pas_refined (limits aag U C V u) st"
    and may: "may_do aag U C (call_event c) st"
    and other: "has_message c \<Longrightarrow> c \<noteq> Yield \<Longrightarrow> \<not> asks st (InvokeTCB (tcb_invocation.Resume x))"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event (call_event c) \<lbrace>\<lambda>_. rests x\<rbrace>, \<lbrace>\<lambda>_. rests x\<rbrace>"
proof -
  have inv: "invs st" using st(3) by simp
  have asks: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking \<lbrace>\<lambda>_. rests x\<rbrace>, \<lbrace>\<lambda>_. rests x\<rbrace>"
    if "has_message c" "c \<noteq> Yield" "finds_capabilities st" "\<And>i. asks st i \<Longrightarrow> may_ask aag U C i st" for calling blocking
    by (rule invocation_rests[OF st that(3)]) (use other that in blast)
  have waits: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_recv b \<lbrace>\<lambda>_. rests x\<rbrace>" if "may_wait aag C st" for b
    by (rule wait_rests[OF st(1) inv st(2) that])
  have both: "\<lbrace>\<lambda>s. s = st\<rbrace> do handle_reply; handle_recv True od \<lbrace>\<lambda>_. rests x\<rbrace>"
    if m: "may_answer st" "\<forall>r s'. (r, s') \<in> fst (handle_reply st) \<longrightarrow> may_wait aag C s'"
  proof -
    have after: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_reply \<lbrace>\<lambda>_ s. rests x s \<and> invs s \<and> x \<noteq> cur_thread s \<and> may_wait aag C s\<rbrace>"
    proof (rule validI)
      fix s r s' assume "s = st" and "(r, s') \<in> fst (handle_reply s)"
      then have step: "(r, s') \<in> fst (handle_reply st)" by simp
      have "invs s'" by (rule use_valid[OF step hr_invs]) (use inv st(4) in simp)
      moreover have "rests x s'" by (rule use_valid[OF step answer_rests]) (simp add: st(1) m(1))
      moreover have "cur_thread s' = cur_thread st"
        using use_valid[OF step handle_reply_untouched[OF st(4) m(1)] refl] unfolding untouched_def by blast
      ultimately show "rests x s' \<and> invs s' \<and> x \<noteq> cur_thread s' \<and> may_wait aag C s'"
        using m(2) step st(2) by auto
    qed
    show ?thesis
      by (rule bind_wp_fwd, rule after, simp only: K_bind_def) (rule pointwise, elim conjE, rule wait_rests)
  qed
  have yield: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_yield \<lbrace>\<lambda>_. rests x\<rbrace>"
    unfolding handle_yield_def by (wpsimp simp: st(1))
  note calls = handle_send_def handle_call_def
  have liftwp: "\<lbrace>P\<rbrace> f \<lbrace>\<lambda>_. rests x\<rbrace> \<Longrightarrow> \<lbrace>P\<rbrace> liftE f \<lbrace>\<lambda>_. rests x\<rbrace>, \<lbrace>\<lambda>_. rests x\<rbrace>" for P and f :: "(det_state, unit) nondet_monad"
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

lemma call_rests:
  assumes "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. rests x\<rbrace>, \<lbrace>\<lambda>_ s. rests x s \<and> no_vcpu_active (arch_state s)\<rbrace>"
    and "invs st" "ev \<noteq> event.Interrupt \<longrightarrow> ct_active st"
    and step: "(r, s) \<in> fst (call_kernel ev st)"
  shows "rests x s"
proof -
  have i: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<top>\<top>\<rbrace>, \<lbrace>\<lambda>_. invs\<rbrace>"
    by (rule hoare_weaken_preE, rule hoare_strengthen_postE, rule valid_validE, rule he_invs) (use assms(2,3) in auto)
  have active: "activate_thread \<lbrace>rests x\<rbrace>"
    unfolding activate_thread_def
    apply (rule bind_wp[OF _ gets_sp], rule bind_wp[OF _ gts_sp])
    apply (rename_tac t y, case_tac y; simp)
           apply (wpsimp wp: state_rests Arch.arch_activate_idle_thread_its_states)+
     apply (auto simp: st_tcb_at_def obj_at_def)[1]
    apply (wpsimp wp: Arch.arch_activate_idle_thread_its_states)+
    done
  have "\<lbrace>\<lambda>s. s = st\<rbrace> call_kernel ev \<lbrace>\<lambda>_. rests x\<rbrace>"
    unfolding call_kernel_def
    apply (wp active schedule_its_states)
      apply (rule interrupt_rests)
     apply (rule hoare_strengthen_postE[OF both_outcomes[OF assms(1) i]]; simp)
    apply simp
    done
  from use_valid[OF step this] show ?thesis by simp
qed

section \<open>A stopped domain stays stopped until the monitor resumes it\<close>

text \<open>
  \<open>resting_step\<close> is a step of the monitor as in \<open>planned_step\<close>, but without a call to resume the
  thread \<open>x\<close>. Every other call on the list may be made, and any other domain may be resumed.
\<close>

definition resting_step :: "'a PAS \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> obj_ref \<Rightarrow> nat \<Rightarrow> obj_ref
    \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "resting_step aag use mt cn bits x = {(((tc, s), m, e), g'). (\<exists>uop. (((tc, s), m, e), g') \<in> Step (ADT_A uop) ())
     \<and> (ct_running s \<longrightarrow> cur_thread s = mt)
     \<and> (\<forall>ev r s1. m = KernelMode \<and> e = Some ev \<and> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)
          \<longrightarrow> no_vcpu_active (arch_state s1)
            \<and> (ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1
                \<and> (\<forall>p. c = Resume p \<longrightarrow> caps_of_state s1 (cn, place bits p) \<noteq> Some (ThreadCap x)))))}"

lemma resting_step_planned: "resting_step aag use mt cn bits x \<subseteq> planned_step aag use mt"
  by (rule subsetI, simp only: resting_step_def planned_step_def mem_Collect_eq split_beta) blast

text \<open>What must be true of the thread: it is stopped, and it is its domain's only thread.\<close>

definition at_rest :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> obj_ref \<Rightarrow> det_state \<Rightarrow> bool" where
  "at_rest aag U x s \<longleftrightarrow> stopped s x \<and> pasObjectAbs aag x \<in> U \<and> one_thread aag (pasObjectAbs aag x) s"

lemma at_rest_kept:
  assumes "at_rest aag U x st" "stopped s x" "\<And>q. pasObjectAbs aag q = pasObjectAbs aag x \<Longrightarrow> tcb_at q s = tcb_at q st"
  shows "at_rest aag U x s"
  using assms unfolding at_rest_def one_thread_def by blast

lemma kept_threads: "kept aag C M N S st s \<Longrightarrow> tcb_at q s = tcb_at q st"
  unfolding kept_view_def view_def by (auto simp: fun_eq_iff)

lemma stopped_not_running: "stopped st x \<Longrightarrow> ct_running st \<Longrightarrow> cur_thread st \<noteq> x"
  by (auto simp: stopped_def ct_in_state_def states_st)

context
  fixes aag :: "'a PAS" and U :: "'a set" and use :: "cptr \<Rightarrow> slot_use" and cn :: obj_ref and bits :: nat
    and mt :: obj_ref and st :: det_state and ev :: event and r s and u and x :: obj_ref
  assumes u: "u \<in> U" and run: "may_run aag U st" and plan: "on_plan aag U use cn bits mt st"
    and step: "(r, s) \<in> fst (call_kernel ev st)" and running: "ev \<noteq> event.Interrupt \<longrightarrow> ct_running st"
    and rest: "at_rest aag U x st"
begin

lemmas now = facts[OF u run plan step running]

lemma stopped_x: "rests x st" "stopped st x" using rest by (simp_all add: at_rest_def stopped_st)

lemma quiet_rest:
  assumes "ev = event.Interrupt" "no_vcpu_active (arch_state st)"
  shows "at_rest aag U x s"
proof (rule at_rest_kept[OF rest])
  have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. rests x\<rbrace>, \<lbrace>\<lambda>_ s. rests x s \<and> no_vcpu_active (arch_state s)\<rbrace>"
    unfolding assms(1) by simp (rule hoare_weaken_pre, rule interrupt_rests, use now(2) stopped_x assms(2) in simp)
  from call_rests[OF this now(2,4) step] show "stopped s x" by (simp add: stopped_st)
  show "tcb_at q s = tcb_at q st" for q by (rule kept_threads[OF quiet_entry[OF u run plan step running assms]])
qed

lemma untrusted_rest:
  assumes "enters aag u ev st"
  shows "at_rest aag U x s"
proof (cases "ct_running st")
  case False
  then have "ct_idle st" "ev = event.Interrupt" using run running by (auto simp: may_run_def)
  have "no_vcpu_active (arch_state st)"
    by (rule idle_no_vcpu[OF now(2) _ \<open>ct_idle st\<close>]) (use run in \<open>simp add: may_run_def\<close>)
  from quiet_rest[OF \<open>ev = event.Interrupt\<close> this] show ?thesis .
next
  case True
  have t: "pasObjectAbs aag (cur_thread st) = u" using assms True by (simp add: enters_def)
  have "tcb_at (cur_thread st) st" "tcb_at x st"
    using now(2) stopped_x(1) by (simp_all add: tcb_at_invs st_tcb_at_tcb_at)
  then have other: "pasObjectAbs aag x \<noteq> u"
    using rest stopped_not_running[OF stopped_x(2) True] t unfolding at_rest_def one_thread_def by metis
  note i = after_untrusted(3)[OF u run plan step running assms]
  have not_subject: "\<not> is_subject (for_state (running aag u) st) q" if "pasObjectAbs aag q = pasObjectAbs aag x" for q
    using that other by simp
  show ?thesis
  proof (rule at_rest_kept[OF rest])
    show "stopped s x" by (rule integrity_keeps_stopped[OF i not_subject stopped_x(2)]) simp
    show "tcb_at q s = tcb_at q st" if "pasObjectAbs aag q = pasObjectAbs aag x" for q
      by (rule object_kept_threads[OF objects_kept[OF i not_subject[OF that]]])
  qed
qed

lemma planned_rest:
  assumes ct: "ct_running st \<Longrightarrow> cur_thread st = mt" and vcpu: "no_vcpu_active (arch_state st)"
    and ev: "ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c st
        \<and> (\<forall>p. c = Resume p \<longrightarrow> caps_of_state st (cn, place bits p) \<noteq> Some (ThreadCap x)))"
  shows "at_rest aag U x s"
proof (cases "ev = event.Interrupt")
  case True
  then show ?thesis using quiet_rest vcpu by simp
next
  case False
  let ?C = "channels aag U st"
  obtain c where c: "ev = call_event c" "listed use c" "carries c st"
      "\<And>p. c = Resume p \<Longrightarrow> caps_of_state st (cn, place bits p) \<noteq> Some (ThreadCap x)"
    using False ev by blast
  have r: "ct_running st" using False running by simp
  note follows = plan_follows[OF u run plan step running ct[OF r]]
  have may: "may_do aag U ?C (call_event c) st"
    by (rule listed_call_allowed[OF _ run r follows(2,1) c(2,3)]) (use u in blast)
  have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. rests x\<rbrace>, \<lbrace>\<lambda>_. rests x\<rbrace>"
    unfolding c(1)
  proof (rule listed_event_rests[OF stopped_x(1) _ now(1) active_from_running[OF r] now(3,6) may])
    show "x \<noteq> cur_thread st" using stopped_not_running[OF stopped_x(2) r] by simp
    show "\<not> asks st (InvokeTCB (tcb_invocation.Resume x))" if "has_message c" "c \<noteq> Yield"
      using only_resume[OF follows(1) c(2,3) that, of x] c(4) now(2) by (auto simp: tcb_at_invs)
  qed
  moreover have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. pas_refined (limits aag U ?C {} u)\<rbrace>,
      \<lbrace>\<lambda>_ s. pas_refined (limits aag U ?C {} u) s \<and> no_vcpu_active (arch_state s)\<rbrace>"
    by (rule event_keeps_limits[OF u _ nothing_twice now(6,1,4,3) vcpu]) (use may c(1) in \<open>auto simp: channels_def\<close>)
  ultimately have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. rests x\<rbrace>, \<lbrace>\<lambda>_ s. rests x s \<and> no_vcpu_active (arch_state s)\<rbrace>"
    by (rule hoare_strengthen_postE[OF both_outcomes]) auto
  from call_rests[OF this now(2,4) step] have "stopped s x" by (simp add: stopped_st)
  moreover have "ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c st)"
    using c(1-3) by (intro disjI2 exI[of _ c] conjI)
  from planned_entry_on_plan(3)[OF u run plan step running ct vcpu this]
  have "tcb_at q s = tcb_at q st" for q by (rule kept_threads)
  ultimately show ?thesis by (rule at_rest_kept[OF rest])
qed

end

lemma machine_at_rest: "at_rest aag U x s \<Longrightarrow> only_machine s s' \<Longrightarrow> at_rest aag U x s'"
  unfolding only_machine_def by (auto simp: at_rest_def one_thread_def stopped_def states_def get_tcb_def)

lemma saved_at_rest:
  assumes "at_rest aag U x s" and step: "(r, s1) \<in> fst (save_registers tc (cur_thread s) s)"
  shows "at_rest aag U x s1"
proof (rule at_rest_kept[OF assms(1)])
  have "save_registers tc (cur_thread s) \<lbrace>\<lambda>s'. view s' = view s\<rbrace>" by (rule thread_set_view) (simp add: ran_tcb_cap_cases)
  from use_valid[OF step this refl] show "tcb_at q s1 = tcb_at q s" for q by (auto simp: view_def fun_eq_iff)
  have "save_registers tc (cur_thread s) \<lbrace>rests x\<rbrace>" by (rule thread_set_no_change_tcb_state) simp
  from use_valid[OF step this] assms(1) show "stopped s1 x" by (simp add: at_rest_def stopped_st)
qed

lemma untrusted_step_at_rest:
  assumes "(g, g') \<in> untrusted_step aag U" "may_go_on aag U g" "on_plan aag U use cn bits mt (snd (fst g))"
    and rest: "at_rest aag U x (snd (fst g))"
  shows "at_rest aag U x (snd (fst g'))"
proof -
  obtain tc s m e tc' s' m' e' where g: "g = ((tc, s), m, e)" "g' = ((tc', s'), m', e')" by (metis prod.exhaust)
  have ok: "may_run aag U s" and plan: "on_plan aag U use cn bits mt s" and rest': "at_rest aag U x s"
    using assms(2-4) g by simp_all
  from assms(1,2)[unfolded g] show ?thesis
  proof (cases rule: step_cases)
    case (enter u ev s1 r r1)
    have "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s1" using enter(5) by (simp add: enters_def)
    from untrusted_rest[OF enter(1,4) saved_on_plan[OF plan ok enter(1,2)] enter(3) this saved_at_rest[OF rest' enter(2)] enter(5)]
    show ?thesis by (simp add: g)
  next
    case (compute u uop r)
    have "only_machine s s'" by (rule use_valid[OF compute(4) program_only_machine]) (rule only_machine_refl)
    from machine_at_rest[OF rest' this(1)] show ?thesis by (simp add: g)
  next
    case (interrupt r)
    have "only_machine s s'" by (rule use_valid[OF interrupt(1) irq_only_machine]) (rule only_machine_refl)
    from machine_at_rest[OF rest' this(1)] show ?thesis by (simp add: g)
  qed
qed

lemma resting_step_at_rest:
  assumes step: "(g, g') \<in> resting_step aag use mt cn bits x" and go: "may_go_on aag U g"
    and plan: "on_plan aag U use cn bits mt (snd (fst g))" and some: "U \<noteq> {}"
    and rest: "at_rest aag U x (snd (fst g))"
  shows "at_rest aag U x (snd (fst g'))"
proof -
  obtain tc s m e tc' s' m' e' where g: "g = ((tc, s), m, e)" "g' = ((tc', s'), m', e')" by (metis prod.exhaust)
  obtain u where u: "u \<in> U" using some by blast
  have ok: "may_run aag U s" and plan': "on_plan aag U use cn bits mt s" and rest': "at_rest aag U x s"
    using go plan rest g by simp_all
  obtain uop where uop: "(((tc, s), m, e), ((tc', s'), m', e')) \<in> Step (ADT_A uop) ()"
    and mt: "ct_running s \<Longrightarrow> cur_thread s = mt"
    and entry: "\<And>ev r s1. m = KernelMode \<Longrightarrow> e = Some ev \<Longrightarrow> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)
          \<Longrightarrow> no_vcpu_active (arch_state s1)
            \<and> (ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1
                \<and> (\<forall>p. c = Resume p \<longrightarrow> caps_of_state s1 (cn, place bits p) \<noteq> Some (ThreadCap x))))"
    using step unfolding resting_step_def g by auto
  from uop go[unfolded g(1)] show ?thesis
  proof (cases rule: step_shape)
    case (enter ev r1 s1 r)
    note now = entry[OF enter(1,2,4)]
    note saved = saved_may_run[OF ok u enter(4)] saved_on_plan[OF plan' ok u enter(4)] saved_at_rest[OF rest' enter(4)]
    have "at_rest aag U x s'"
      by (rule planned_rest[OF u _ saved(2) enter(5) _ saved(3)]) (use saved(1) enter(3) mt now in auto)
    then show ?thesis by (simp add: g)
  next
    case machine
    from machine_at_rest[OF rest' this(1)] show ?thesis by (simp add: g)
  qed
qed

text \<open>
  The main result about runs. Once a domain is stopped, it is still stopped after any run of the
  untrusted parties and the monitor in which the monitor does not resume it. So the monitor
  decides when a stopped domain runs again, and no other party does.
\<close>

theorem stopped_until_resumed:
  assumes "(g, g') \<in> (untrusted_step aag U \<union> resting_step aag use mt cn bits x)\<^sup>*"
    and "may_go_on aag U g" "on_plan aag U use cn bits mt (snd (fst g))" "U \<noteq> {}"
    and "stopped (snd (fst g)) x" "pasObjectAbs aag x \<in> U" "one_thread aag (pasObjectAbs aag x) (snd (fst g))"
  shows "stopped (snd (fst g')) x"
proof -
  have "at_rest aag U x (snd (fst g')) \<and> may_go_on aag U g' \<and> on_plan aag U use cn bits mt (snd (fst g'))"
    using assms(1)
  proof (induction rule: rtrancl_induct)
    case base
    show ?case using assms(2-7) by (simp add: at_rest_def)
  next
    case (step g1 g2)
    then have go: "may_go_on aag U g1" and plan: "on_plan aag U use cn bits mt (snd (fst g1))"
      and rest: "at_rest aag U x (snd (fst g1))" by blast+
    have "(g1, g2) \<in> (untrusted_step aag U \<union> planned_step aag use mt)\<^sup>*"
      using step.hyps(2) resting_step_planned by blast
    from planned_run_keeps_plan[OF this go plan assms(4)] step.hyps(2) show ?case
      using untrusted_step_at_rest[OF _ go plan rest] resting_step_at_rest[OF _ go plan assms(4) rest] by blast
  qed
  then show ?thesis by (simp add: at_rest_def)
qed

section \<open>The conditions can hold\<close>

text \<open>
  The state \<open>agent_at_work\<close> has the agent running and the monitor waiting. Here the monitor's wait
  is over and it runs, with the call to suspend the agent in its registers. The first theorem is
  about such a state. The second needs one in which the agent is stopped already.
\<close>

context Arch begin

definition asking_tcb :: tcb where
  "asking_tcb = monitor_tcb\<lparr>tcb_state := Structures_A.Running, tcb_arch := arch_tcb_context_set
     (UserContext (user_fpu_state (arch_tcb_context_get default_arch_tcb))
       ((user_regs (arch_tcb_context_get default_arch_tcb))
         (cap_register := 3, msg_info_register := message_word 11 [] []))) default_arch_tcb\<rparr>"

definition monitor_at_work :: "thread_state \<Rightarrow> det_state" where
  "monitor_at_work y = agent_at_work\<lparr>kheap := (kheap agent_at_work)
     (endpoint \<mapsto> kernel_object.Endpoint IdleEP, monitor_thread \<mapsto> TCB asking_tcb,
      agent_thread \<mapsto> TCB (agent_tcb\<lparr>tcb_state := y\<rparr>)), cur_thread := monitor_thread\<rparr>"

lemma works_simps [simp]:
  "cdt (monitor_at_work y) = Map.empty" "cur_thread (monitor_at_work y) = monitor_thread"
  "idle_thread (monitor_at_work y) = idle_thread_ptr" "scheduler_action (monitor_at_work y) = resume_cur_thread"
  "machine_state (monitor_at_work y) = init_machine_state"
  "arch_state (monitor_at_work y) = arch_state agent_at_work"
  "interrupt_irq_node (monitor_at_work y) = interrupt_irq_node agent_at_work"
  "interrupt_states (monitor_at_work y) = interrupt_states agent_at_work"
  "cdt_list (monitor_at_work y) = (\<lambda>_. [])" "ready_queues (monitor_at_work y) = (\<lambda>_ _. [])"
  "cur_domain (monitor_at_work y) = 0"
  "kheap (monitor_at_work y) p = (if p = agent_thread then Some (TCB (agent_tcb\<lparr>tcb_state := y\<rparr>))
     else if p = monitor_thread then Some (TCB asking_tcb)
     else if p = endpoint then Some (kernel_object.Endpoint IdleEP) else kheap agent_at_work p)"
  by (simp_all add: monitor_at_work_def)

lemma works_view: "view (monitor_at_work y) = view agent_at_work"
proof -
  have "caps_of_state (monitor_at_work y) = caps_of_state agent_at_work"
    unfolding monitor_at_work_def
    by (rule ext) (auto simp: caps_of_state_def get_object_def gets_def get_def bind_def return_def assert_def
        get_cap_def split_def fail_def asking_tcb_def agent_tcb_def monitor_tcb_def assert_opt_def tcb_cnode_map_def
        split: option.splits kernel_object.splits)
  moreover have "tcb_at p (monitor_at_work y) = tcb_at p agent_at_work" for p
    by (auto simp: obj_at_def is_tcb)
  ultimately show ?thesis unfolding view_def by simp
qed

text \<open>How the kernel's functions run from a known state.\<close>

lemma run_bind: "f s = ({(r, s')}, False) \<Longrightarrow> (f >>= g) s = g r s'"
  by (simp add: bind_def)

lemma run_get_endpoint:
  "kheap s p = Some (kernel_object.Endpoint e) \<Longrightarrow> get_endpoint p s = ({(e, s)}, False)"
  by (simp add: get_simple_ko_def get_object_def bind_def gets_def get_def return_def assert_def a_type_def
      partial_inv_def gets_the_def assert_opt_def)

lemma run_set_endpoint:
  "kheap s p = Some (kernel_object.Endpoint e) \<Longrightarrow>
   set_endpoint p e' s = ({((), s\<lparr>kheap := (kheap s)(p \<mapsto> kernel_object.Endpoint e')\<rparr>)}, False)"
  by (simp add: set_simple_ko_def set_object_def get_object_def bind_def gets_def get_def return_def assert_def
      a_type_def partial_inv_def gets_the_def assert_opt_def put_def)

lemma run_set_state:
  assumes "kheap s t = Some (TCB tcb)" "t \<noteq> cur_thread s"
  shows "set_thread_state t y s = ({((), s\<lparr>kheap := (kheap s)(t \<mapsto> TCB (tcb\<lparr>tcb_state := y\<rparr>))\<rparr>)}, False)"
  using assms
  by (simp add: set_thread_state_def set_thread_state_act_def set_object_def get_object_def bind_def gets_def
      get_def return_def assert_def a_type_def gets_the_def assert_opt_def put_def get_tcb_def
      get_thread_state_def thread_get_def when_def)

lemma run_as_user:
  assumes "kheap s t = Some (TCB tcb)"
  shows "as_user t (modify f) s = ({((), s\<lparr>kheap := (kheap s)(t \<mapsto> TCB (tcb\<lparr>tcb_arch :=
    arch_tcb_context_set (f (arch_tcb_context_get (tcb_arch tcb))) (tcb_arch tcb)\<rparr>))\<rparr>)}, False)"
  using assms
  by (simp add: as_user_def set_object_def get_object_def bind_def gets_def get_def return_def assert_def
      a_type_def gets_the_def assert_opt_def put_def get_tcb_def select_f_def modify_def)

text \<open>The kernel's own functions lead from one state to the other, so its invariants hold there.\<close>

definition heap_with :: "tcb \<Rightarrow> tcb \<Rightarrow> obj_ref \<Rightarrow> kernel_object option" where
  "heap_with m a = (kheap agent_at_work)(endpoint \<mapsto> kernel_object.Endpoint IdleEP, monitor_thread \<mapsto> TCB m, agent_thread \<mapsto> TCB a)"

lemma heap_with_simps:
  "(heap_with m a)(monitor_thread \<mapsto> TCB m') = heap_with m' a"
  "(heap_with m a)(agent_thread \<mapsto> TCB a') = heap_with m a'"
  "heap_with m a monitor_thread = Some (TCB m)" "heap_with m a agent_thread = Some (TCB a)"
  by (auto simp: heap_with_def fun_eq_iff)

abbreviation between :: "tcb \<Rightarrow> tcb \<Rightarrow> det_state" where
  "between m a \<equiv> agent_at_work\<lparr>kheap := heap_with m a\<rparr>"

lemma between_caps:
  assumes "tcb_cnode_map m = tcb_cnode_map monitor_tcb" "tcb_cnode_map a = tcb_cnode_map agent_tcb"
  shows "caps_of_state (between m a) = caps_of_state agent_at_work"
proof (rule ext)
  fix slot :: cslot_ptr
  obtain p i where slot: "slot = (p, i)" by (cases slot)
  have h: "kheap (between m a) p = (if p = agent_thread then Some (TCB a) else if p = monitor_thread then Some (TCB m)
      else if p = endpoint then Some (kernel_object.Endpoint IdleEP) else kheap agent_at_work p)"
    by (simp add: heap_with_def)
  consider "p = agent_thread" | "p = monitor_thread" | "p = endpoint" | "p \<notin> {agent_thread, monitor_thread, endpoint}" by blast
  then show "caps_of_state (between m a) slot = caps_of_state agent_at_work slot"
  proof cases
    case 1
    then show ?thesis using thread_caps[of "between m a" p a i] thread_caps[of agent_at_work p agent_tcb i] h assms
      by (simp add: slot)
  next
    case 2
    then show ?thesis using thread_caps[of "between m a" p m i] thread_caps[of agent_at_work p monitor_tcb i] h assms
      by (simp add: slot)
  next
    case 3
    then show ?thesis using other_caps[of "between m a" p "kernel_object.Endpoint IdleEP" i]
        other_caps[of agent_at_work p "kernel_object.Endpoint (RecvEP [monitor_thread])" i] h by (simp add: slot)
  next
    case 4
    then have "kheap (between m a) p = kheap agent_at_work p" by (auto simp: heap_with_def)
    then show ?thesis unfolding slot by (auto simp: caps_of_state_def get_cap_def get_object_def bind_def gets_def
        get_def return_def assert_def gets_the_def assert_opt_def fail_def split: option.splits kernel_object.splits)
  qed
qed

lemma idle_apart: "idle_thread_ptr \<noteq> agent_thread" "idle_thread_ptr \<noteq> monitor_thread" "idle_thread_ptr \<noteq> endpoint"
proof -
  have "init_kheap idle_thread_ptr = Some (TCB init_idle_tcb)"
    by (simp add: init_kheap_defs ptr_defs kernel_elf_base_num)
  from old_belongs[OF this]
  show "idle_thread_ptr \<noteq> agent_thread" "idle_thread_ptr \<noteq> monitor_thread" "idle_thread_ptr \<noteq> endpoint" by auto
qed

lemma works_between: "monitor_at_work y = (between asking_tcb (agent_tcb\<lparr>tcb_state := y\<rparr>))\<lparr>cur_thread := monitor_thread\<rparr>"
  by (simp add: monitor_at_work_def heap_with_def)

lemma works_invs:
  assumes y: "y = Structures_A.Running \<or> y = Structures_A.Inactive"
  shows "invs (monitor_at_work y)"
proof -
  let ?m = "\<lambda>z. monitor_tcb\<lparr>tcb_state := z\<rparr>"
  let ?s1 = "between (?m Structures_A.Inactive) agent_tcb"
  let ?s2 = "between (?m Structures_A.Running) agent_tcb"
  let ?s3 = "between asking_tcb agent_tcb"
  let ?s4 = "?s3\<lparr>cur_thread := monitor_thread\<rparr>"
  have caps: "caps_of_state ?s1 = caps_of_state agent_at_work" "caps_of_state ?s4 = caps_of_state agent_at_work"
    using between_caps[of "?m Structures_A.Inactive" agent_tcb] between_caps[of asking_tcb agent_tcb]
    by (simp_all add: tcb_cnode_map_def asking_tcb_def)
  have between: "caps_of_state ?s3 = caps_of_state agent_at_work"
    by (rule between_caps) (simp_all add: tcb_cnode_map_def asking_tcb_def)
  have live: "ex_nonz_cap_to t agent_at_work" if "t = monitor_thread \<or> t = agent_thread" for t
  proof -
    have "st_tcb_at (Not \<circ> halted) t agent_at_work"
      using that by (auto simp: st_tcb_at_def obj_at_def monitor_tcb_def agent_tcb_def)
    then show ?thesis by (intro st_tcb_ex_cap[OF _ invs_iflive[OF agent_at_work_invs]]) (auto elim: pred_tcb_weakenE)
  qed
  have no_reply: "\<not> has_reply_cap t agent_at_work" for t
    by (auto simp: has_reply_cap_def is_reply_cap_to_def cte_wp_at_caps_of_state cap_defs dest!: every_cap)
  have waits: "tcb_state monitor_tcb = BlockedOnReceive endpoint \<lparr>receiver_can_grant = False\<rparr>"
    by (simp add: monitor_tcb_def)
  have first_heap: "(kheap agent_at_work)(endpoint \<mapsto> kernel_object.Endpoint IdleEP, monitor_thread \<mapsto> TCB (?m Structures_A.Inactive))
      = heap_with (?m Structures_A.Inactive) agent_tcb"
    by (rule ext) (simp add: heap_with_def)
  have e: "blocked_cancel_ipc (tcb_state monitor_tcb) monitor_thread agent_at_work = ({((), ?s1)}, False)"
    unfolding blocked_cancel_ipc_def
    apply (simp add: waits get_blocking_object_def)
    apply (subst run_bind[OF run_get_endpoint], simp)
    apply (simp add: get_ep_queue_def)
    apply (subst run_bind[OF run_set_endpoint], simp)
    apply (subst run_set_state, simp, simp)
    apply (simp add: first_heap)
    done
  have "((), ?s1) \<in> fst (blocked_cancel_ipc (tcb_state monitor_tcb) monitor_thread agent_at_work)" by (simp add: e)
  then have i1: "invs ?s1"
    by (rule use_valid[OF _ blocked_cancel_ipc_invs]) (use agent_at_work_invs in \<open>simp add: st_tcb_at_def obj_at_def\<close>)
  have "((), ?s2) \<in> fst (set_thread_state monitor_thread Structures_A.Running ?s1)"
    by (subst run_set_state[where tcb="?m Structures_A.Inactive"]) (simp_all add: heap_with_simps)
  then have i2: "invs ?s2"
    apply (rule use_valid[OF _ sts_invs_minor])
    using i1 live[of monitor_thread] no_reply[of monitor_thread] monitor_slots
    apply (simp add: ex_nonz_cap_to_def has_reply_cap_def cte_wp_at_caps_of_state caps has_caps idle_apart[symmetric] is_master_reply_cap_def)
    apply (simp add: st_tcb_at_def obj_at_def heap_with_def)
    done
  have "((), ?s3) \<in> fst (as_user monitor_thread (modify (\<lambda>uc. UserContext (user_fpu_state uc)
         ((user_regs uc)(cap_register := 3, msg_info_register := message_word 11 [] [])))) ?s2)"
    by (subst run_as_user[where tcb="?m Structures_A.Running"])
       (simp_all add: heap_with_simps asking_tcb_def monitor_tcb_def default_tcb_def)
  then have i3: "invs ?s3" by (rule use_valid[OF _ as_user_invs]) (rule i2)
  have "((), ?s4) \<in> fst (modify (cur_thread_update (\<lambda>_. monitor_thread)) ?s3)" by (simp add: modify_def bind_def get_def put_def)
  then have i4: "invs ?s4" by (rule use_valid[OF _ cur_thread_update_invs]) (use i3 in \<open>simp add: obj_at_def is_tcb heap_with_def\<close>)
  have "((), monitor_at_work y) \<in> fst (set_thread_state agent_thread y ?s4)"
    by (subst run_set_state[where tcb=agent_tcb]) (simp_all add: works_between heap_with_simps)
  then show ?thesis
    apply (rule use_valid[OF _ sts_invs_minor])
    using y i4 live[of agent_thread] no_reply[of agent_thread]
    apply (simp add: ex_nonz_cap_to_def has_reply_cap_def cte_wp_at_caps_of_state between idle_apart[symmetric])
    apply (auto simp: st_tcb_at_def obj_at_def heap_with_simps agent_tcb_def)
    done
qed

lemma works_running: "ct_running (monitor_at_work y)"
  by (simp add: ct_in_state_def st_tcb_at_def obj_at_def asking_tcb_def)

lemma works_channels:
  assumes y: "y = Structures_A.Running \<or> y = Structures_A.Inactive"
  shows "channels example {Agent} agent_at_work \<subseteq> channels example {Agent} (monitor_at_work y)"
proof -
  let ?s = "monitor_at_work y"
  have caps: "caps_of_state ?s = caps_of_state agent_at_work" using works_view[of y] by (simp add: view_def)
  have other: "kheap ?s p = kheap agent_at_work p \<or> (\<exists>t t'. kheap ?s p = Some (TCB t) \<and> kheap agent_at_work p = Some (TCB t'))
      \<or> (\<exists>t t'. kheap ?s p = Some (kernel_object.Endpoint t) \<and> kheap agent_at_work p = Some (kernel_object.Endpoint t'))" for p
    by simp
  have "vspace_objs_of ?s = vspace_objs_of agent_at_work"
  proof (rule ext)
    fix p show "vspace_objs_of ?s p = vspace_objs_of agent_at_work p"
      using other[of p] by (auto simp: opt_map_def)
  qed
  then have vrefs: "state_vrefs ?s = state_vrefs agent_at_work" by (intro state_vrefs_eqI) simp_all
  have threads: "thread_st_auth ?s p \<subseteq> thread_st_auth agent_at_work p" "thread_bound_ntfns ?s p = thread_bound_ntfns agent_at_work p"
      "state_hyp_refs_of ?s p = state_hyp_refs_of agent_at_work p" for p
    using y by (auto simp: thread_st_auth_def tcb_states_of_state_def thread_bound_ntfns_def get_tcb_def
        state_hyp_refs_of_def asking_tcb_def agent_tcb_def monitor_tcb_def default_tcb_def default_arch_tcb_def arch_tcb_context_set_def)
  have "state_objs_to_policy ?s \<subseteq> state_objs_to_policy agent_at_work"
  proof (clarsimp simp only: state_objs_to_policy_def caps vrefs ext[OF threads(2)] ext[OF threads(3)] works_simps)
    fix p a q
    assume "(p, a, q) \<in> state_bits_to_policy (caps_of_state agent_at_work) (thread_st_auth ?s)
      (thread_bound_ntfns agent_at_work) Map.empty (state_vrefs agent_at_work) (state_hyp_refs_of agent_at_work)"
    then show "(p, a, q) \<in> state_bits_to_policy (caps_of_state agent_at_work) (thread_st_auth agent_at_work)
      (thread_bound_ntfns agent_at_work) (cdt agent_at_work) (state_vrefs agent_at_work) (state_hyp_refs_of agent_at_work)"
      by (cases rule: state_bits_to_policy.cases) (auto intro: state_bits_to_policy.intros dest: subsetD[OF threads(1)])
  qed
  moreover have "state_asids_to_policy example ?s = state_asids_to_policy example agent_at_work"
    by (simp only: state_asids_to_policy_arch_def caps vrefs works_simps)
  moreover have "state_irqs_to_policy example ?s = state_irqs_to_policy example agent_at_work" by (simp add: caps)
  ultimately have "authority example ?s \<subseteq> authority example agent_at_work"
    unfolding authority_def auth_graph_map_def by auto
  then show ?thesis unfolding channels_def by blast
qed

lemma works_on_plan:
  assumes "y = Structures_A.Running \<or> y = Structures_A.Inactive"
  shows "on_plan example {Agent} example_use monitor_cnode 3 monitor_thread (monitor_at_work y)"
  by (rule view_on_plan[OF on_plan_witness agent_at_work_invs works_view works_channels[OF assms]])

lemma works_carries: "carries (Suspend 3) (monitor_at_work y)"
  by (simp add: carries_def register_of_def get_tcb_def asking_tcb_def arch_tcb_get_registers_def
      arch_tcb_context_get_def arch_tcb_context_set_def cap_register_def msg_info_register_def
      capRegister_def msgInfoRegister_def)

theorem suspend_witness:
  defines "st \<equiv> monitor_at_work Structures_A.Running"
  shows "on_plan example {Agent} example_use monitor_cnode 3 monitor_thread st" "cur_thread st = monitor_thread"
    and "invs st" "ct_running st" "example_use 3 = Thread"
    and "caps_of_state st (monitor_cnode, place 3 3) = Some (ThreadCap agent_thread)"
    and "carries (Suspend 3) st" "\<not> stopped st agent_thread"
  using works_view[of Structures_A.Running]
  by (simp_all add: st_def works_on_plan works_invs works_running works_carries view_def monitor_slots example_places
      example_use_def stopped_def states_def get_tcb_def)

theorem stopped_run_witness:
  defines "st \<equiv> monitor_at_work Structures_A.Inactive"
  shows "may_go_on example {Agent} ((tc, st), UserMode, None)"
    and "on_plan example {Agent} example_use monitor_cnode 3 monitor_thread st"
    and "stopped st agent_thread" "one_thread example (pasObjectAbs example agent_thread) st"
proof -
  have caps: "caps_of_state st = caps_of_state agent_at_work" and tcbs: "tcb_at p st = tcb_at p agent_at_work" for p
    using works_view[of Structures_A.Inactive] by (simp_all add: st_def view_def fun_eq_iff)
  show "on_plan example {Agent} example_use monitor_cnode 3 monitor_thread st" by (simp add: st_def works_on_plan)
  show "stopped st agent_thread" by (simp add: st_def stopped_def states_def get_tcb_def)
  show "one_thread example (pasObjectAbs example agent_thread) st"
    unfolding one_thread_def tcbs by (auto dest!: every_thread)
  have i: "invs st" by (simp add: st_def works_invs)
  have idle: "kheap agent_at_work idle_thread_ptr = Some (TCB init_idle_tcb)"
    by (rule old_object) (simp add: init_kheap_defs ptr_defs kernel_elf_base_num)
  have "valid_list st" by (simp add: st_def valid_list_2_def)
  moreover have "valid_sched st" using idle_apart
    by (auto simp: st_def valid_sched_def valid_queues_2_def ct_not_in_q_def valid_sched_action_def
      weak_valid_sched_action_def ct_in_cur_domain_2_def not_queued_def is_activatable_def valid_blocked_def
      valid_idle_etcb_def etcb_at'_def etcbs_of'_def pred_tcb_at_def obj_at_def st_tcb_at_kh_def obj_at_kh_def idle
      init_idle_tcb_def etcb_of_def asking_tcb_def agent_tcb_def monitor_tcb_def default_tcb_def
      default_domain_def in_cur_domain_def
      dest!: init_kheap_TCB elim!: heap_cases objects_cases split: option.splits kernel_object.splits if_split_asm)
  moreover have "set_apart example st"
  proof -
    note apart = agent_at_work_set_apart[unfolded set_apart_def]
    have "no_grant st"
      using apart unfolding no_grant_def caps by (auto simp: st_def asking_tcb_def split: if_split_asm)
    moreover have "channels_apart example st"
    proof -
      have "ep_at p st = ep_at p agent_at_work" "ntfn_at p st = ntfn_at p agent_at_work"
          "(\<exists>t. kheap st p = Some (TCB t)) = (\<exists>t. kheap agent_at_work p = Some (TCB t))" for p
        by (auto simp: st_def obj_at_def is_ep_def is_ntfn_def)
      with apart show ?thesis unfolding channels_apart_def by metis
    qed
    moreover have "own_caps example st" using apart unfolding own_caps_def caps by simp
    moreover have "own_derived example st" by (simp add: own_derived_def st_def)
    moreover have "own_tables example st"
    proof -
      have arch: "arch_state st = arch_state agent_at_work"
          "(kheap st p = Some (ArchObj ao)) = (kheap agent_at_work p = Some (ArchObj ao))" for p ao
        by (simp_all add: st_def)
      have "kheap st p = Some (TCB tcb) \<Longrightarrow> tcb_vcpu (tcb_arch tcb) = None \<or> kheap agent_at_work p = Some (TCB tcb)" for p tcb
        by (auto simp: st_def asking_tcb_def agent_tcb_def monitor_tcb_def default_tcb_def default_arch_tcb_def
            arch_tcb_context_set_def split: if_split_asm)
      with apart show ?thesis unfolding own_tables_def arch by blast
    qed
    ultimately show ?thesis by (simp add: set_apart_def)
  qed
  moreover have "irq_map_wellformed example st"
    using may_run_witness by (simp add: may_run_def st_def irq_map_wellformed_aux_def)
  moreover have "valid_cur_hyp st"
    by (simp add: st_def valid_cur_hyp_def valid_cur_vcpu_def active_cur_vcpu_of_def init_arch_state_def
          pred_tcb_at_def obj_at_def asking_tcb_def monitor_tcb_def default_tcb_def default_arch_tcb_def arch_tcb_context_set_def)
  moreover have "domain_sep_inv True st st"
    by (auto simp: domain_sep_inv_def cte_wp_at_caps_of_state caps cap_defs dest!: every_cap)
  ultimately have "may_run example {Agent} st"
    using i works_running[of Structures_A.Inactive] set_apart_keeps_rules[OF i]
    by (simp add: may_run_def schact_is_rct_def tcb_domain_map_wellformed_aux_def st_def)
  then show "may_go_on example {Agent} ((tc, st), UserMode, None)"
    using works_running[of Structures_A.Inactive] by (simp add: st_def)
qed

end

end
