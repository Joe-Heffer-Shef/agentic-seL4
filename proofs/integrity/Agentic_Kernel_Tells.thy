(*
 * What the kernel tells a thread. Its registers are all that can change, besides its message buffer. A thread of a domain learns nothing
 * from what others do, unless it waits for a message. The answer to its own request is one of three, and depends on the capability it used.
 *)

theory Agentic_Kernel_Tells
  imports Agentic_Servers_Show
begin

section \<open>What others can do to a thread's registers\<close>

type_synonym registers = "register \<Rightarrow> machine_word"

definition restarted :: "registers \<Rightarrow> registers" where
  "restarted r = r(AARCH64.NextIP := r AARCH64.FaultIP)"

lemma restarted_twice [simp]: "restarted (restarted r) = restarted r"
  by (simp add: restarted_def Arch.registers_apart)

fun listening :: "thread_state \<Rightarrow> bool" where
  "listening (BlockedOnReceive _ _) = True"
| "listening (BlockedOnNotification _) = True"
| "listening BlockedOnReply = True"
| "listening (BlockedOnSend _ d) \<longleftrightarrow> sender_is_call d \<and> (sender_can_grant d \<or> sender_can_grant_reply d)"
| "listening _ = False"

abbreviation regs_of :: "tcb \<Rightarrow> registers" where
  "regs_of tcb \<equiv> AARCH64_A.arch_tcb_get_registers (tcb_arch tcb)"

definition told_nothing :: "registers \<Rightarrow> registers \<Rightarrow> bool" where
  "told_nothing r r' \<longleftrightarrow> r' = r \<or> r' = restarted r"

lemma told_nothing_refl [simp]: "told_nothing r r" by (simp add: told_nothing_def)

lemma told_nothing_trans: "told_nothing r r1 \<Longrightarrow> told_nothing r1 r2 \<Longrightarrow> told_nothing r r2"
  unfolding told_nothing_def by auto

context Arch
begin

lemma four_registers: "length AARCH64_A.msg_registers = 4"
  by (simp add: AARCH64_A.msg_registers_def AARCH64.msgRegisters_def upto_enum_def fromEnum_def AARCH64.enum_register)

lemma registers_put: "AARCH64.user_regs (AARCH64.UserContext f r) = r"
  by simp

end

lemma object_deaf:
  assumes step: "integrity_obj_atomic aag activate subjects l ko ko'" and l: "l \<notin> subjects"
    and ko: "ko = Some (TCB tcb)" "\<not> listening (tcb_state tcb)"
  shows "\<exists>tcb'. ko' = Some (TCB tcb') \<and> \<not> listening (tcb_state tcb') \<and> told_nothing (regs_of tcb) (regs_of tcb')"
  using step
proof (cases rule: integrity_obj_atomic.cases)
  case troa_tcb_send
  then show ?thesis using ko
    by (cases "tcb_state tcb") (auto simp: direct_send_def indirect_send_def)
next
  case troa_tcb_call
  then show ?thesis using ko
    by (cases "tcb_state tcb") (auto simp: direct_call_def)
next
  case troa_tcb_reply
  then show ?thesis using ko by (cases "tcb_state tcb") auto
next
  case (troa_tcb_receive tcb0 tcb' new_st ep)
  then show ?thesis using ko
    by (cases "tcb_state tcb"; cases new_st) (auto simp: allowed_call_blocked_def call_blocked_def)
next
  case troa_tcb_activate
  then show ?thesis using ko
    by (auto simp: told_nothing_def restarted_def Arch.registers_put AARCH64_A.arch_tcb_get_registers_def AARCH64_A.arch_tcb_set_registers_def)
qed (use ko l in \<open>auto elim!: AARCH64.arch_integrity_obj_atomic.cases\<close>)

lemma thread_heap:
  "states s x = Some y \<and> registers_in x s = Some r \<longleftrightarrow> (\<exists>tcb. kheap s x = Some (TCB tcb) \<and> tcb_state tcb = y \<and> regs_of tcb = r)"
  by (auto simp: states_def registers_in_def get_tcb_def split: option.splits kernel_object.splits)

lemma others_tell_nothing:
  assumes "integrity aag X st s" "\<not> is_subject aag x"
    and x: "states st x = Some y" "registers_in x st = Some r" "\<not> listening y"
  shows "\<exists>y' r'. states s x = Some y' \<and> \<not> listening y' \<and> registers_in x s = Some r' \<and> told_nothing r r'"
proof -
  obtain tcb where t: "kheap st x = Some (TCB tcb)" "tcb_state tcb = y" "regs_of tcb = r"
    using x(1,2) thread_heap by metis
  have "integrity_obj aag (pasMayActivate aag) {pasSubject aag} (pasObjectAbs aag x) (kheap st x) (kheap s x)"
    using assms(1) unfolding integrity_subjects_def by blast
  then have "\<exists>tcb'. kheap s x = Some (TCB tcb') \<and> \<not> listening (tcb_state tcb') \<and> told_nothing r (regs_of tcb')"
    unfolding integrity_obj_def
  proof (induction rule: rtranclp_induct)
    case base then show ?case using t x(3) by auto
  next
    case (step y z)
    then obtain tcb1 where t1: "y = Some (TCB tcb1)" "\<not> listening (tcb_state tcb1)" "told_nothing r (regs_of tcb1)" by blast
    have "pasObjectAbs aag x \<notin> {pasSubject aag}" using assms(2) by auto
    from object_deaf[OF step.hyps(2) this t1(1,2)] show ?case using told_nothing_trans[OF t1(3)] by blast
  qed
  then show ?thesis using thread_heap by metis
qed

section \<open>What the kernel's own answer says\<close>

definition answer_regs :: "data \<Rightarrow> data list \<Rightarrow> registers \<Rightarrow> registers" where
  "answer_regs l msg r = (\<lambda>x. if x \<in> set (take (length msg) AARCH64_A.msg_registers) then msg ! the_index AARCH64_A.msg_registers x
      else (r(AARCH64_A.badge_register := 0)) x)
    (AARCH64_A.msg_info_register := message_info_to_data (MI (of_nat (length msg)) 0 0 l))"

definition accepted :: "registers \<Rightarrow> registers" where "accepted = answer_regs 0 []"
definition refused :: "registers \<Rightarrow> registers" where "refused = answer_regs 2 [0]"

lemma user_register:
  "\<lbrace>\<lambda>s. registers_in t s = Some r\<rbrace> as_user t (setRegister x v) \<lbrace>\<lambda>_ s. registers_in t s = Some (r(x := v))\<rbrace>"
  unfolding as_user_def
  apply (wpsimp wp: set_object_wp simp: split_def)
  apply (clarsimp simp: registers_in_def get_tcb_def AARCH64.setRegister_def AARCH64_A.arch_tcb_get_registers_def
      AARCH64_A.arch_tcb_context_set_def AARCH64_A.arch_tcb_context_get_def select_f_def in_monad
      modify_def get_def put_def bind_def AARCH64.user_context.sel fun_upd_def fun_eq_iff split: AARCH64.user_context.splits)
  done


lemma no_more: "zipWithM_x f xs [] = return ()"
  by (simp add: zipWithM_x_def zipWith_def sequence_x_def)

lemma set_mrs_exact:
  assumes "length msg \<le> 4"
  shows "\<lbrace>\<lambda>s. registers_in t s = Some r\<rbrace> set_mrs t buf msg \<lbrace>\<lambda>n s. n = of_nat (length msg) \<and>
     registers_in t s = Some (\<lambda>x. if x \<in> set (take (length msg) AARCH64_A.msg_registers) then msg ! the_index AARCH64_A.msg_registers x else r x)\<rbrace>"
proof -
  have none: "drop (length AARCH64_A.msg_registers) msg = []" using assms by (simp only: Arch.four_registers drop_eq_Nil)
  have m: "min (length AARCH64_A.msg_registers) (length msg) = length msg" "min (length msg) msg_max_length = length msg"
    using assms by (simp_all add: Arch.four_registers msg_max_length_def)
  let ?new = "\<lambda>r x. if x \<in> set (take (length msg) AARCH64_A.msg_registers) then msg ! the_index AARCH64_A.msg_registers x else r x"
  show ?thesis
    unfolding set_mrs_def none no_more m AARCH64_A.nat_to_len_def Let_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>tcb s. kheap s t = Some (TCB tcb) \<and> regs_of tcb = r"])
     apply (wp, clarsimp simp: registers_in_def get_tcb_def split: option.splits kernel_object.splits)
    apply (simp only: return_bind)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. registers_in t s = Some (?new r)"])
     apply (wp set_object_wp)
     apply (clarsimp simp only:)
     apply (simp add: registers_in_def get_tcb_def AARCH64_A.arch_tcb_get_registers_def AARCH64_A.arch_tcb_set_registers_def Arch.registers_put split del: if_split)
    apply (cases buf; simp add: K_bind_def; wp; simp)
    done
qed

lemma reply_exact:
  assumes "length msg \<le> 4"
  shows "\<lbrace>\<lambda>s. registers_in t s = Some r\<rbrace> reply_from_kernel t (l, msg) \<lbrace>\<lambda>_ s. registers_in t s = Some (answer_regs l msg r)\<rbrace>"
proof -
  let ?mid = "\<lambda>x. if x \<in> set (take (length msg) AARCH64_A.msg_registers) then msg ! the_index AARCH64_A.msg_registers x else (r(AARCH64_A.badge_register := 0)) x"
  have last: "\<lbrace>\<lambda>s. len = of_nat (length msg) \<and> registers_in t s = Some ?mid\<rbrace> set_message_info t (MI len 0 0 l) \<lbrace>\<lambda>_ s. registers_in t s = Some (answer_regs l msg r)\<rbrace>" for len
  proof (cases "len = of_nat (length msg)")
    case True
    show ?thesis unfolding set_message_info_def answer_regs_def True fun_app_def by (rule hoare_weaken_pre, rule user_register) simp
  qed simp
  show ?thesis
    unfolding reply_from_kernel_def
    apply simp
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. registers_in t s = Some r"], wp)
    apply (rule bind_wp_fwd, rule user_register)
    apply (rule bind_wp_fwd, rule set_mrs_exact[OF assms])
    apply (rule last)
    done
qed

section \<open>Requests that do not wait\<close>

definition awake :: "obj_ref \<Rightarrow> det_state \<Rightarrow> bool" where
  "awake t s \<longleftrightarrow> state_in (mail s) t \<in> {Some Structures_A.Restart, Some Structures_A.Running}"

abbreviation regs :: "obj_ref \<Rightarrow> registers \<Rightarrow> det_state \<Rightarrow> bool" where
  "regs t r s \<equiv> registers_in t s = Some r"

lemma transfer_others:
  assumes other: "t \<noteq> x"
  shows "do_ipc_transfer q ep b gp t \<lbrace>\<lambda>s. P (registers_in x s)\<rbrace>"
proof -
  have store: "store_word_offs p i v \<lbrace>\<lambda>s. P (registers_in x s)\<rbrace>" for p i v
    unfolding store_word_offs_def by (wpsimp wp: memory_registers)
  have writes: "as_user t f \<lbrace>\<lambda>s. P (registers_in x s)\<rbrace>" "set_mrs t buf msg \<lbrace>\<lambda>s. P (registers_in x s)\<rbrace>"
      "copy_mrs q sbuf t buf n \<lbrace>\<lambda>s. P (registers_in x s)\<rbrace>" "set_message_info t mi \<lbrace>\<lambda>s. P (registers_in x s)\<rbrace>"
      for f :: "'z user_monad" and buf msg sbuf n mi
    by (wp as_user_registers writes_registers | simp add: set_message_info_def other other[symmetric])+
  have fault: "make_fault_msg f q \<lbrace>\<lambda>s. P (registers_in x s)\<rbrace>" for f by (rule make_fault_message_inv)
  have extra: "set_extra_badge buf v n \<lbrace>\<lambda>s. P (registers_in x s)\<rbrace>" for buf v n
    unfolding set_extra_badge_def by (rule store)
  show ?thesis
    unfolding do_ipc_transfer_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. P (registers_in x s)"], wp)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. P (registers_in x s)"], rule thread_get_inv)
    unfolding do_normal_transfer_def do_fault_transfer_def transfer_caps_def
    by (wp writes fault transfer_caps_loop_pres insert_registers extra thread_get_wp' hoare_drop_imps | wpc | simp split del: if_split)+
qed

lemma caller_registers: "setup_caller_cap q r g \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding setup_caller_cap_def by (wpsimp wp: set_thread_state_registers insert_registers)

lemma send_keeps:
  "\<lbrace>\<lambda>s. regs t r s \<and> queues_ok (mail s) \<and> awake t s\<rbrace> send_ipc block call b gp gr t ep \<lbrace>\<lambda>_. regs t r\<rbrace>"
proof (rule pointwise, elim conjE)
  fix st assume st: "regs t r st" "queues_ok (mail st)" "awake t st"
  have other: "x \<noteq> t" if "endpoints st ep = Some (RecvEP (x # q))" for x q
    using st(2,3) that by (auto simp: mail_def awake_def dest!: spec[of _ ep])
  show "\<lbrace>\<lambda>s. s = st\<rbrace> send_ipc block call b gp gr t ep \<lbrace>\<lambda>_. regs t r\<rbrace>"
    unfolding send_ipc_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>k s. regs t r s \<and> endpoints st ep = Some k"])
     apply (wpsimp wp: get_simple_ko_wp simp: st(1))
     apply (simp add: endpoints_def obj_at_def)
    apply (rename_tac k, case_tac k; simp)
      apply (cases block; wpsimp wp: set_thread_state_registers set_object_ref_registers)
     apply (cases block; wpsimp wp: set_thread_state_registers set_object_ref_registers)
    apply (rename_tac q, case_tac q; simp)
    apply (rename_tac x xs)
    apply (rule hoare_gen_asm_conj)
    apply (drule other)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. regs t r"], wpsimp wp: set_object_ref_registers)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. regs t r"], wpsimp)
    apply (cases call; cases gp; cases gr;
        wpsimp wp: set_thread_state_registers set_object_ref_registers schedule_registers transfer_others caller_registers)
    done
qed

lemma send_call_leaves:
  "\<lbrace>\<lambda>s. queues_ok (mail s) \<and> awake t s\<rbrace> send_ipc True True b gp gr t ep \<lbrace>\<lambda>_ s. states s t \<noteq> Some Structures_A.Restart\<rbrace>"
proof (rule pointwise, elim conjE)
  fix st assume st: "queues_ok (mail st)" "awake t st"
  have other: "x \<noteq> t" if "endpoints st ep = Some (RecvEP (x # q))" for x q
    using st that by (auto simp: mail_def awake_def dest!: spec[of _ ep])
  show "\<lbrace>\<lambda>s. s = st\<rbrace> send_ipc True True b gp gr t ep \<lbrace>\<lambda>_ s. states s t \<noteq> Some Structures_A.Restart\<rbrace>"
    unfolding send_ipc_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>k s. s = st \<and> endpoints st ep = Some k"])
     apply (wpsimp wp: get_simple_ko_wp)
     apply (simp add: endpoints_def obj_at_def)
    apply (rename_tac k, case_tac k; simp)
      apply (wpsimp wp: set_state)
     apply (wpsimp wp: set_state)
    apply (rename_tac q, case_tac q; simp)
    apply (rename_tac x xs)
    apply (rule bind_wp_fwd[where Q'="\<top>\<top>"], wp)+
    apply (simp add: setup_caller_cap_def)
    apply (intro conjI impI; wpsimp wp: set_state insert_states)
    done
qed

definition deaf :: "obj_ref \<Rightarrow> det_state \<Rightarrow> bool" where
  "deaf t s \<longleftrightarrow> (\<exists>y. states s t = Some y \<and> \<not> listening y)"

lemma awake_deaf: "awake t s \<Longrightarrow> deaf t s"
  by (auto simp: awake_def deaf_def mail_def)

lemma cancel_receiver_registers: "cancel_ipc r \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>" by (rule cancel_registers)

lemma signal_keeps:
  "\<lbrace>\<lambda>s. regs t r s \<and> invs s \<and> deaf t s\<rbrace> send_signal n b \<lbrace>\<lambda>_. regs t r\<rbrace>"
proof (rule pointwise, elim conjE)
  fix st assume st: "regs t r st" "invs st" "deaf t st"
  have wake: "\<lbrace>regs t r\<rbrace> as_user x f \<lbrace>\<lambda>_. regs t r\<rbrace>" if "x \<noteq> t" for x and f :: "'z user_monad"
    by (rule as_user_registers[where P="\<lambda>v. v = Some r"]) (use that in simp)
  have queue: "x \<noteq> t" if "ko_at (kernel_object.Notification k) n st" "ntfn_obj k = WaitingNtfn (x # q)" for k x q
    using waits_for_signal[OF st(2) that, of x] st(3) by (auto simp: deaf_def)
  show "\<lbrace>\<lambda>s. s = st\<rbrace> send_signal n b \<lbrace>\<lambda>_. regs t r\<rbrace>"
    unfolding send_signal_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>k s. s = st \<and> ko_at (kernel_object.Notification k) n st"])
     apply (wpsimp wp: get_simple_ko_wp)
    apply (rule known(1))
    apply (rename_tac k, case_tac "ntfn_obj k"; simp)
      apply (case_tac "ntfn_bound_tcb k"; simp)
       apply (wpsimp wp: set_object_ref_registers simp: st(1))
      apply (rename_tac x)
      apply (rule_tac Q'="\<lambda>y s. regs t r s \<and> states st x = Some y" in bind_wp_fwd)
       apply (wpsimp wp: gts_wp simp: st(1))
       apply (simp add: states_st)
      apply (rename_tac y, case_tac "receive_blocked y"; simp)
       apply (rule hoare_gen_asm_conj)
       apply (subgoal_tac "x \<noteq> t")
        apply (wpsimp wp: wake schedule_registers set_thread_state_registers cancel_receiver_registers)
       apply (use st(3) in \<open>auto simp: deaf_def receive_blocked_def split: thread_state.splits\<close>)[1]
      apply (wpsimp wp: set_object_ref_registers)
     apply (rename_tac q)
     apply (simp add: update_waiting_ntfn_def)
     apply (case_tac q; simp)
     apply (drule(1) queue)
     apply (rule hoare_weaken_pre[where P'="regs t r"])
      apply (wpsimp wp: wake schedule_registers set_thread_state_registers set_object_ref_registers)
     apply (simp add: st(1))
    apply (rule hoare_weaken_pre[where P'="regs t r"])
     apply (wpsimp wp: set_object_ref_registers)
    apply (simp add: st(1))
    done
qed

context
  fixes st :: det_state and t :: obj_ref
  assumes flat: "\<And>c. can_use st t c \<Longrightarrow> \<not> is_cnode_cap c"
    and ok: "queues_ok (mail st)" "awake t st"
begin

lemma fault_keeps:
  assumes "regs t r st"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_fault t k \<lbrace>\<lambda>_. regs t r\<rbrace>"
proof -
  have send: "\<lbrace>\<lambda>s. s = st\<rbrace> do thread_set (tcb_fault_update h) t; send_ipc True True b gp True t ep od \<lbrace>\<lambda>_. regs t r\<rbrace>" for ep b h gp
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. regs t r s \<and> mail s = mail st"])
     apply (wpsimp wp: thread_set_registers simp: assms)
    apply (simp only: K_bind_def)
    apply (rule hoare_weaken_pre, rule send_keeps)
    using ok by (simp add: awake_def)
  have double: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_double_fault t x y \<lbrace>\<lambda>_. regs t r\<rbrace>" for x y
    unfolding handle_double_fault_def by (wpsimp wp: set_thread_state_registers simp: assms)
  have "\<lbrace>\<lambda>s. s = st\<rbrace> send_fault_ipc t k \<lbrace>\<lambda>_. regs t r\<rbrace>, \<lbrace>\<lambda>_ s. s = st\<rbrace>"
    unfolding send_fault_ipc_def Let_def cap_fault_on_failure_def fun_app_def
    apply (rule bindE_wp_fwd[where Q'="\<lambda>_ s. s = st"], wpsimp wp: thread_get_wp')
    apply (rule bindE_wp_fwd[where Q'="\<lambda>c s. s = st"])
     apply (rule handleE'_wp[where F="\<lambda>_ s. s = st"])
      apply wpsimp
     apply (rule hoare_strengthen_postE, rule own_lookup(1)[OF flat], assumption, simp, simp)
    apply (rename_tac cap, case_tac cap; simp split del: if_split; (solves wpsimp)?)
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

end

section \<open>The answer to a request\<close>

text \<open>\<open>addressed s c\<close>: the thread that runs has asked for something with the capability \<open>c\<close>, which its registers lead to.\<close>

definition addressed :: "det_state \<Rightarrow> cap \<Rightarrow> bool" where
  "addressed s c \<longleftrightarrow> (\<exists>info ptr found. message info ptr s \<and> (Inr found, s) \<in> fst (look_up (cur_thread s) info ptr s) \<and> fst (snd found) = c)"

fun can_send :: "cap \<Rightarrow> bool" where
  "can_send (EndpointCap _ _ R) \<longleftrightarrow> AllowWrite \<in> R"
| "can_send (NotificationCap _ _ R) \<longleftrightarrow> AllowWrite \<in> R"
| "can_send _ \<longleftrightarrow> False"

definition kernel_answer :: "det_state \<Rightarrow> bool \<Rightarrow> registers \<Rightarrow> registers \<Rightarrow> bool" where
  "kernel_answer s calling r r' \<longleftrightarrow> r' = r
     \<or> calling \<and> r' = accepted r \<and> (\<exists>n b R. addressed s (NotificationCap n b R) \<and> AllowWrite \<in> R)
     \<or> calling \<and> r' = refused r \<and> (\<exists>c. addressed s c \<and> \<not> can_send c)"

context
  fixes st :: det_state and aag :: "'a PAS" and C :: "'a set" and r :: registers
  assumes st: "einvs st" "ct_active st" "schact_is_rct st"
    and plain: "plain_thread aag C (cur_thread st) (view st)"
    and r: "registers_in (cur_thread st) st = Some r"
begin

lemma me_facts: "invs st" "queues_ok (mail st)" "awake (cur_thread st) st" "\<And>c. can_use st (cur_thread st) c \<Longrightarrow> \<not> is_cnode_cap c"
proof -
  show "invs st" using st by simp
  then show "queues_ok (mail st)" by (rule queues_from_invs)
  show "awake (cur_thread st) st" using active_state[OF st(2)] by (simp add: awake_def)
  show "\<And>c. can_use st (cur_thread st) c \<Longrightarrow> \<not> is_cnode_cap c" by (rule plain_flat[OF plain])
qed

lemma addressed_own: "addressed st c \<Longrightarrow> can_use st (cur_thread st) c"
proof -
  assume "addressed st c"
  then obtain info ptr found where f: "(Inr found, st) \<in> fst (look_up (cur_thread st) info ptr st)" "fst (snd found) = c"
    unfolding addressed_def by blast
  have "\<lbrace>\<lambda>s. s = st\<rbrace> look_up (cur_thread st) info ptr \<lbrace>\<lambda>r _. can_use st (cur_thread st) (fst (snd r))\<rbrace>, \<lbrace>\<lambda>_ _. True\<rbrace>"
    unfolding look_up_def fun_app_def cap_fault_on_failure_def
    apply (rule bindE_wp_fwd[where Q'="\<lambda>r _. can_use st (cur_thread st) (fst r)"])
     apply (rule handleE'_wp[where F="\<top>\<top>"], wpsimp)
     apply (rule hoare_strengthen_postE[OF own_lookup(2)[OF me_facts(4)]]; simp)
    apply (wpsimp wp: hoare_vcg_prop)
    done
  from yields[OF this f(1)] f(2) show ?thesis by simp
qed

lemma decode_own:
  assumes found: "message info ptr st" "(Inr found, st) \<in> fst (look_up (cur_thread st) info ptr st)"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> decode (cur_thread st) info ptr found
     \<lbrace>\<lambda>i _. (\<exists>ep b gr. i = InvokeEndpoint ep b False gr) \<or> (\<exists>n b R. i = InvokeNotification n b \<and> addressed st (NotificationCap n b R) \<and> AllowWrite \<in> R)\<rbrace>,
     \<lbrace>\<lambda>e _. e = InvalidCapability 0 \<and> (\<exists>c. addressed st c \<and> \<not> can_send c)\<rbrace>" (is "\<lbrace>_\<rbrace> _ \<lbrace>\<lambda>i _. ?Q i\<rbrace>, \<lbrace>\<lambda>e _. ?E e\<rbrace>")
proof -
  obtain slot cap extra buf where f: "found = (slot, cap, extra, buf)" by (cases found)
  have own: "addressed st cap" unfolding addressed_def by (rule exI[of _ info], rule exI[of _ ptr], rule exI[of _ found]) (simp add: found, simp add: f)
  have kind: "plain_cap aag C cap" using plain addressed_own[OF own] unfolding plain_own by blast
  have dec: "\<lbrace>\<top>\<rbrace> decode_invocation l args p sl cap ex \<lbrace>\<lambda>i _. ?Q i\<rbrace>, \<lbrace>\<lambda>e _. ?E e\<rbrace>" for l args p sl ex
  proof (cases cap)
    case (EndpointCap ep b R)
    then show ?thesis using own kind
      by (cases "AllowSend \<in> R"; simp add: decode_invocation_def; wp; fastforce)
  next
    case (NotificationCap n b R)
    then show ?thesis using own
      by (cases "AllowSend \<in> R"; simp add: decode_invocation_def; wp; fastforce)
  next
    case NullCap
    then show ?thesis using own by (simp add: decode_invocation_def; wp; fastforce)
  qed (use kind in simp_all)
  show ?thesis
    unfolding decode_def f prod.case fun_app_def
    apply (rule bindE_wp_fwd[where Q'="\<top>\<top>"], wpsimp)
    apply (rule dec)
    done
qed

lemma perform_own:
  assumes i: "(\<exists>ep b gr. i = InvokeEndpoint ep b False gr) \<or> (\<exists>n b. i = InvokeNotification n b)"
    and call: "calling \<Longrightarrow> blocking"
  shows "\<lbrace>\<lambda>s. invs s \<and> regs (cur_thread st) r s \<and> awake (cur_thread st) s \<and> cur_thread s = (cur_thread st)\<rbrace> perform_invocation blocking calling i
     \<lbrace>\<lambda>reply s. reply = [] \<and> regs (cur_thread st) r s \<and> (calling \<and> (\<exists>ep b gr. i = InvokeEndpoint ep b False gr) \<longrightarrow> states s (cur_thread st) \<noteq> Some Structures_A.Restart)\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
  using i
proof (elim disjE exE)
  fix ep b gr assume i: "i = InvokeEndpoint ep b False gr"
  have send: "\<lbrace>\<lambda>s. invs s \<and> regs (cur_thread st) r s \<and> awake (cur_thread st) s\<rbrace> send_ipc blocking calling b False gr (cur_thread st) ep
      \<lbrace>\<lambda>_ s. regs (cur_thread st) r s \<and> (calling \<longrightarrow> states s (cur_thread st) \<noteq> Some Structures_A.Restart)\<rbrace>"
  proof (rule hoare_weaken_pre, rule hoare_vcg_conj_lift, rule send_keeps)
    show "\<lbrace>\<lambda>s. queues_ok (mail s) \<and> awake (cur_thread st) s\<rbrace> send_ipc blocking calling b False gr (cur_thread st) ep \<lbrace>\<lambda>_ s. calling \<longrightarrow> states s (cur_thread st) \<noteq> Some Structures_A.Restart\<rbrace>"
      using call send_call_leaves[of "cur_thread st" b False gr ep] by (cases calling) (simp, wpsimp)
  qed (auto dest: queues_from_invs)
  show ?thesis unfolding i
    apply simp
    apply (rule bind_wp_fwd[where Q'="\<lambda>t s. t = (cur_thread st) \<and> invs s \<and> regs (cur_thread st) r s \<and> awake (cur_thread st) s"], wpsimp)
    apply (rename_tac t, case_tac "t = (cur_thread st)"; simp)
    apply (rule bind_wp_fwd, rule send)
    apply wpsimp
    done
next
  fix n b assume i: "i = InvokeNotification n b"
  show ?thesis unfolding i
    apply simp
    apply (rule bindE_wp_fwd[where Q'="\<lambda>_. regs (cur_thread st) r"])
     apply (simp only: liftE_validE)
     apply (rule hoare_weaken_pre, rule signal_keeps, simp add: awake_deaf)
    apply wpsimp
    done
qed

end

lemma yes_exact: "\<lbrace>\<lambda>s. registers_in t s = Some r\<rbrace> reply_from_kernel t (0, []) \<lbrace>\<lambda>_ s. registers_in t s = Some (accepted r)\<rbrace>"
  unfolding accepted_def by (rule reply_exact) simp

lemma no_exact: "\<lbrace>\<lambda>s. registers_in t s = Some r\<rbrace> reply_from_kernel t (2, [0]) \<lbrace>\<lambda>_ s. registers_in t s = Some (refused r)\<rbrace>"
  unfolding refused_def by (rule reply_exact) simp

context
  fixes st :: det_state and aag :: "'a PAS" and C :: "'a set" and r :: registers
  assumes st: "einvs st" "ct_active st" "schact_is_rct st"
    and plain: "plain_thread aag C (cur_thread st) (view st)"
    and r: "registers_in (cur_thread st) st = Some r"
begin

theorem invocation_tells:
  assumes call: "calling \<Longrightarrow> blocking"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking \<lbrace>\<lambda>_ s. \<exists>r'. regs (cur_thread st) r' s \<and> kernel_answer st calling r r'\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof -
  note own = me_facts[OF st plain r]
  let ?P = "\<lambda>s. \<exists>r'. regs (cur_thread st) r' s \<and> kernel_answer st calling r r'"
  have same: "?P s" if "regs (cur_thread st) r s" for s using that by (auto simp: kernel_answer_def)
  have carry_out: "\<lbrace>\<lambda>s. s = st \<and> valid_invocation i st \<and> ((\<exists>ep b gr. i = InvokeEndpoint ep b False gr)
          \<or> (\<exists>n b R. i = InvokeNotification n b \<and> addressed st (NotificationCap n b R) \<and> AllowWrite \<in> R))\<rbrace>
      doE without_preemption $ set_thread_state (cur_thread st) Restart;
            reply \<leftarrow> perform_invocation blocking calling i;
            without_preemption $ do
                state \<leftarrow> get_thread_state (cur_thread st);
                case state of
                      Restart \<Rightarrow> do
                          when calling $ reply_from_kernel (cur_thread st) (0, reply);
                          set_thread_state (cur_thread st) Running
                      od
                    | _ \<Rightarrow> return ()
            od
       odE \<lbrace>\<lambda>_. ?P\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>" for i
  proof (rule known(2)[OF _, simplified conj_assoc])
    assume "valid_invocation i st \<and> ((\<exists>ep b gr. i = InvokeEndpoint ep b False gr)
          \<or> (\<exists>n b R. i = InvokeNotification n b \<and> addressed st (NotificationCap n b R) \<and> AllowWrite \<in> R))"
    then have v: "valid_invocation i st" and i: "(\<exists>ep b gr. i = InvokeEndpoint ep b False gr)
          \<or> (\<exists>n b R. i = InvokeNotification n b \<and> addressed st (NotificationCap n b R) \<and> AllowWrite \<in> R)" by blast+
    have i': "(\<exists>ep b gr. i = InvokeEndpoint ep b False gr) \<or> (\<exists>n b. i = InvokeNotification n b)" using i by blast
    have now: "st_tcb_at active (cur_thread st) st" "invs st" using st(1,2) by (simp_all add: ct_in_state_def)
    have idle: "(cur_thread st) \<noteq> idle_thread st" using now by (auto dest: st_tcb_at_idle_thread)
    have cap: "ex_nonz_cap_to (cur_thread st) st" by (rule st_tcb_ex_cap[OF now(1) invs_iflive[OF now(2)]]) auto
    have refs: "st_tcb_at (\<lambda>x. tcb_st_refs_of x = tcb_st_refs_of Restart \<and> \<not> awaiting_reply x) (cur_thread st) st"
      by (rule pred_tcb_weakenE[OF now(1)]) (case_tac "itcb_state tcb"; simp)
    have awake': "st_tcb_at (\<lambda>x. \<not> halted x) (cur_thread st) st" by (rule pred_tcb_weakenE[OF now(1)]) (case_tac "itcb_state tcb"; simp)
    have a: "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state (cur_thread st) Restart \<lbrace>\<lambda>_ s. invs s \<and> regs (cur_thread st) r s \<and> awake (cur_thread st) s \<and> cur_thread s = (cur_thread st)\<rbrace>"
    proof -
      have a1: "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state (cur_thread st) Restart \<lbrace>\<lambda>_. invs\<rbrace>"
        by (rule hoare_weaken_pre, rule sts_invs_minor2) (simp add: refs[simplified] awake' now(2) cap idle)
      have a2: "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state (cur_thread st) Restart \<lbrace>\<lambda>_. awake (cur_thread st)\<rbrace>"
        unfolding awake_def by (rule hoare_weaken_pre, rule state_mail) (simp add: mail_def)
      have a3: "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state (cur_thread st) Restart \<lbrace>\<lambda>_. regs (cur_thread st) r\<rbrace>"
        by (rule hoare_weaken_pre, rule set_thread_state_registers) (simp add: r)
      have a4: "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state (cur_thread st) Restart \<lbrace>\<lambda>_ s. cur_thread s = (cur_thread st)\<rbrace>"
        by (rule hoare_weaken_pre, rule set_thread_state_ct) simp
      show ?thesis by (rule hoare_weaken_pre[OF hoare_vcg_conj_lift[OF a1 hoare_vcg_conj_lift[OF a3 hoare_vcg_conj_lift[OF a2 a4]]]]) simp
    qed
    note p = perform_own[OF st plain r i' call]
    have restart: "\<lbrace>\<lambda>s. regs (cur_thread st) r s \<and> \<not> (calling \<and> (\<exists>ep b gr. i = InvokeEndpoint ep b False gr))\<rbrace>
        do when calling (reply_from_kernel (cur_thread st) (0, [])); set_thread_state (cur_thread st) Running od \<lbrace>\<lambda>_. ?P\<rbrace>"
    proof (cases calling)
      case True
      have "\<lbrace>\<lambda>s. regs (cur_thread st) r s \<and> \<not> (\<exists>ep b gr. i = InvokeEndpoint ep b False gr)\<rbrace>
          reply_from_kernel (cur_thread st) (0, []) \<lbrace>\<lambda>_ s. regs (cur_thread st) (accepted r) s \<and> \<not> (\<exists>ep b gr. i = InvokeEndpoint ep b False gr)\<rbrace>"
        by (rule hoare_vcg_conj_lift, rule yes_exact) wp
      then show ?thesis
        apply (simp add: True)
        apply (rule bind_wp_fwd, assumption)
        apply (rule hoare_weaken_pre, rule set_thread_state_registers)
        using i True by (auto simp: kernel_answer_def)
    next
      case False
      show ?thesis
        apply (simp add: False)
        apply (rule hoare_weaken_pre, rule set_thread_state_registers)
        by (auto simp: kernel_answer_def)
    qed
    show "\<lbrace>\<lambda>s. s = st\<rbrace>
      doE without_preemption $ set_thread_state (cur_thread st) Restart;
            reply \<leftarrow> perform_invocation blocking calling i;
            without_preemption $ do
                state \<leftarrow> get_thread_state (cur_thread st);
                case state of
                      Restart \<Rightarrow> do
                          when calling $ reply_from_kernel (cur_thread st) (0, reply);
                          set_thread_state (cur_thread st) Running
                      od
                    | _ \<Rightarrow> return ()
            od
       odE \<lbrace>\<lambda>_. ?P\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
      apply (rule bindE_wp_fwd, subst fun_app_def, rule without_preemption_wp, rule a)
      apply (simp only: K_bind_def)
      apply (rule bindE_wp_fwd, rule p, assumption)
      apply (subst fun_app_def, rule without_preemption_wp)
      apply (rename_tac reply, case_tac "reply \<noteq> []", simp, simp only: not_not simp_thms fun_app_def)
      apply (rule bind_wp[OF _ gts_sp])
      apply (rename_tac state, case_tac "state = Structures_A.Restart")
       apply (simp only: thread_state.case K_bind_def)
       apply (rule hoare_weaken_pre, rule restart[unfolded K_bind_def])
       apply (clarsimp simp: states_st)
      apply (rule hoare_weaken_pre[where P'="regs (cur_thread st) r"])
       apply (case_tac state; simp; wpsimp simp: kernel_answer_def)
      apply simp
      done
  qed
  have body: "\<lbrace>\<lambda>s. s = st\<rbrace> syscall (look_up (cur_thread st) info ptr)
      (\<lambda>fault. when blocking $ handle_fault (cur_thread st) fault)
      (decode (cur_thread st) info ptr)
      (\<lambda>err. when calling $ reply_from_kernel (cur_thread st) $ msg_from_syscall_error err)
      (\<lambda>i. doE without_preemption $ set_thread_state (cur_thread st) Restart;
            reply \<leftarrow> perform_invocation blocking calling i;
            without_preemption $ do
                state \<leftarrow> get_thread_state (cur_thread st);
                case state of
                      Restart \<Rightarrow> do
                          when calling $ reply_from_kernel (cur_thread st) (0, reply);
                          set_thread_state (cur_thread st) Running
                      od
                    | _ \<Rightarrow> return ()
            od
       odE) \<lbrace>\<lambda>_. ?P\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    if m: "message info ptr st" for info ptr
  proof (rule syscall_valid[where P_flt="\<lambda>_ s. s = st" and P_err="\<lambda>e s. s = st \<and> e = InvalidCapability 0 \<and> (\<exists>c. addressed st c \<and> \<not> can_send c)"
          and P_no_err="\<lambda>i s. s = st \<and> valid_invocation i st \<and> ((\<exists>ep b gr. i = InvokeEndpoint ep b False gr)
             \<or> (\<exists>n b R. i = InvokeNotification n b \<and> addressed st (NotificationCap n b R) \<and> AllowWrite \<in> R))"
          and P_no_flt="\<lambda>found s. s = st \<and> (Inr found, st) \<in> fst (look_up (cur_thread st) info ptr st) \<and> decodable found st"])
    show "\<lbrace>\<lambda>s. s = st \<and> err = InvalidCapability 0 \<and> (\<exists>c. addressed st c \<and> \<not> can_send c)\<rbrace>
        when calling $ reply_from_kernel (cur_thread st) $ msg_from_syscall_error err \<lbrace>\<lambda>_. ?P\<rbrace>" for err
    proof (rule known(1))
      assume e: "err = InvalidCapability 0 \<and> (\<exists>c. addressed st c \<and> \<not> can_send c)"
      then have m: "msg_from_syscall_error err = (2, [0])" by simp
      show "\<lbrace>\<lambda>s. s = st\<rbrace> when calling $ reply_from_kernel (cur_thread st) $ msg_from_syscall_error err \<lbrace>\<lambda>_. ?P\<rbrace>"
      proof (cases calling)
        case True
        show ?thesis
          apply (simp only: True when_def if_True fun_app_def m)
          apply (rule hoare_strengthen_post, rule hoare_weaken_pre, rule no_exact[of _ r])
          using r e True by (auto simp: kernel_answer_def)
      next
        case False
        then show ?thesis using r by (wpsimp simp: kernel_answer_def)
      qed
    qed
    show "\<lbrace>\<lambda>s. s = st \<and> (Inr found, st) \<in> fst (look_up (cur_thread st) info ptr st) \<and> decodable found st\<rbrace>
        decode (cur_thread st) info ptr found
        \<lbrace>\<lambda>i s. s = st \<and> valid_invocation i st \<and> ((\<exists>ep b gr. i = InvokeEndpoint ep b False gr)
             \<or> (\<exists>n b R. i = InvokeNotification n b \<and> addressed st (NotificationCap n b R) \<and> AllowWrite \<in> R))\<rbrace>,
        \<lbrace>\<lambda>e s. s = st \<and> e = InvalidCapability 0 \<and> (\<exists>c. addressed st c \<and> \<not> can_send c)\<rbrace>" for found
    proof (rule known(2))
      assume f: "(Inr found, st) \<in> fst (look_up (cur_thread st) info ptr st) \<and> decodable found st"
      have a: "\<lbrace>\<lambda>s. s = st \<and> decodable found st\<rbrace> decode (cur_thread st) info ptr found
          \<lbrace>\<lambda>i s. s = st \<and> (Inr i, st) \<in> fst (decode (cur_thread st) info ptr found st) \<and> valid_invocation i st\<rbrace>,
          \<lbrace>\<lambda>e s. s = st \<and> (Inl e, st) \<in> fst (decode (cur_thread st) info ptr found st)\<rbrace>"
        by (rule remember_both[OF decode_inv decode_valid])
      show "\<lbrace>\<lambda>s. s = st\<rbrace> decode (cur_thread st) info ptr found
        \<lbrace>\<lambda>i s. s = st \<and> valid_invocation i st \<and> ((\<exists>ep b gr. i = InvokeEndpoint ep b False gr)
             \<or> (\<exists>n b R. i = InvokeNotification n b \<and> addressed st (NotificationCap n b R) \<and> AllowWrite \<in> R))\<rbrace>,
        \<lbrace>\<lambda>e s. s = st \<and> e = InvalidCapability 0 \<and> (\<exists>c. addressed st c \<and> \<not> can_send c)\<rbrace>"
        using a decode_own[OF st plain r m conjunct1[OF f]] f
        unfolding validE_def valid_def by (fastforce split: sum.splits)
    qed
    show "\<lbrace>\<lambda>s. s = st\<rbrace> look_up (cur_thread st) info ptr
        \<lbrace>\<lambda>found s. s = st \<and> (Inr found, st) \<in> fst (look_up (cur_thread st) info ptr st) \<and> decodable found st\<rbrace>, \<lbrace>\<lambda>_ s. s = st\<rbrace>"
      by (rule hoare_weaken_preE[OF hoare_strengthen_postE[OF remember_both[OF look_up_inv look_up_decodable]]])
         (use m st(1) in auto)
    show "\<lbrace>\<lambda>s. s = st\<rbrace> when blocking $ handle_fault (cur_thread st) f \<lbrace>\<lambda>_. ?P\<rbrace>" for f
    proof (cases blocking)
      case True
      have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_fault (cur_thread st) f \<lbrace>\<lambda>_. ?P\<rbrace>"
        by (rule hoare_strengthen_post, rule fault_keeps[OF own(4,2,3) r], assumption, erule same)
      then show ?thesis by (simp add: True when_def)
    next
      case False
      have "?P st" by (rule same[OF r])
      then show ?thesis by (simp add: False when_def valid_def return_def)
    qed
  qed (rule carry_out)
  show ?thesis
    unfolding handle_invocation_alt
    apply (rule bindE_wp_fwd[where Q'="\<lambda>t s. s = st \<and> t = (cur_thread st)"], wpsimp)
    apply (rename_tac t, case_tac "t \<noteq> (cur_thread st)", simp, simp only: not_not simp_thms)
    apply (rule bindE_wp_fwd[where Q'="\<lambda>info s. s = st \<and> (info, st) \<in> fst (get_message_info (cur_thread st) st)"])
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

end

section \<open>Waiting for a message\<close>

text \<open>A message is all that a wait can bring: its registers, the word about it, and its badge. The other registers stay.\<close>

definition message_places :: "register set" where
  "message_places = {AARCH64_A.badge_register, AARCH64_A.msg_info_register} \<union> set AARCH64_A.msg_registers"

definition message_only :: "registers \<Rightarrow> registers \<Rightarrow> bool" where
  "message_only r r' \<longleftrightarrow> (\<forall>x. x \<notin> message_places \<longrightarrow> r' x = r x)"

abbreviation message_regs :: "obj_ref \<Rightarrow> registers \<Rightarrow> det_state \<Rightarrow> bool" where
  "message_regs t r s \<equiv> \<exists>r'. regs t r' s \<and> message_only r r'"

fun can_receive :: "cap \<Rightarrow> bool" where
  "can_receive (EndpointCap _ _ R) \<longleftrightarrow> AllowRead \<in> R"
| "can_receive (NotificationCap _ _ R) \<longleftrightarrow> AllowRead \<in> R"
| "can_receive _ \<longleftrightarrow> False"

lemma place_set:
  assumes "x \<in> message_places"
  shows "\<lbrace>message_regs t r\<rbrace> as_user t (setRegister x v) \<lbrace>\<lambda>_. message_regs t r\<rbrace>"
proof (rule pointwise, elim exE conjE)
  fix s0 r' assume "regs t r' s0" "message_only r r'"
  then show "\<lbrace>\<lambda>s. s = s0\<rbrace> as_user t (setRegister x v) \<lbrace>\<lambda>_. message_regs t r\<rbrace>"
    by (intro hoare_strengthen_post[OF hoare_weaken_pre[OF user_register[of t r']]]) (use assms in \<open>auto simp: message_only_def\<close>)
qed

lemma message_arrives: "\<lbrace>message_regs t r\<rbrace> do_ipc_transfer q ep b gp t \<lbrace>\<lambda>_. message_regs t r\<rbrace>"
proof -
  let ?P = "message_regs t r"
  have lift: "f \<lbrace>?P\<rbrace>" if "\<And>P. f \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>" for f :: "(det_state, 'z) nondet_monad" by (rule that)
  have store: "store_word_offs p i v \<lbrace>?P\<rbrace>" for p i v
    unfolding store_word_offs_def by (wpsimp wp: memory_registers)
  have badge: "as_user t (setRegister AARCH64_A.badge_register v) \<lbrace>?P\<rbrace>" for v by (rule place_set) (simp add: message_places_def)
  have info: "set_message_info t mi \<lbrace>?P\<rbrace>" for mi
    unfolding set_message_info_def fun_app_def by (rule place_set) (simp add: message_places_def)
  have word: "as_user t (setRegister x v) \<lbrace>?P\<rbrace>" if "x \<in> set AARCH64_A.msg_registers" for x v
    by (rule place_set) (use that in \<open>simp add: message_places_def\<close>)
  have copy: "copy_mrs q sbuf t buf n \<lbrace>?P\<rbrace>" for sbuf buf n
    unfolding copy_mrs_def fun_app_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>h s. ?P s \<and> set h \<subseteq> set AARCH64_A.msg_registers"])
     apply (wp, simp add: set_take_subset)
    apply (rule hoare_gen_asm_conj)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. ?P"])
     apply (rule mapM_wp'[where P="?P"])
     apply (rule bind_wp_fwd[where Q'="\<lambda>_. ?P"], wpsimp wp: user_getreg_inv)
     apply (rule word, erule(1) subsetD)
    apply (wp mapM_wp' store | wpc | simp del: upt.simps)+
    done
  have words: "set_mrs t buf msg \<lbrace>?P\<rbrace>" for buf msg
    unfolding set_mrs_def
    apply (wp zipWithM_x_inv' store set_object_wp | wpc | simp del: upt.simps)+
    apply (auto simp: registers_in_def get_tcb_def AARCH64_A.arch_tcb_get_registers_def AARCH64_A.arch_tcb_set_registers_def
        Arch.registers_put message_only_def message_places_def dest: in_set_takeD split: option.splits kernel_object.splits)
    done
  have fault: "make_fault_msg f q \<lbrace>?P\<rbrace>" for f by (rule make_fault_message_inv)
  have extra: "set_extra_badge buf v n \<lbrace>?P\<rbrace>" for buf v n unfolding set_extra_badge_def by (rule store)
  have insert: "cap_insert c src dest \<lbrace>?P\<rbrace>" for c src dest by (rule insert_registers)
  show ?thesis
    unfolding do_ipc_transfer_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. ?P"], wp)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. ?P"], rule thread_get_inv)
    unfolding do_normal_transfer_def do_fault_transfer_def transfer_caps_def
    by (wp badge info copy words fault transfer_caps_loop_pres insert extra thread_get_wp' hoare_drop_imps | wpc | simp split del: if_split)+
qed

lemma delete_one_registers: "cap_delete_one slot \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
proof -
  have fast: "fast_finalise cap final \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>" for cap final
    by (cases cap; simp; (wp cancel_all_registers | simp)+)
  show ?thesis unfolding cap_delete_one_def by (wpsimp wp: fast empty_registers get_cap_wp simp: is_final_cap_def)
qed

lemma receive_brings:
  "\<lbrace>message_regs t r\<rbrace> receive_ipc t (EndpointCap ep b R) blocking \<lbrace>\<lambda>_. message_regs t r\<rbrace>"
proof -
  have badge: "as_user t (setRegister AARCH64_A.badge_register v) \<lbrace>message_regs t r\<rbrace>" for v by (rule place_set) (simp add: message_places_def)
  show ?thesis
    unfolding receive_ipc_def complete_signal_def do_nbrecv_failed_transfer_def
    by (wpsimp wp: badge message_arrives set_thread_state_registers[where P="\<lambda>v. \<exists>r'. v = Some r' \<and> message_only r r'"]
          schedule_registers[where P="\<lambda>v. \<exists>r'. v = Some r' \<and> message_only r r'"]
          set_object_ref_registers[where P="\<lambda>v. \<exists>r'. v = Some r' \<and> message_only r r'"]
          caller_registers[where P="\<lambda>v. \<exists>r'. v = Some r' \<and> message_only r r'"] gts_wp get_simple_ko_wp hoare_drop_imps hoare_vcg_all_lift)
qed

lemma receive_signal_brings:
  "\<lbrace>message_regs t r\<rbrace> receive_signal t (NotificationCap n b R) blocking \<lbrace>\<lambda>_. message_regs t r\<rbrace>"
proof -
  have badge: "as_user t (setRegister AARCH64_A.badge_register v) \<lbrace>message_regs t r\<rbrace>" for v by (rule place_set) (simp add: message_places_def)
  show ?thesis
    unfolding receive_signal_def do_nbrecv_failed_transfer_def
    by (wpsimp wp: badge set_thread_state_registers[where P="\<lambda>v. \<exists>r'. v = Some r' \<and> message_only r r'"]
          set_object_ref_registers[where P="\<lambda>v. \<exists>r'. v = Some r' \<and> message_only r r'"] get_simple_ko_wp)
qed

definition brought :: "det_state \<Rightarrow> obj_ref \<Rightarrow> registers \<Rightarrow> registers \<Rightarrow> bool" where
  "brought s t r r' \<longleftrightarrow> r' = r \<or> message_only r r' \<and> (\<exists>c. can_use s t c \<and> can_receive c)"

lemma wait_brings:
  assumes flat: "\<And>c. can_use st (cur_thread st) c \<Longrightarrow> \<not> is_cnode_cap c"
    and ok: "queues_ok (mail st)" "awake (cur_thread st) st" and r: "regs (cur_thread st) r st"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_recv blocking \<lbrace>\<lambda>_ s. \<exists>r'. regs (cur_thread st) r' s \<and> brought st (cur_thread st) r r'\<rbrace>"
proof -
  let ?t = "cur_thread st"
  let ?good = "\<lambda>s. \<exists>r'. regs ?t r' s \<and> brought st ?t r r'"
  have start: "message_regs ?t r st" using r by (simp add: message_only_def)
  have fault: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_fault ?t f \<lbrace>\<lambda>_. ?good\<rbrace>" for f
    by (rule hoare_strengthen_post, rule fault_keeps[OF flat ok r], assumption, rule exI[of _ r], simp add: brought_def)
  have wait: "\<lbrace>\<lambda>s. s = st\<rbrace> delete_caller_cap ?t >>= (\<lambda>_. receive_ipc ?t (EndpointCap ep b R) blocking) \<lbrace>\<lambda>_. ?good\<rbrace>"
    if "can_use st ?t (EndpointCap ep b R)" "AllowRead \<in> R" for ep b R
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. message_regs ?t r"])
     unfolding delete_caller_cap_def
     apply (rule hoare_weaken_pre, rule delete_one_registers, simp add: r message_only_def)
    apply (rule hoare_strengthen_post, rule receive_brings)
    using that unfolding brought_def by (blast intro: can_receive.simps(1)[THEN iffD2])
  have signal: "\<lbrace>\<lambda>s. s = st\<rbrace> receive_signal ?t (NotificationCap n b R) blocking \<lbrace>\<lambda>_. ?good\<rbrace>"
    if "can_use st ?t (NotificationCap n b R)" "AllowRead \<in> R" for n b R
    apply (rule hoare_strengthen_post, rule hoare_weaken_pre, rule receive_signal_brings[where r=r], rule_tac x=r in exI, simp add: r message_only_def)
    using that unfolding brought_def by (blast intro: can_receive.simps(2)[THEN iffD2])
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
    apply (rename_tac R, case_tac "AllowRead \<in> R"; simp)
     apply (rule bindE_wp_fwd[where Q'="\<lambda>_ s. s = st"], wpsimp wp: get_simple_ko_wp)
     apply (wpsimp wp: signal)
    apply wpsimp
    done
qed

section \<open>One whole kernel entry of a domain\<close>

fun waits_for :: "event \<Rightarrow> bool" where
  "waits_for (SyscallEvent SysRecv) = True"
| "waits_for (SyscallEvent SysNBRecv) = True"
| "waits_for (SyscallEvent SysReplyRecv) = True"
| "waits_for _ = False"

definition entry_answer :: "det_state \<Rightarrow> event \<Rightarrow> registers \<Rightarrow> registers \<Rightarrow> bool" where
  "entry_answer s ev r r' \<longleftrightarrow> kernel_answer s (ev = SyscallEvent SysCall) r r'
     \<or> waits_for ev \<and> message_only r r' \<and> (\<exists>c. can_use s (cur_thread s) c \<and> can_receive c)"

context Arch
begin

lemma vm_fault_quiet:
  assumes "\<And>x :: machine_word machine_monad. do_machine_op x \<lbrace>P\<rbrace>" "as_user t AARCH64.getRestartPC \<lbrace>P\<rbrace>"
  shows "\<lbrace>P\<rbrace> AARCH64_A.handle_vm_fault t f \<lbrace>\<lambda>_. P\<rbrace>, \<lbrace>\<lambda>_. P\<rbrace>"
  unfolding AARCH64_A.handle_vm_fault_def by (cases f; simp; wpsimp wp: assms)

lemma hypervisor_quiet:
  assumes "\<And>x :: machine_word machine_monad. do_machine_op x \<lbrace>P\<rbrace>" "\<And>k. \<lbrace>P\<rbrace> handle_fault t k \<lbrace>\<lambda>_. Q\<rbrace>"
  shows "\<lbrace>P\<rbrace> AARCH64_A.handle_hypervisor_fault t f \<lbrace>\<lambda>_. Q\<rbrace>"
  by (cases f; simp split del: if_split; wpsimp wp: assms)

end

lemma vm_fault_registers:
  "\<lbrace>\<lambda>s. Q (registers_in t s) \<and> mail s = m \<and> view s = v\<rbrace> AARCH64_A.handle_vm_fault t f
   \<lbrace>\<lambda>_ s. Q (registers_in t s) \<and> mail s = m \<and> view s = v\<rbrace>, \<lbrace>\<lambda>_ s. Q (registers_in t s) \<and> mail s = m \<and> view s = v\<rbrace>"
proof (rule Arch.vm_fault_quiet)
  show "do_machine_op x \<lbrace>\<lambda>s. Q (registers_in t s) \<and> mail s = m \<and> view s = v\<rbrace>" for x :: "machine_word machine_monad"
    by (rule hoare_vcg_conj_lift[OF memory_registers hoare_vcg_conj_lift]; wp)
  show "as_user t AARCH64.getRestartPC \<lbrace>\<lambda>s. Q (registers_in t s) \<and> mail s = m \<and> view s = v\<rbrace>" by (rule as_user_inv, rule Arch.restart_pc_inv)
qed

lemma activate_tells: "\<lbrace>regs t r\<rbrace> activate_thread \<lbrace>\<lambda>_ s. \<exists>r'. regs t r' s \<and> told_nothing r r'\<rbrace>"
proof -
  have run: "\<lbrace>regs t r\<rbrace> do pc \<leftarrow> as_user x AARCH64.getRestartPC; as_user x (AARCH64.setNextPC pc); set_thread_state x Structures_A.Running od
      \<lbrace>\<lambda>_ s. \<exists>r'. regs t r' s \<and> told_nothing r r'\<rbrace>" for x
  proof (cases "x = t")
    case False
    have keep: "\<lbrace>regs t r\<rbrace> as_user x f \<lbrace>\<lambda>_. regs t r\<rbrace>" for f :: "'z user_monad"
      by (rule as_user_registers[where P="\<lambda>v. v = Some r"]) (use False in simp)
    show ?thesis
      apply (rule hoare_strengthen_post[where Q'="\<lambda>_. regs t r"])
       apply (wpsimp wp: keep set_thread_state_registers)
      by (auto simp: told_nothing_def)
  next
    case True
    have read: "\<lbrace>regs t r\<rbrace> as_user t AARCH64.getRestartPC \<lbrace>\<lambda>pc s. regs t r s \<and> pc = r AARCH64.FaultIP\<rbrace>"
      apply (rule validI)
      apply (clarsimp simp: as_user_def registers_in_def in_monad AARCH64.getRestartPC_def AARCH64.getRegister_def gets_the_def select_f_def
        gets_def get_def AARCH64_A.arch_tcb_context_get_def AARCH64_A.arch_tcb_get_registers_def AARCH64_A.arch_tcb_context_set_def set_object_def
        get_object_def get_tcb_def split: option.splits kernel_object.splits)
      done
    show ?thesis unfolding True
      apply (rule bind_wp_fwd, rule read)
      apply (rule hoare_gen_asm_conj)
      apply (rule bind_wp_fwd[where Q'="\<lambda>_. regs t (restarted r)"])
       apply (rule hoare_strengthen_post, simp add: AARCH64.setNextPC_def, rule user_register)
       apply (simp add: restarted_def fun_upd_def)
      apply (simp only: K_bind_def)
      apply (rule hoare_weaken_pre, rule set_thread_state_registers)
      apply (auto simp: told_nothing_def)
      done
  qed
  have same: "\<lbrace>regs t r\<rbrace> f \<lbrace>\<lambda>_ s. \<exists>r'. regs t r' s \<and> told_nothing r r'\<rbrace>" if "\<lbrace>regs t r\<rbrace> f \<lbrace>\<lambda>_. regs t r\<rbrace>" for f :: "(det_state, 'z) nondet_monad"
    by (rule hoare_strengthen_post[OF that]) (auto simp: told_nothing_def)
  show ?thesis
    unfolding activate_thread_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. regs t r"], wp)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. regs t r"], wpsimp wp: gts_wp)
    apply (rename_tac x y, case_tac y; simp)
      apply (rule same, wp)
     apply (rule run[simplified K_bind_def])
    apply (rule same, wp Arch.arch_activate_idle_thread_its_registers)
    done
qed

lemma entry_ends:
  assumes "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_ s. \<exists>r'. regs t r' s \<and> A r'\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>" and step: "(x, s) \<in> fst (call_kernel ev st)"
  shows "\<exists>r1 r'. A r1 \<and> told_nothing r1 r' \<and> regs t r' s"
proof -
  have act: "\<lbrace>\<lambda>s. s = s0\<rbrace> activate_thread \<lbrace>\<lambda>_ s. \<exists>r1 r'. A r1 \<and> told_nothing r1 r' \<and> regs t r' s\<rbrace>" if "regs t r0 s0" "A r0" for s0 r0
    by (rule hoare_strengthen_post[OF hoare_weaken_pre[OF activate_tells[of t r0]]]) (use that in blast)+
  have "\<lbrace>\<lambda>s. s = st\<rbrace> call_kernel ev \<lbrace>\<lambda>_ s. \<exists>r1 r'. A r1 \<and> told_nothing r1 r' \<and> regs t r' s\<rbrace>"
    unfolding call_kernel_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. \<exists>r'. regs t r' s \<and> A r'"])
     apply (rule validE_valid, rule handleE_wp[where F="\<lambda>_ _. False"], simp)
     apply (rule assms(1))
    apply (simp only: K_bind_def)
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. \<exists>r'. regs t r' s \<and> A r'"])
     apply (rule schedule_its_registers[where P="\<lambda>v. \<exists>r'. v = Some r' \<and> A r'"])
    apply (rule pointwise, elim exE conjE, rule act, assumption+)
    done
  from use_valid[OF step this] show ?thesis by blast
qed

context
  fixes st :: det_state and aag :: "'a PAS" and C :: "'a set" and r :: registers
  assumes st: "einvs st" "ct_active st" "schact_is_rct st" and answer: "may_answer st"
    and plain: "plain_thread aag C (cur_thread st) (view st)"
    and r: "registers_in (cur_thread st) st = Some r"
begin

lemma event_tells:
  assumes ev: "ev \<noteq> event.Interrupt"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_ s. \<exists>r'. regs (cur_thread st) r' s \<and> entry_answer st ev r r'\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof -
  let ?good = "\<lambda>s. \<exists>r'. regs (cur_thread st) r' s \<and> entry_answer st ev r r'"
  note own = me_facts[OF st plain r]
  have same: "?good s" if "regs (cur_thread st) r s" for s using that by (auto simp: entry_answer_def kernel_answer_def)
  have fault: "\<lbrace>\<lambda>s. regs (cur_thread st) r s \<and> mail s = mail st \<and> view s = view st\<rbrace> handle_fault (cur_thread st) f \<lbrace>\<lambda>_. ?good\<rbrace>" for f
  proof (rule pointwise, elim conjE)
    fix s0 assume s0: "regs (cur_thread st) r s0" "mail s0 = mail st" "view s0 = view st"
    have "\<lbrace>\<lambda>s. s = s0\<rbrace> handle_fault (cur_thread st) f \<lbrace>\<lambda>_. regs (cur_thread st) r\<rbrace>"
      by (rule fault_keeps[OF _ _ _ s0(1)]) (use own(2-4) s0(2,3) in \<open>simp_all add: own_view[OF s0(3)] awake_def\<close>)
    then show "\<lbrace>\<lambda>s. s = s0\<rbrace> handle_fault (cur_thread st) f \<lbrace>\<lambda>_. ?good\<rbrace>" by (rule hoare_strengthen_post) (rule same)
  qed
  have first: "\<lbrace>\<lambda>s. s = st\<rbrace> gets cur_thread >>= g \<lbrace>\<lambda>_. ?good\<rbrace>"
    if "\<lbrace>\<lambda>s. regs (cur_thread st) r s \<and> mail s = mail st \<and> view s = view st\<rbrace> g (cur_thread st) \<lbrace>\<lambda>_. ?good\<rbrace>" for g :: "obj_ref \<Rightarrow> (det_state, unit) nondet_monad"
    apply (rule bind_wp_fwd[where Q'="\<lambda>t s. s = st \<and> t = (cur_thread st)"], wpsimp)
    apply (rule known(1), simp)
    apply (rule hoare_weaken_pre, rule that)
    by (simp add: r)
  show ?thesis
  proof (cases ev)
    case (SyscallEvent call)
    have asks: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking \<lbrace>\<lambda>_. ?good\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
      if "calling \<longleftrightarrow> ev = SyscallEvent SysCall" "calling \<Longrightarrow> blocking" for calling blocking
      by (rule hoare_strengthen_postE[OF invocation_tells[OF st plain r that(2)]]) (use that(1) in \<open>auto simp: entry_answer_def\<close>)
    have waits: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_recv b \<lbrace>\<lambda>_. ?good\<rbrace>" if "waits_for ev" for b
      by (rule hoare_strengthen_post, rule wait_brings[OF own(4,2,3) r], assumption) (use that in \<open>auto simp: brought_def entry_answer_def kernel_answer_def\<close>)
    note reply = handle_reply_untouched[OF st(2) answer]
    have answers: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_reply \<lbrace>\<lambda>_. ?good\<rbrace>"
      by (rule hoare_strengthen_post, rule reply, rule same) (simp add: untouched_def r)
    have both: "\<lbrace>\<lambda>s. s = st\<rbrace> do handle_reply; handle_recv True od \<lbrace>\<lambda>_. ?good\<rbrace>" if w: "waits_for ev"
    proof -
      let ?mid = "\<lambda>s. (calm_mail (cur_thread st) (mail st) (mail s) \<and> untouched st (cur_thread st) ((cur_thread st), tcb_cnode_index 3) s) \<and> invs s"
      have a: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_reply \<lbrace>\<lambda>_. ?mid\<rbrace>"
        by (rule hoare_weaken_pre, rule hoare_vcg_conj_lift[OF hoare_vcg_conj_lift[OF handle_reply_calm[of st] reply] hr_invs])
           (use own(1-3) st(2) answer in \<open>auto simp: awake_def\<close>)
      have b: "\<lbrace>?mid\<rbrace> handle_recv True \<lbrace>\<lambda>_. ?good\<rbrace>"
      proof (rule pointwise, elim conjE)
        fix s1 assume s1: "calm_mail (cur_thread st) (mail st) (mail s1)" "untouched st (cur_thread st) ((cur_thread st), tcb_cnode_index 3) s1" "invs s1"
        have cur: "cur_thread s1 = (cur_thread st)" and r1: "regs (cur_thread st) r s1" using s1(2) r by (simp_all add: untouched_def)
        have caps: "caps_of_state s1 p = caps_of_state st p" if "p \<noteq> ((cur_thread st), tcb_cnode_index 3)" for p
          using s1(2) that by (cases p) (simp add: untouched_def)
        have table: "caps_of_state s1 ((cur_thread st), tcb_cnode_index 0) = caps_of_state st ((cur_thread st), tcb_cnode_index 0)"
          by (rule caps) (simp add: tcb_cnode_index_def to_bl_1)
        have mine: "can_use st (cur_thread st) c" if "can_use s1 (cur_thread st) c" for c
        proof -
          from that obtain q n b i where q: "caps_of_state s1 ((cur_thread st), tcb_cnode_index 0) = Some (CNodeCap q n b)" "caps_of_state s1 (q, i) = Some c"
            unfolding can_use_def by blast
          have "\<not> tcb_at q s1" by (rule cnode_not_thread[OF s1(3) q(1)])
          moreover have "tcb_at (cur_thread st) s1" using tcb_at_invs[OF s1(3)] cur by simp
          ultimately have "(q, i) \<noteq> ((cur_thread st), tcb_cnode_index 3)" by auto
          then show ?thesis using q caps table unfolding can_use_def by metis
        qed
        have t: "awake (cur_thread st) s1" using s1(1) own(3) by (simp add: calm_mail_def awake_def)
        show "\<lbrace>\<lambda>s. s = s1\<rbrace> handle_recv True \<lbrace>\<lambda>_. ?good\<rbrace>"
          by (rule hoare_strengthen_post, rule wait_brings[of s1, unfolded cur, OF own(4)[OF mine] queues_from_invs[OF s1(3)] t r1], assumption)
             (use w mine in \<open>auto simp: brought_def entry_answer_def kernel_answer_def\<close>)
      qed
      show ?thesis by (rule bind_wp_fwd, rule a, simp only: K_bind_def, rule b)
    qed
    have yield: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_yield \<lbrace>\<lambda>_. ?good\<rbrace>"
      unfolding handle_yield_def
      by (rule hoare_strengthen_post[where Q'="\<lambda>_. regs (cur_thread st) r"], wpsimp wp: sched_registers simp: r, rule same)
    note asked = SyscallEvent
    show ?thesis
    proof (cases call)
      case SysSend with asked show ?thesis using asks[of False True] by (simp add: handle_send_def)
    next
      case SysNBSend with asked show ?thesis using asks[of False False] by (simp add: handle_send_def)
    next
      case SysCall with asked show ?thesis using asks[of True True] by (simp add: handle_call_def)
    next
      case SysRecv with asked show ?thesis using waits[of True] by simp
    next
      case SysNBRecv with asked show ?thesis using waits[of False] by simp
    next
      case SysReplyRecv with asked show ?thesis using both by simp
    next
      case SysReply with asked show ?thesis using answers by simp
    next
      case SysYield with asked show ?thesis using yield by simp
    qed
  next
    case Interrupt
    then show ?thesis using assms by simp
  next
    case (UnknownSyscall n)
    then show ?thesis by simp (rule first[unfolded UnknownSyscall], wp fault[unfolded UnknownSyscall])
  next
    case (UserLevelFault a b)
    then show ?thesis by simp (rule first[unfolded UserLevelFault], wp fault[unfolded UserLevelFault])
  next
    case (VMFaultEvent f)
    let ?P = "\<lambda>s. regs (cur_thread st) r s \<and> mail s = mail st \<and> view s = view st"
    have "\<lbrace>?P\<rbrace> AARCH64_A.handle_vm_fault (cur_thread st) f \<lbrace>\<lambda>_. ?P\<rbrace>, \<lbrace>\<lambda>_. ?P\<rbrace>" by (rule vm_fault_registers[where Q="\<lambda>v. v = Some r"])
    then have "\<lbrace>?P\<rbrace> AARCH64_A.handle_vm_fault (cur_thread st) f \<lbrace>\<lambda>_. ?good\<rbrace>, \<lbrace>\<lambda>_. ?P\<rbrace>" by (rule hoare_strengthen_postE; blast intro: same)
    then have "\<lbrace>?P\<rbrace> AARCH64_A.handle_vm_fault (cur_thread st) f <catch> handle_fault (cur_thread st) \<lbrace>\<lambda>_. ?good\<rbrace>" by (rule catch_wp[OF fault])
    then have "\<lbrace>?P\<rbrace> do AARCH64_A.handle_vm_fault (cur_thread st) f <catch> handle_fault (cur_thread st); return () od \<lbrace>\<lambda>_. ?good\<rbrace>"
      by (rule bind_wp_fwd) wp
    then show ?thesis unfolding VMFaultEvent by simp (rule first[unfolded VMFaultEvent], simp)
  next
    case (HypervisorEvent f)
    let ?P = "\<lambda>s. regs (cur_thread st) r s \<and> mail s = mail st \<and> view s = view st"
    have machine: "do_machine_op x \<lbrace>?P\<rbrace>" for x by (rule hoare_vcg_conj_lift[OF memory_registers hoare_vcg_conj_lift]; wp)
    have "\<lbrace>?P\<rbrace> AARCH64_A.handle_hypervisor_fault (cur_thread st) f \<lbrace>\<lambda>_. ?good\<rbrace>" by (rule Arch.hypervisor_quiet, rule machine, rule fault)
    then show ?thesis unfolding HypervisorEvent by simp (rule first[unfolded HypervisorEvent], simp)
  qed
qed

theorem request_tells:
  assumes "ev \<noteq> event.Interrupt" and step: "(x, s) \<in> fst (call_kernel ev st)"
  shows "\<exists>r1 r'. entry_answer st ev r r1 \<and> told_nothing r1 r' \<and> regs (cur_thread st) r' s"
  by (rule entry_ends[OF event_tells[OF assms(1)] step])

end

section \<open>Interrupts\<close>

lemma slice_registers: "thread_set_time_slice x k \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding thread_set_time_slice_def by (wpsimp wp: thread_set_registers)

lemma tick_registers: "timer_tick \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding timer_tick_def dec_domain_time_def
  by (wpsimp wp: slice_registers sched_registers gts_wp thread_get_wp' hoare_drop_imps simp: kept_registers split_del: if_split)

theorem interrupt_tells:
  assumes st: "invs st" "no_vcpu_active (arch_state st)" "deaf t st" and r: "regs t r st"
    and step: "(x, s) \<in> fst (call_kernel event.Interrupt st)"
  shows "\<exists>r'. told_nothing r r' \<and> regs t r' s"
proof -
  let ?P = "\<lambda>s. regs t r s \<and> invs s \<and> deaf t s \<and> no_vcpu_active (arch_state s)"
  have irq: "\<lbrace>?P\<rbrace> handle_interrupt irq \<lbrace>\<lambda>_. regs t r\<rbrace>" for irq
    unfolding handle_interrupt_def get_irq_state_def AARCH64_A.arch_mask_irq_signal_def
    apply (wpsimp wp: signal_keeps tick_registers memory_registers get_cap_wp
          simp: get_irq_slot_def get_irq_state_def)
       apply (rule hoare_strengthen_post, rule Arch.reserved_no_change[where P="?P"], simp)
      apply wpsimp+
    done
  have first: "\<lbrace>?P\<rbrace> do_machine_op getActiveIRQ \<lbrace>\<lambda>_. ?P\<rbrace>"
  proof -
    have "do_machine_op getActiveIRQ \<lbrace>deaf t\<rbrace>" unfolding deaf_def by (rule states_lift) (wp | simp add: irq_state_independent_A_def)+
    moreover have "\<lbrace>\<lambda>s. invs s \<and> no_vcpu_active (arch_state s)\<rbrace> do_machine_op getActiveIRQ \<lbrace>\<lambda>_ s. invs s \<and> no_vcpu_active (arch_state s)\<rbrace>" by wpsimp
    ultimately show ?thesis using memory_registers[where P="\<lambda>v. v = Some r" and t=t and f=getActiveIRQ] unfolding valid_def by fast
  qed
  have event: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event event.Interrupt \<lbrace>\<lambda>_ s. \<exists>r'. regs t r' s \<and> r' = r\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    apply simp
    apply (rule hoare_weaken_pre[where P'="?P"])
     unfolding maybe_handle_interrupt_def AARCH64_A.handle_spurious_irq_def
     apply (rule bind_wp_fwd, rule first)
     apply (rename_tac found, case_tac found; simp)
      apply wpsimp
     apply (rule irq)
    using st r by simp
  from entry_ends[OF event step] show ?thesis by blast
qed

end
