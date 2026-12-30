(*
 * What seL4 makes of the calls that the monitor's C code makes. For issue 90.
 *)

theory Agentic_Monitor_Calls
  imports Agentic_Integrity "../calls/Agentic_Kernel_Calls"
begin

text \<open>
  \<open>proofs/calls\<close> proves that every kernel call of the monitor's C code is on a list, \<open>listed\<close>. The
  list speaks of slot numbers and C arguments. \<open>may_do\<close> says for which requests the rules of the
  integrity theorem are proved to hold, in terms of what the kernel finds and decodes. This theory
  joins them: a call on the list is one that \<open>may_do\<close> allows, if the monitor's slots hold what the
  plan says.
\<close>

section \<open>The message in the registers\<close>

text \<open>
  The kernel reads the address of the capability, the word about the message, and the first four
  arguments from registers. It reads the other arguments and the addresses of further capabilities
  from the thread's message buffer, if it has one. \<open>carries\<close> says that these hold the message that
  \<open>sends\<close> describes. A yield has no message, and seL4's library leaves the registers as they are.
\<close>

definition register_of :: "det_state \<Rightarrow> register \<Rightarrow> machine_word" where
  "register_of s = AARCH64_A.arch_tcb_get_registers (tcb_arch (the (get_tcb (cur_thread s) s)))"

definition word_at :: "det_state \<Rightarrow> obj_ref \<Rightarrow> machine_word" where
  "word_at s p = word_rcat (map (\<lambda>i. underlying_memory (machine_state s) (p + (7 - of_int i))) [0 .. 7])"

definition buffer_word :: "det_state \<Rightarrow> obj_ref \<Rightarrow> nat \<Rightarrow> machine_word" where
  "buffer_word s buf n = word_at s (buf + of_nat (n * word_size))"

definition carries :: "kernel_call \<Rightarrow> det_state \<Rightarrow> bool" where
  "carries c s \<longleftrightarrow> c = Yield \<or> (case sends c of (address, kind, caps, args) \<Rightarrow>
     register_of s AARCH64_A.cap_register = address
   \<and> ((\<exists>e. c = Recv e) \<or> (\<exists>e info. c = ReplyRecv e info)
      \<or> register_of s AARCH64_A.msg_info_register = message_word kind caps args
        \<and> (\<forall>i < length args. i < 4 \<longrightarrow> register_of s (AARCH64_A.msg_registers ! i) = args ! i)
        \<and> (\<forall>buf. (Some buf, s) \<in> fst (AARCH64_A.lookup_ipc_buffer False (cur_thread s) s) \<longrightarrow>
             (\<forall>i < length args. 4 \<le> i \<longrightarrow> buffer_word s buf (i + 1) = args ! i)
           \<and> (\<forall>i < length caps. buffer_word s buf (buffer_cptr_index + i) = caps ! i))))"

fun call_event :: "kernel_call \<Rightarrow> event" where
  "call_event (Signal n) = SyscallEvent SysSend"
| "call_event Yield = SyscallEvent SysYield"
| "call_event (Recv e) = SyscallEvent SysRecv"
| "call_event (ReplyRecv e info) = SyscallEvent SysReplyRecv"
| "call_event _ = SyscallEvent SysCall"

section \<open>The monitor's slots\<close>

text \<open>
  The monitor's CSpace is one CNode, whose guard is zero, so that a slot's number is its address.
  \<open>place bits p\<close> is the slot of a CNode of \<open>2 ^ bits\<close> slots that has the number \<open>p\<close>.
\<close>

definition place :: "nat \<Rightarrow> machine_word \<Rightarrow> bool list" where
  "place bits p = drop (64 - bits) (to_bl p)"

definition own_cspace :: "obj_ref \<Rightarrow> nat \<Rightarrow> cap" where
  "own_cspace cn bits = CNodeCap cn bits (replicate (64 - bits) False)"

text \<open>What a slot holds, for each use that the plan has for it. The endpoints are channels.\<close>

fun fits :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> 'a set \<Rightarrow> det_state \<Rightarrow> slot_use \<Rightarrow> cap \<Rightarrow> bool" where
  "fits aag untrusted chans s Thread cap = (\<exists>t. cap = ThreadCap t \<and> pasObjectAbs aag t \<in> untrusted)"
| "fits aag untrusted chans s (DomainCNode first depth) cap = (\<exists>cn.
     cap = CNodeCap cn (unat depth) [] \<and> 0 < depth \<and> depth \<le> 64
     \<and> (\<forall>i. for_grants first i \<longrightarrow> cte_wp_at channel_cap (cn, place (unat depth) i) s))"
| "fits aag untrusted chans s Endpoint cap =
     (\<exists>ep b R. cap = EndpointCap ep b R \<and> pasObjectAbs aag ep \<in> chans)"
| "fits aag untrusted chans s Notification cap = (\<exists>n b R. cap = NotificationCap n b R)"
| "fits aag untrusted chans s Frame cap =
     (\<exists>p R sz dev m. cap = ArchObjectCap (AARCH64_A.FrameCap p R sz dev m))"
| "fits aag untrusted chans s AddressSpace cap = True"
| "fits aag untrusted chans s Spare cap =
     (cap = NullCap \<or> (\<exists>ep b R. cap = EndpointCap ep b R \<and> pasObjectAbs aag ep \<in> chans))"
| "fits aag untrusted chans s Unused cap = (cap = NullCap)"
| "fits aag untrusted chans s Control cap =
     (\<exists>ep b R. cap = EndpointCap ep b R \<and> pasObjectAbs aag ep \<in> chans \<and> AllowRead \<in> R)"
| "fits aag untrusted chans s Other cap = True"

definition slot_fits :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> 'a set \<Rightarrow> obj_ref \<Rightarrow> nat \<Rightarrow> det_state \<Rightarrow> cptr \<Rightarrow> slot_use \<Rightarrow> bool" where
  "slot_fits aag untrusted chans cn bits s p u \<longleftrightarrow> p < 2 ^ bits
     \<and> (\<exists>cap. caps_of_state s (cn, place bits p) = Some cap \<and> fits aag untrusted chans s u cap)"

definition slots_planned :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> 'a set \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> nat \<Rightarrow> obj_ref \<Rightarrow> det_state \<Rightarrow> bool" where
  "slots_planned aag untrusted chans use cn bits thread s \<longleftrightarrow>
     0 < bits \<and> bits < 64 \<and> pasObjectAbs aag cn \<notin> untrusted
   \<and> caps_of_state s (thread, tcb_cnode_index 0) = Some (own_cspace cn bits)
   \<and> (\<exists>t. caps_of_state s (cn, place bits own_thread) = Some (ThreadCap t)) \<and> own_thread < 2 ^ bits
   \<and> caps_of_state s (cn, place bits own_cnode) = Some (own_cspace cn bits) \<and> own_cnode < 2 ^ bits
   \<and> (\<forall>p. use p \<noteq> Other \<longrightarrow> slot_fits aag untrusted chans cn bits s p (use p))"

abbreviation follows_plan :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> 'a set \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> nat \<Rightarrow> det_state \<Rightarrow> bool" where
  "follows_plan aag untrusted chans use cn bits s \<equiv> slots_planned aag untrusted chans use cn bits (cur_thread s) s"

section \<open>Reading the message\<close>

lemma known:
  "(S \<Longrightarrow> \<lbrace>\<lambda>s. s = st\<rbrace> f \<lbrace>Q\<rbrace>) \<Longrightarrow> \<lbrace>\<lambda>s. s = st \<and> S\<rbrace> f \<lbrace>Q\<rbrace>"
  "(S \<Longrightarrow> \<lbrace>\<lambda>s. s = st\<rbrace> g \<lbrace>Q'\<rbrace>, \<lbrace>E\<rbrace>) \<Longrightarrow> \<lbrace>\<lambda>s. s = st \<and> S\<rbrace> g \<lbrace>Q'\<rbrace>, \<lbrace>E\<rbrace>"
  unfolding validE_def valid_def by blast+

lemma outcomes:
  assumes "\<lbrace>\<lambda>s. s = st\<rbrace> f \<lbrace>Q\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
  shows "(Inl e, s) \<notin> fst (f st)" and "(Inr r, s) \<in> fst (f st) \<Longrightarrow> Q r s"
  using assms unfolding validE_def valid_def by fastforce+

lemma registers_read:
  "\<lbrace>\<lambda>s. s = st\<rbrace> as_user (cur_thread st) (getRegister r) \<lbrace>\<lambda>v s. s = st \<and> v = register_of st r\<rbrace>"
  apply (rule hoare_strengthen_post, rule remember, wpsimp wp: user_getreg_inv)
  apply (clarsimp simp: as_user_def register_of_def in_monad AARCH64.getRegister_def gets_the_def select_f_def
      gets_def get_def AARCH64_A.arch_tcb_context_get_def AARCH64_A.arch_tcb_get_registers_def)
  done

lemma address_read:
  assumes "(ptr, s') \<in> fst ((liftM data_to_cptr $ as_user (cur_thread s) $ getRegister AARCH64_A.cap_register) s)"
  shows "ptr = to_bl (register_of s AARCH64_A.cap_register)"
proof -
  have "\<lbrace>\<lambda>t. t = s\<rbrace> liftM data_to_cptr $ as_user (cur_thread s) $ getRegister AARCH64_A.cap_register
      \<lbrace>\<lambda>p _. p = to_bl (register_of s AARCH64_A.cap_register)\<rbrace>"
    unfolding fun_app_def liftM_def
    by (rule bind_wp_fwd, rule registers_read, wpsimp)
  with assms show ?thesis by (auto dest: use_valid)
qed

lemma message_read:
  assumes "message info ptr s"
  shows "info = data_to_message_info (register_of s AARCH64_A.msg_info_register)"
    and "ptr = to_bl (register_of s AARCH64_A.cap_register)"
proof -
  have "\<lbrace>\<lambda>t. t = s\<rbrace> get_message_info (cur_thread s)
      \<lbrace>\<lambda>i _. i = data_to_message_info (register_of s AARCH64_A.msg_info_register)\<rbrace>"
    unfolding get_message_info_def
    by (rule bind_wp_fwd, subst fun_app_def, rule registers_read, wpsimp)
  with assms show "info = data_to_message_info (register_of s AARCH64_A.msg_info_register)"
    unfolding message_def by (auto dest: use_valid)
  show "ptr = to_bl (register_of s AARCH64_A.cap_register)"
    using assms address_read unfolding message_def by blast
qed

lemma word_loaded:
  "\<lbrace>\<lambda>s. s = st\<rbrace> load_word_offs buf n \<lbrace>\<lambda>v s. s = st \<and> v = buffer_word st buf n\<rbrace>"
  unfolding load_word_offs_def buffer_word_def word_at_def
  apply (rule hoare_strengthen_post, rule remember, wpsimp wp: dmo_wp loadWord_inv)
  apply (clarsimp simp: do_machine_op_def in_monad select_f_def AARCH64.loadWord_def gets_def get_def)
  done

lemma each_loaded:
  "\<lbrace>\<lambda>s. s = st\<rbrace> mapM (load_word_offs buf) ns \<lbrace>\<lambda>vs s. s = st \<and> vs = map (buffer_word st buf) ns\<rbrace>"
proof (induct ns)
  case Nil show ?case by (wpsimp simp: mapM_Nil)
next
  case (Cons n ns)
  show ?case
    unfolding mapM_Cons
    by (rule bind_wp_fwd, rule word_loaded, rule known(1), rule bind_wp_fwd, rule Cons, wpsimp)
qed

context Arch begin

lemma four_registers: "length AARCH64_A.msg_registers = 4"
  by (simp add: msg_registers_def msgRegisters_def upto_enum_def fromEnum_def enum_register)

end

text \<open>The kernel may find fewer arguments than were sent, if the thread has no buffer. It then has
  the first four.\<close>

lemma arguments_read:
  assumes len: "unat (mi_length info) = length args" "length args \<le> msg_max_length"
    and regs: "\<And>i. i < length args \<Longrightarrow> i < 4 \<Longrightarrow> register_of st (AARCH64_A.msg_registers ! i) = args ! i"
    and buf: "\<And>b i. buffer = Some b \<Longrightarrow> i < length args \<Longrightarrow> 4 \<le> i \<Longrightarrow> buffer_word st b (i + 1) = args ! i"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> get_mrs (cur_thread st) buffer info
    \<lbrace>\<lambda>r s. s = st \<and> (r = args \<or> buffer = None \<and> r = take 4 args)\<rbrace>"
proof -
  note four = Arch.four_registers
  have some: "take (length args) (map (register_of st) AARCH64_A.msg_registers
      @ map (buffer_word st b) [length AARCH64_A.msg_registers + 1 ..< Suc msg_max_length]) = args"
    if b: "buffer = Some b" for b
  proof (rule nth_equalityI)
    show "length (take (length args) (map (register_of st) AARCH64_A.msg_registers
        @ map (buffer_word st b) [length AARCH64_A.msg_registers + 1 ..< Suc msg_max_length])) = length args"
      using len(2) by (simp add: four del: upt.simps upt_rec_numeral)
    fix i assume "i < length (take (length args) (map (register_of st) AARCH64_A.msg_registers
        @ map (buffer_word st b) [length AARCH64_A.msg_registers + 1 ..< Suc msg_max_length]))"
    then have i: "i < length args" by simp
    show "take (length args) (map (register_of st) AARCH64_A.msg_registers
        @ map (buffer_word st b) [length AARCH64_A.msg_registers + 1 ..< Suc msg_max_length]) ! i = args ! i"
    proof (cases "i < 4")
      case True
      then show ?thesis using regs[OF i True] i by (simp add: nth_append four del: upt.simps upt_rec_numeral)
    next
      case False
      then have "[length AARCH64_A.msg_registers + 1 ..< Suc msg_max_length] ! (i - 4) = i + 1"
        using i len(2) by (subst nth_upt) (simp_all add: four del: upt.simps upt_rec_numeral)
      then show ?thesis using False buf[OF b i] i len(2)
        by (simp add: nth_append four del: upt.simps upt_rec_numeral)
    qed
  qed
  have none: "take (length args) (map (register_of st) AARCH64_A.msg_registers) = take 4 args"
    using regs by (intro nth_equalityI) (auto simp: four)
  show ?thesis
    unfolding get_mrs_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>c s. s = st \<and> c = register_of st"])
     apply (wpsimp wp: thread_get_wp')
     apply (simp add: register_of_def get_tcb_def obj_at_def)
    apply (rule known(1))
    apply (cases buffer)
     apply (wpsimp simp: len none)
    apply (simp only: option.case len fun_app_def return_bind)
    apply (rule bind_wp_fwd, rule each_loaded)
    apply (drule some, wp, elim conjE, simp only: simp_thms)
    done
qed

section \<open>Finding the capabilities\<close>

lemma place_length: "bits \<le> 64 \<Longrightarrow> length (place bits p) = bits"
  by (simp add: place_def)

lemma address_split:
  assumes "p < 2 ^ bits" "bits < 64"
  shows "take (64 - bits) (to_bl (p :: machine_word)) = replicate (64 - bits) False"
proof (rule nth_equalityI)
  fix i assume "i < length (take (64 - bits) (to_bl p))"
  then have i: "i < 64 - bits" by simp
  have "\<not> p !! (63 - i)"
    using assms i upper_bits_unset_is_l2p_64[of bits p] by (auto simp: word_bits_def)
  with i show "take (64 - bits) (to_bl p) ! i = replicate (64 - bits) False ! i"
    by (simp add: to_bl_nth word_size)
qed simp

lemma resolves:
  assumes "length g + b = length cref" "0 < b"
  shows "\<lbrace>P ((cn, drop (length g) cref), [])\<rbrace> resolve_address_bits (CNodeCap cn b g, cref) \<lbrace>P\<rbrace>, -"
    and "take (length g) cref = g \<Longrightarrow>
      \<lbrace>P ((cn, drop (length g) cref), [])\<rbrace> resolve_address_bits (CNodeCap cn b g, cref) \<lbrace>P\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof -
  have *: "take b (drop (length g) cref) = drop (length g) cref" "drop (b + length g) cref = []"
    using assms by auto
  have size: "length cref = b + length g" using assms(1) by simp
  have one: "resolve_address_bits (CNodeCap cn b g, cref)
      = (if g \<le> cref then returnOk ((cn, drop (length g) cref), []) else throwError (GuardMismatch (length cref) g))"
    unfolding resolve_address_bits_def
    by (subst resolve_address_bits'.simps) (use assms(2) in \<open>simp add: * size whenE_def\<close>)
  show "\<lbrace>P ((cn, drop (length g) cref), [])\<rbrace> resolve_address_bits (CNodeCap cn b g, cref) \<lbrace>P\<rbrace>, -"
    unfolding one by wpsimp
  assume "take (length g) cref = g"
  then have "g \<le> cref" by (metis take_is_prefix less_eq_list_def)
  then show "\<lbrace>P ((cn, drop (length g) cref), [])\<rbrace> resolve_address_bits (CNodeCap cn b g, cref) \<lbrace>P\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    unfolding one by (simp, wp)
qed

lemma table_of_thread:
  assumes "caps_of_state s (t, tcb_cnode_index 0) = Some c" "tcb_at t s"
  shows "\<exists>tcb. get_tcb t s = Some tcb \<and> tcb_ctable tcb = c"
  using assms(1) assms(2)[unfolded tcb_at_def]
  by (auto simp: caps_of_state_cte_wp_at cte_wp_at_cases get_tcb_def tcb_cap_cases_def
      split: if_split_asm option.splits kernel_object.splits)

lemma thread_lookup:
  assumes "caps_of_state st (cur_thread st, tcb_cnode_index 0) = Some (own_cspace cn bits)"
    and "tcb_at (cur_thread st) st" "0 < bits" "bits < 64" "p < 2 ^ bits"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> lookup_slot_for_thread (cur_thread st) (to_bl p)
    \<lbrace>\<lambda>r s. s = st \<and> r = ((cn, place bits p), [])\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof -
  obtain tcb where tcb: "get_tcb (cur_thread st) st = Some tcb" "tcb_ctable tcb = own_cspace cn bits"
    using table_of_thread[OF assms(1,2)] by blast
  note r = resolves(2)[where g="replicate (64 - bits) False" and cref="to_bl p" and b=bits and cn=cn
      and P="\<lambda>r s. s = st \<and> r = ((cn, place bits p), [])"]
  show ?thesis
    unfolding lookup_slot_for_thread_def
    apply (rule bindE_wp_fwd[where Q'="\<lambda>c s. s = st \<and> tcb_ctable c = own_cspace cn bits"])
     apply (wpsimp simp: tcb)
    apply (rule known(2), simp add: own_cspace_def)
    apply (rule hoare_weaken_preE, rule r)
    using assms by (auto simp: address_split place_def)
qed

lemma cap_read:
  assumes "caps_of_state st slot = Some cap"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> liftE (get_cap slot) \<lbrace>\<lambda>c s. s = st \<and> c = cap\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
  unfolding liftE_validE by (wpsimp wp: get_cap_wp simp: cte_wp_at_caps_of_state assms)

lemma slot_lookup:
  assumes "caps_of_state st (cur_thread st, tcb_cnode_index 0) = Some (own_cspace cn bits)"
    and "tcb_at (cur_thread st) st" "0 < bits" "bits < 64" "p < 2 ^ bits" "caps_of_state st (cn, place bits p) = Some cap"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> lookup_cap_and_slot (cur_thread st) (to_bl p)
      \<lbrace>\<lambda>r s. s = st \<and> r = (cap, (cn, place bits p))\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    and "\<lbrace>\<lambda>s. s = st\<rbrace> lookup_cap (cur_thread st) (to_bl p) \<lbrace>\<lambda>r s. s = st \<and> r = cap\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof -
  note found = bindE_wp_fwd[OF thread_lookup[OF assms(1-5)]]
  show "\<lbrace>\<lambda>s. s = st\<rbrace> lookup_cap_and_slot (cur_thread st) (to_bl p)
      \<lbrace>\<lambda>r s. s = st \<and> r = (cap, (cn, place bits p))\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    unfolding lookup_cap_and_slot_def fun_app_def
    by (rule found, rule known(2), simp, rule bindE_wp_fwd, rule cap_read[OF assms(6)],
        rule hoare_weaken_preE, rule returnOk_wp, simp)
  show "\<lbrace>\<lambda>s. s = st\<rbrace> lookup_cap (cur_thread st) (to_bl p) \<lbrace>\<lambda>r s. s = st \<and> r = cap\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    unfolding lookup_cap_def fun_app_def
    by (rule found, rule known(2), simp only: prod.case, rule cap_read[OF assms(6)])
qed

definition found_at :: "det_state \<Rightarrow> obj_ref \<Rightarrow> nat \<Rightarrow> cptr \<Rightarrow> cap \<times> cslot_ptr" where
  "found_at s cn bits p = (the (caps_of_state s (cn, place bits p)), (cn, place bits p))"

lemma further_lookup:
  assumes "caps_of_state st (cur_thread st, tcb_cnode_index 0) = Some (own_cspace cn bits)"
    and "tcb_at (cur_thread st) st" "0 < bits" "bits < 64"
    and "\<And>p. p \<in> set caps \<Longrightarrow> p < 2 ^ bits \<and> caps_of_state st (cn, place bits p) \<noteq> None"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace>
      mapME (\<lambda>cptr. cap_fault_on_failure (of_bl cptr) False $ lookup_cap_and_slot (cur_thread st) cptr) (map to_bl caps)
      \<lbrace>\<lambda>r s. s = st \<and> r = map (found_at st cn bits) caps\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
  using assms(5)
proof (induct caps)
  case Nil show ?case by (simp add: mapME_Nil, rule hoare_weaken_preE, rule returnOk_wp, simp)
next
  case (Cons p caps)
  obtain cap where cap: "p < 2 ^ bits" "caps_of_state st (cn, place bits p) = Some cap" using Cons(2)[of p] by auto
  show ?case
    unfolding list.map mapME_Cons fun_app_def cap_fault_on_failure_def
    apply (rule bindE_wp_fwd[where Q'="\<lambda>r s. s = st \<and> r = found_at st cn bits p"])
     apply (rule handleE'_wp[where F="\<lambda>_ _. False"], simp)
     apply (rule hoare_strengthen_postE[OF slot_lookup(1)[OF assms(1-4) cap]])
      apply (simp add: found_at_def cap)
     apply simp
    apply (rule known(2))
    apply (rule bindE_wp_fwd)
     apply (rule Cons(1)[unfolded fun_app_def cap_fault_on_failure_def])
     using Cons(2) apply simp
    apply wpsimp
    done
qed

lemma extra_lookup:
  assumes "caps_of_state st (cur_thread st, tcb_cnode_index 0) = Some (own_cspace cn bits)"
    and "tcb_at (cur_thread st) st" "0 < bits" "bits < 64"
    and "\<And>p. p \<in> set caps \<Longrightarrow> p < 2 ^ bits \<and> caps_of_state st (cn, place bits p) \<noteq> None"
    and n: "unat (mi_extra_caps info) = length caps"
    and buf: "\<And>b i. buffer = Some b \<Longrightarrow> i < length caps \<Longrightarrow> buffer_word st b (buffer_cptr_index + i) = caps ! i"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> lookup_extra_caps (cur_thread st) buffer info
      \<lbrace>\<lambda>r s. s = st \<and> (r = map (found_at st cn bits) caps \<or> buffer = None \<and> r = [])\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof (cases buffer)
  case None
  show ?thesis
    unfolding lookup_extra_caps_def None
    by (simp add: mapME_Nil returnOk_liftE[symmetric], rule hoare_weaken_preE, rule returnOk_wp, simp)
next
  case (Some b)
  have words: "map (buffer_word st b) [buffer_cptr_index ..< buffer_cptr_index + length caps] = caps"
    using buf[OF Some] by (intro nth_equalityI) auto
  have read: "\<lbrace>\<lambda>s. s = st\<rbrace> get_extra_cptrs buffer info \<lbrace>\<lambda>r s. s = st \<and> r = map to_bl caps\<rbrace>"
    unfolding Some get_extra_cptrs.simps liftM_def n fun_app_def
    by (rule bind_wp_fwd, rule each_loaded, wpsimp simp: words)
  show ?thesis
    unfolding lookup_extra_caps_def
    apply (rule bindE_wp_fwd[where Q'="\<lambda>r s. s = st \<and> r = map to_bl caps"])
     apply (simp add: liftE_validE, rule read)
    apply (rule known(2), simp only:)
    apply (rule hoare_strengthen_postE[OF further_lookup[OF assms(1-5)]]; simp)
    done
qed

section \<open>What the kernel decodes\<close>

text \<open>The kernel numbers its requests in one order, the same as \<open>sends\<close>.\<close>

lemma label_of:
  "invocation_type (of_nat (fromEnum v)) = v" if "fromEnum v < 2 ^ 64" for v :: invocation_label
  using that unfolding invocation_type_def
  by (auto simp: unat_of_nat_eq AARCH64_A.data_to_nat_def)

lemma kinds:
  "gen_invocation_type 2 = TCBReadRegisters"
  "gen_invocation_type 6 = TCBSetPriority" "gen_invocation_type 11 = TCBSuspend"
  "gen_invocation_type 12 = TCBResume" "gen_invocation_type 17 = CNodeRevoke"
  "gen_invocation_type 18 = CNodeDelete" "gen_invocation_type 20 = CNodeCopy"
  "gen_invocation_type 21 = CNodeMint"
  "invocation_type 40 = ArchInvocationLabel AARCH64_H.ARMPageMap"
  "invocation_type 41 = ArchInvocationLabel AARCH64_H.ARMPageUnmap"
proof -
  note e = fromEnum_def enum_invocation_label enum_gen_invocation_labels AARCH64_H.enum_arch_invocation_label
    AARCH64_H.arch_invocation_label.distinct
  show "gen_invocation_type 2 = TCBReadRegisters"
    using label_of[of "GenInvocationLabel TCBReadRegisters"] by (simp add: e gen_invocation_type_def)
  show "gen_invocation_type 6 = TCBSetPriority"
    using label_of[of "GenInvocationLabel TCBSetPriority"] by (simp add: e gen_invocation_type_def)
  show "gen_invocation_type 11 = TCBSuspend"
    using label_of[of "GenInvocationLabel TCBSuspend"] by (simp add: e gen_invocation_type_def)
  show "gen_invocation_type 12 = TCBResume"
    using label_of[of "GenInvocationLabel TCBResume"] by (simp add: e gen_invocation_type_def)
  show "gen_invocation_type 17 = CNodeRevoke"
    using label_of[of "GenInvocationLabel CNodeRevoke"] by (simp add: e gen_invocation_type_def)
  show "gen_invocation_type 18 = CNodeDelete"
    using label_of[of "GenInvocationLabel CNodeDelete"] by (simp add: e gen_invocation_type_def)
  show "gen_invocation_type 20 = CNodeCopy"
    using label_of[of "GenInvocationLabel CNodeCopy"] by (simp add: e gen_invocation_type_def)
  show "gen_invocation_type 21 = CNodeMint"
    using label_of[of "GenInvocationLabel CNodeMint"] by (simp add: e gen_invocation_type_def)
  show "invocation_type 40 = ArchInvocationLabel AARCH64_H.ARMPageMap"
    using label_of[of "ArchInvocationLabel AARCH64_H.ARMPageMap"] by (simp add: e)
  show "invocation_type 41 = ArchInvocationLabel AARCH64_H.ARMPageUnmap"
    using label_of[of "ArchInvocationLabel AARCH64_H.ARMPageUnmap"] by (simp add: e)
qed

lemma in_range:
  "fromEnum a \<le> fromEnum x \<Longrightarrow> fromEnum x \<le> fromEnum b \<Longrightarrow> x \<in> set [a .e. b]" for a x b :: gen_invocation_labels
  unfolding upto_enum_def set_map set_upt
  by (rule image_eqI[where x="fromEnum x"]) (simp_all add: less_Suc_eq_le)

lemma label_numbers:
  "fromEnum CNodeRevoke = 17" "fromEnum CNodeDelete = 18" "fromEnum CNodeCopy = 20"
  "fromEnum CNodeMint = 21" "fromEnum CNodeMutate = 23" "fromEnum CNodeSaveCaller = 25"
  by (simp_all add: fromEnum_def enum_gen_invocation_labels)

lemma ranges:
  "CNodeRevoke \<in> set [CNodeRevoke .e. CNodeSaveCaller]" "CNodeDelete \<in> set [CNodeRevoke .e. CNodeSaveCaller]"
  "CNodeCopy \<in> set [CNodeRevoke .e. CNodeSaveCaller]" "CNodeMint \<in> set [CNodeRevoke .e. CNodeSaveCaller]"
  "CNodeCopy \<in> set [CNodeCopy .e. CNodeMutate]" "CNodeMint \<in> set [CNodeCopy .e. CNodeMutate]"
  by (rule in_range, unfold label_numbers, arith, arith)+

lemmas decode_simps = kinds ranges decode_invocation_def decode_cnode_invocation_def unlessE_def whenE_def
  liftME_def bindE_assoc lookup_target_slot_def lookup_source_slot_def
  AARCH64_A.data_to_nat_def AARCH64_A.data_to_cptr_def

lemma throwError_R': "\<lbrace>P\<rbrace> throwError e \<lbrace>Q\<rbrace>, -"
  by wpsimp

lemma bindE_wp_fwd_R: "\<lbrace>P\<rbrace> f \<lbrace>Q'\<rbrace>, - \<Longrightarrow> (\<And>x. \<lbrace>Q' x\<rbrace> g x \<lbrace>Q\<rbrace>, -) \<Longrightarrow> \<lbrace>P\<rbrace> f >>=E g \<lbrace>Q\<rbrace>, -"
  unfolding validE_R_def by (rule bindE_wp_fwd)

lemma returnOk_R: "\<lbrace>P x\<rbrace> returnOk x \<lbrace>P\<rbrace>, -"
  by wpsimp

lemma cnode_op_slot:
  fixes P :: "cslot_ptr \<Rightarrow> det_state \<Rightarrow> bool"
  assumes "length g + b = unat (d :: machine_word)" "0 < b"
  shows "\<lbrace>P (cn, place b i)\<rbrace> lookup_slot_for_cnode_op src (CNodeCap cn b g) (to_bl i) (unat d) \<lbrace>P\<rbrace>, -"
proof (cases "unat d \<le> 64")
  case True
  have l: "length g + b = length (drop (64 - unat d) (to_bl i))" using True assms by simp
  have p: "drop (length g + (64 - unat d)) (to_bl i) = place b i"
  proof -
    have "length g + (64 - unat d) = 64 - b" using True assms(1) by arith
    then show ?thesis by (simp add: place_def)
  qed
  show ?thesis
    unfolding lookup_slot_for_cnode_op_def lookup_error_on_failure_def
    apply simp
    apply (rule hoare_weaken_preE_R)
     apply (wpsimp wp: resolves(1)[OF l assms(2)])
    apply (simp add: p)
    done
next
  case False
  then have "word_bits < unat d" by (simp add: word_bits_def)
  then have "lookup_slot_for_cnode_op src (CNodeCap cn b g) (to_bl i) (unat d)
      = (throwError (RangeError 1 (of_nat word_bits)) :: (cslot_ptr, det_ext) se_monad)"
    unfolding lookup_slot_for_cnode_op_def by (simp add: whenE_def)
  then show ?thesis by (simp only: throwError_R')
qed

text \<open>
  What each request asks for, whatever arguments and further capabilities the kernel found of those
  that were sent. The state does not change, so \<open>st\<close> is the state before and after.
\<close>

abbreviation (input) decodes_to :: "kernel_call \<Rightarrow> cap \<Rightarrow> cslot_ptr \<Rightarrow> (cptr \<Rightarrow> cap \<times> cslot_ptr)
    \<Rightarrow> det_state \<Rightarrow> (invocation \<Rightarrow> bool) \<Rightarrow> bool" where
  "decodes_to c cap slot look st Good \<equiv> \<forall>args extra ptr.
     (args = snd (snd (snd (sends c))) \<or> args = take 4 (snd (snd (snd (sends c)))))
     \<and> (extra = map look (fst (snd (snd (sends c)))) \<or> extra = [])
     \<longrightarrow> \<lbrace>\<lambda>s. s = st\<rbrace> decode_invocation (fst (snd (sends c))) args ptr slot cap extra \<lbrace>\<lambda>i _. Good i\<rbrace>, -"

lemma decode_thread:
  "decodes_to (Suspend p) (ThreadCap t) slot look st (\<lambda>i. i = InvokeTCB (tcb_invocation.Suspend t))"
  "decodes_to (Resume p) (ThreadCap t) slot look st (\<lambda>i. i = InvokeTCB (tcb_invocation.Resume t))"
  "decodes_to (SetPriority p a prio) (ThreadCap t) slot look st
     (\<lambda>i. \<exists>x. i = InvokeTCB (tcb_invocation.ThreadControl t slot None None x None None None))"
  "decodes_to (ReadRegisters p 0 n) (ThreadCap t) slot look st
     (\<lambda>i. \<exists>m x. i = InvokeTCB (tcb_invocation.ReadRegisters t False m x))"
     apply (wpsimp simp: decode_invocation_def decode_tcb_invocation_def kinds)
   apply (wpsimp simp: decode_invocation_def decode_tcb_invocation_def kinds)
  apply (intro allI impI)
  apply (rule hoare_weaken_preE_R)
   apply (wpsimp simp: decode_invocation_def decode_tcb_invocation_def decode_set_priority_def check_prio_def kinds
            wp: hoare_drop_imps thread_get_wp')
   apply auto[1]
  apply (intro allI impI)
  apply (rule hoare_weaken_preE_R)
   apply (wpsimp simp: decode_invocation_def decode_tcb_invocation_def decode_read_registers_def kinds
            wp: hoare_drop_imps)
  apply auto
  done

lemma decode_notification:
  "decodes_to (Signal p) (NotificationCap n b R) slot look st (\<lambda>i. i = InvokeNotification n b)"
  by (intro allI impI, cases "AllowSend \<in> R"; simp add: decode_invocation_def; wpsimp)

lemma decode_cnode_one:
  assumes "length g + b = unat depth" "0 < b"
  shows "decodes_to (Revoke p i depth) (CNodeCap cn b g) slot look st
      (\<lambda>j. j = InvokeCNode (RevokeCall (cn, place b i)))"
    and "decodes_to (Delete p i depth) (CNodeCap cn b g) slot look st
      (\<lambda>j. j = InvokeCNode (DeleteCall (cn, place b i)))"
proof -
  have "unat (ucast depth :: machine_word) = unat depth" by (simp add: unat_ucast_up_simp)
  then have d: "length g + b = unat (ucast depth :: machine_word)" using assms(1) by simp
  note c = cnode_op_slot[OF d assms(2)]
  show "decodes_to (Revoke p i depth) (CNodeCap cn b g) slot look st
      (\<lambda>j. j = InvokeCNode (RevokeCall (cn, place b i)))"
    by (intro allI impI) (simp add: decode_simps, wpsimp wp: c)
  show "decodes_to (Delete p i depth) (CNodeCap cn b g) slot look st
      (\<lambda>j. j = InvokeCNode (DeleteCall (cn, place b i)))"
    by (intro allI impI) (simp add: decode_simps, wpsimp wp: c)
qed

lemma no_grant_right: "rights AND grant_right = 0 \<Longrightarrow> AllowGrant \<notin> data_to_rights rights"
proof -
  assume "rights AND grant_right = 0"
  then have "\<not> (rights AND 4) !! 2" by (simp add: grant_right_def)
  then have "\<not> rights !! 2" by (simp add: word_ops_nth_size word_size nth_w2p flip: p2_eq_0)
  then show ?thesis by (simp add: data_to_rights_def nth_ucast Let_def AARCH64_A.data_to_16_def)
qed

text \<open>A copy keeps the object, and has no right that was not asked for.\<close>

definition copy_of :: "cap \<Rightarrow> cap_rights \<Rightarrow> cap \<Rightarrow> bool" where
  "copy_of src R new \<longleftrightarrow> new = NullCap \<or> (\<exists>ep b R' b'. src = EndpointCap ep b R' \<and> new = EndpointCap ep b' (R' \<inter> R))"

lemma no_result: "(\<And>x. \<lbrace>\<top>\<rbrace> g x \<lbrace>Q\<rbrace>, -) \<Longrightarrow> \<lbrace>P\<rbrace> f >>=E g \<lbrace>Q\<rbrace>, -"
  by (rule bindE_wp_fwd_R[where Q'="\<top>\<top>"]) wpsimp

lemma known_R:
  "(S \<Longrightarrow> \<lbrace>\<lambda>s. s = st\<rbrace> f \<lbrace>Q\<rbrace>, -) \<Longrightarrow> \<lbrace>\<lambda>s. s = st \<and> S\<rbrace> f \<lbrace>Q\<rbrace>, -"
  unfolding validE_R_def validE_def valid_def by blast

lemma insert_request:
  fixes st :: det_state
  assumes own: "0 < bits" "bits < 64"
    and src: "caps_of_state st (cn, place bits j) = Some src"
    and new: "src \<noteq> NullCap \<Longrightarrow> derive_cap (cn, place bits j) (change src) = (returnOk (change src) :: (cap, det_ext) se_monad)"
    and root: "length g + b = unat (d :: machine_word)" "0 < b"
    and good: "src \<noteq> NullCap \<Longrightarrow> Good (InvokeCNode (InsertCall (change src) (cn, place bits j) (r, place b i)))"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace>
    doE dest \<leftarrow> lookup_slot_for_cnode_op False (CNodeCap r b g) (to_bl i) (unat d);
        _ \<leftarrow> ensure_empty dest;
        slot \<leftarrow> lookup_slot_for_cnode_op True (own_cspace cn bits) (to_bl j) 64;
        c \<leftarrow> liftE (get_cap slot);
        _ \<leftarrow> if c = NullCap then throwError e else returnOk ();
        c' \<leftarrow> derive_cap slot (change c);
        _ \<leftarrow> if c' = NullCap then throwError e' else returnOk ();
        returnOk (InvokeCNode (InsertCall c' slot dest))
    odE \<lbrace>\<lambda>i _. Good i\<rbrace>, -"
proof -
  have c: "\<lbrace>\<lambda>s. s = st\<rbrace> lookup_slot_for_cnode_op True (own_cspace cn bits) (to_bl j) 64
      \<lbrace>\<lambda>sl s. s = st \<and> sl = (cn, place bits j)\<rbrace>, -"
    using cnode_op_slot[of "replicate (64 - bits) False" bits 64 "\<lambda>sl s. s = st \<and> sl = (cn, place bits j)" cn j True] own
    by (simp add: own_cspace_def)
  have to: "\<lbrace>\<lambda>s. s = st\<rbrace> lookup_slot_for_cnode_op False (CNodeCap r b g) (to_bl i) (unat d)
      \<lbrace>\<lambda>sl s. s = st \<and> sl = (r, place b i)\<rbrace>, -"
    using cnode_op_slot[OF root, of "\<lambda>sl s. s = st \<and> sl = (r, place b i)" r i False] by simp
  show ?thesis
    apply (rule bindE_wp_fwd_R, rule to, rule known_R, simp only:)
    apply (rule bindE_wp_fwd_R[where Q'="\<lambda>_ s. s = st"], wpsimp)
    apply (rule bindE_wp_fwd_R, rule c, rule known_R, simp only:)
    apply (rule bindE_wp_fwd_R[where Q'="\<lambda>c s. s = st \<and> c = src"])
     apply (rule validE_validE_R[OF hoare_strengthen_postE[OF cap_read[OF src] _ TrueI]], assumption)
    apply (rule known_R, simp only:)
    apply (cases "src = NullCap"; simp add: new)
     apply (rule throwError_R')
    apply (cases "change src = NullCap"; simp)
     apply (rule throwError_R')
    apply (rule hoare_weaken_preE_R, rule returnOk_R, simp add: good)
    done
qed

lemma decode_copy:
  assumes look: "look from = (own_cspace cn bits, own)" and bits: "0 < bits" "bits < 64"
    and src: "caps_of_state st (cn, place bits j) = Some src"
      "src = NullCap \<or> (\<exists>ep b R. src = EndpointCap ep b R)"
    and root: "length g + b = unat depth" "0 < b"
    and good: "\<And>new. src \<noteq> NullCap \<Longrightarrow> copy_of src (data_to_rights rights) new
      \<Longrightarrow> Good (InvokeCNode (InsertCall new (cn, place bits j) (r, place b i)))"
  shows "decodes_to (Copy root i depth from j 64 rights) (CNodeCap r b g) slot look st Good"
    and "decodes_to (Mint root i depth from j 64 rights badge) (CNodeCap r b g) slot look st Good"
proof -
  have masked: "mask_cap (data_to_rights rights) (EndpointCap ep b R) = EndpointCap ep b (R \<inter> data_to_rights rights)" for ep b R
    by (simp add: mask_cap_def cap_rights_update_def)
  have badged: "update_cap_data False badge (EndpointCap ep b R) = (if b = 0 then EndpointCap ep (badge && mask badge_bits) R else NullCap)" for ep b R
    by (simp add: update_cap_data_def badge_update_def)
  have same: "derive_cap x (EndpointCap ep b R) = returnOk (EndpointCap ep b R)" "derive_cap x NullCap = returnOk NullCap" for x ep b R
    by (simp_all add: derive_cap_def)
  have copies: "copy_of (EndpointCap ep b R) Q (EndpointCap ep b' (R \<inter> Q))" "copy_of c Q NullCap" for ep b b' R Q c
    by (auto simp: copy_of_def)
  have new: "derive_cap x (mask_cap (data_to_rights rights) src) = returnOk (mask_cap (data_to_rights rights) src)"
      "derive_cap x (update_cap_data False badge (mask_cap (data_to_rights rights) src))
       = returnOk (update_cap_data False badge (mask_cap (data_to_rights rights) src))"
      "copy_of src (data_to_rights rights) (mask_cap (data_to_rights rights) src)"
      "copy_of src (data_to_rights rights) (update_cap_data False badge (mask_cap (data_to_rights rights) src))"
    if "src \<noteq> NullCap" for x
    using src(2) that by (elim disjE exE; simp add: masked badged same copies)+
  have d: "length g + b = unat (ucast depth :: machine_word)" using root(1) by (simp add: unat_ucast_up_simp)
  note req = insert_request[OF bits src(1) _ d root(2), where Good=Good]
  show "decodes_to (Copy root i depth from j 64 rights) (CNodeCap r b g) slot look st Good"
    apply (intro allI impI)
    apply (elim conjE disjE; simp add: decode_simps look)
       apply (rule req; simp add: new good)
      apply (intro no_result throwError_R')+
    done
  show "decodes_to (Mint root i depth from j 64 rights badge) (CNodeCap r b g) slot look st Good"
    apply (intro allI impI)
    apply (elim conjE disjE; simp add: decode_simps look)
       apply (rule req; simp add: new good)
      apply (intro no_result throwError_R')+
    done
qed

lemma pure_result: "Good x \<Longrightarrow> \<lbrace>P\<rbrace> returnOk x \<lbrace>\<lambda>i _. Good i\<rbrace>, -"
  by wpsimp

lemma checked:
  "(c \<Longrightarrow> \<lbrace>P\<rbrace> g () \<lbrace>Q\<rbrace>, -) \<Longrightarrow> \<lbrace>P\<rbrace> (if c then returnOk () else throwError e) >>=E g \<lbrace>Q\<rbrace>, -"
  by (cases c) (simp_all add: throwError_R')

context Arch begin

text \<open>
  \<open>page_from\<close> says what a request about a page takes from the capability \<open>c\<close> in \<open>slot\<close>. The new
  mapping leads to the same page, with no more rights. The capability stays the same, apart from the
  note of where the page is mapped.
\<close>

fun page_from :: "cap \<Rightarrow> cslot_ptr \<Rightarrow> page_invocation \<Rightarrow> bool" where
  "page_from c slot (PageMap cap slot' (pte, _, level)) \<longleftrightarrow> slot' = slot \<and> (\<exists>p R sz dev m m' small attrs R'.
     c = ArchObjectCap (FrameCap p R sz dev m) \<and> cap = FrameCap p R sz dev m'
     \<and> pte = PagePTE (addrFromPPtr p) small attrs R' \<and> R' \<subseteq> R \<and> pt_bits_left level = pageBitsForSize sz)"
| "page_from c slot (PageUnmap _ slot') \<longleftrightarrow> slot' = slot \<and> (\<exists>p R sz dev m. c = ArchObjectCap (FrameCap p R sz dev m))"
| "page_from c slot _ \<longleftrightarrow> True"

lemma masked_rights: "mask_vm_rights R R' \<subseteq> R"
  by (auto simp: mask_vm_rights_def validate_vm_rights_def vm_read_write_def vm_read_only_def vm_kernel_only_def)

lemma decode_page:
  assumes "cap = ArchObjectCap (FrameCap p R sz dev m)"
  shows "decodes_to (Map q space vaddr rights attributes) cap slot look st
      (\<lambda>i. \<exists>j. i = InvokeArchObject (InvokePage j) \<and> frame_slot j = Some slot \<and> page_from cap slot j)"
    and "decodes_to (Unmap q) cap slot look st
      (\<lambda>i. \<exists>j. i = InvokeArchObject (InvokePage j) \<and> frame_slot j = Some slot \<and> page_from cap slot j)"
proof -
  note d = decode_simps assms arch_decode_invocation_def decode_frame_invocation_def
    decode_fr_inv_map_def frame_slot.simps make_user_pte_def Let_def masked_rights
  show "decodes_to (Map q space vaddr rights attributes) cap slot look st
      (\<lambda>i. \<exists>j. i = InvokeArchObject (InvokePage j) \<and> frame_slot j = Some slot \<and> page_from cap slot j)"
    apply (intro allI impI)
    apply (elim conjE disjE; simp add: d split_def throwError_R')
     apply (intro conjI impI checked no_result pure_result; simp add: masked_rights)+
    done
  show "decodes_to (Unmap q) cap slot look st
      (\<lambda>i. \<exists>j. i = InvokeArchObject (InvokePage j) \<and> frame_slot j = Some slot \<and> page_from cap slot j)"
    by (intro allI impI) (simp add: d, rule pure_result, simp add: d)
qed

end

section \<open>From the message to the request\<close>

lemma low_bits:
  fixes w :: machine_word
  assumes "w < 2 ^ n" "n < 64" "w !! i"
  shows "i < n"
proof (rule ccontr)
  assume "\<not> i < n"
  moreover have "i < 64" using test_bit_size[OF assms(3)] by (simp add: word_size)
  ultimately show False using assms upper_bits_unset_is_l2p_64[of n w] by (auto simp: word_bits_def)
qed

lemma message_fields:
  fixes k c n :: machine_word
  assumes "k < 2 ^ 6" "c < 2 ^ 2" "n < 2 ^ 3"
  shows "(push_bit 12 k OR push_bit 7 c OR n) && mask 7 = n"
    "((push_bit 12 k OR push_bit 7 c OR n) >> 7) && mask 2 = c"
    "((push_bit 12 k OR push_bit 7 c OR n) >> 12) && mask 52 = k"
proof -
  note low = low_bits[OF assms(1), simplified] low_bits[OF assms(2), simplified] low_bits[OF assms(3), simplified]
  show "(push_bit 12 k OR push_bit 7 c OR n) && mask 7 = n"
    by (rule bit_word_eqI) (auto simp: bit_simps dest: low)
  show "((push_bit 12 k OR push_bit 7 c OR n) >> 7) && mask 2 = c"
    by (rule bit_word_eqI) (auto simp: bit_simps shiftr_def dest: low)
  show "((push_bit 12 k OR push_bit 7 c OR n) >> 12) && mask 52 = k"
    by (rule bit_word_eqI) (auto simp: bit_simps shiftr_def dest: low)
qed

lemma sent_small:
  "sends c = (address, kind, caps, args) \<Longrightarrow> kind < 2 ^ 6 \<and> length caps < 4 \<and> length args < 8"
  by (cases c) auto

lemma word_about_message:
  assumes "sends c = (address, kind, caps, args)"
  shows "mi_label (data_to_message_info (message_word kind caps args)) = kind"
    "unat (mi_extra_caps (data_to_message_info (message_word kind caps args))) = length caps"
    "unat (mi_length (data_to_message_info (message_word kind caps args))) = length args"
    "length args < 8"
proof -
  note small = sent_small[OF assms]
  have caps: "(of_nat (length caps) :: machine_word) < 2 ^ 2" "unat (of_nat (length caps) :: machine_word) = length caps"
    and args: "(of_nat (length args) :: machine_word) < 2 ^ 3" "unat (of_nat (length args) :: machine_word) = length args"
    using small by (simp_all add: word_less_nat_alt unat_of_nat_eq)
  then have "\<not> (120 :: machine_word) < of_nat (length args)" using small by (simp add: word_less_nat_alt)
  with message_fields[OF conjunct1[OF small] caps(1) args(1)] caps(2) args(2) small
  show "mi_label (data_to_message_info (message_word kind caps args)) = kind"
    "unat (mi_extra_caps (data_to_message_info (message_word kind caps args))) = length caps"
    "unat (mi_length (data_to_message_info (message_word kind caps args))) = length args"
    "length args < 8"
    unfolding data_to_message_info_def message_word_def Let_def AARCH64_A.msg_label_bits_def
    by simp_all
qed

definition has_message :: "kernel_call \<Rightarrow> bool" where
  "has_message c \<longleftrightarrow> (\<forall>e info. c \<noteq> Yield \<and> c \<noteq> Recv e \<and> c \<noteq> ReplyRecv e info)"

lemma request_found:
  assumes own: "caps_of_state st (cur_thread st, tcb_cnode_index 0) = Some (own_cspace cn bits)"
    and bits: "tcb_at (cur_thread st) st" "0 < bits" "bits < 64"
    and carries: "carries c st" "has_message c"
    and c: "sends c = (address, kind, caps, args)"
    and found: "\<And>p. p = address \<or> p \<in> set caps \<Longrightarrow> p < 2 ^ bits \<and> caps_of_state st (cn, place bits p) \<noteq> None"
  shows "finds_capabilities st"
    and "asks st i \<Longrightarrow> \<exists>args' extra ptr. (args' = args \<or> args' = take 4 args)
      \<and> (extra = map (found_at st cn bits) caps \<or> extra = [])
      \<and> (Inr i, st) \<in> fst (decode_invocation kind args' ptr (cn, place bits address)
             (the (caps_of_state st (cn, place bits address))) extra st)"
proof -
  let ?t = "cur_thread st"
  have regs: "register_of st AARCH64_A.cap_register = address"
      "register_of st AARCH64_A.msg_info_register = message_word kind caps args"
      "\<And>i. i < length args \<Longrightarrow> i < 4 \<Longrightarrow> register_of st (AARCH64_A.msg_registers ! i) = args ! i"
    and bufs: "\<And>buf i. (Some buf, st) \<in> fst (AARCH64_A.lookup_ipc_buffer False ?t st) \<Longrightarrow> i < length args \<Longrightarrow> 4 \<le> i
        \<Longrightarrow> buffer_word st buf (i + 1) = args ! i"
      "\<And>buf i. (Some buf, st) \<in> fst (AARCH64_A.lookup_ipc_buffer False ?t st) \<Longrightarrow> i < length caps
        \<Longrightarrow> buffer_word st buf (buffer_cptr_index + i) = caps ! i"
    using carries unfolding carries_def has_message_def c by auto
  define info where "info = data_to_message_info (message_word kind caps args)"
  note about = word_about_message[OF c]
  have info: "mi_label info = kind" "unat (mi_extra_caps info) = length caps" "unat (mi_length info) = length args"
    unfolding info_def by (rule about)+
  obtain cap where cap: "address < 2 ^ bits" "caps_of_state st (cn, place bits address) = Some cap"
    using found[of address] by auto
  have msg: "info' = info \<and> ptr = to_bl address" if "message info' ptr st" for info' ptr
    using message_read[OF that] regs(1,2) info_def by simp
  have look: "\<lbrace>\<lambda>s. s = st\<rbrace> look_up ?t info (to_bl address) \<lbrace>\<lambda>r s. s = st \<and> (\<exists>extra buf.
        r = ((cn, place bits address), cap, extra, buf)
        \<and> (extra = map (found_at st cn bits) caps \<or> extra = [])
        \<and> (buf, st) \<in> fst (AARCH64_A.lookup_ipc_buffer False ?t st))\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    unfolding look_up_def fun_app_def cap_fault_on_failure_def
    apply (rule bindE_wp_fwd)
     apply (rule handleE'_wp[where F="\<lambda>_ _. False"], simp)
     apply (rule slot_lookup(1)[OF own bits cap])
    apply (rule known(2), simp)
    apply (rule bindE_wp_fwd[where Q'="\<lambda>buf s. s = st \<and> (buf, st) \<in> fst (AARCH64_A.lookup_ipc_buffer False ?t st)"])
     apply (simp add: liftE_validE, rule remember, wpsimp)
    apply (rule known(2))
    apply (rule bindE_wp_fwd)
     apply (rule extra_lookup[OF own bits, where caps=caps])
       using found apply blast
      apply (rule info(2))
     using bufs(2) apply blast
    apply wpsimp
    done
  show "finds_capabilities st"
    unfolding finds_capabilities_def
    using msg outcomes(1)[OF look] by blast
  assume "asks st i"
  then obtain found' where f: "(Inr found', st) \<in> fst (look_up ?t info (to_bl address) st)"
      "(Inr i, st) \<in> fst (decode ?t info (to_bl address) found' st)"
    unfolding asks_def using msg by blast
  from outcomes(2)[OF look f(1)] obtain extra buf where e: "found' = ((cn, place bits address), cap, extra, buf)"
      "extra = map (found_at st cn bits) caps \<or> extra = []"
      "(buf, st) \<in> fst (AARCH64_A.lookup_ipc_buffer False ?t st)"
    by blast
  have read: "\<lbrace>\<lambda>s. s = st\<rbrace> get_mrs ?t buf info \<lbrace>\<lambda>r s. s = st \<and> (r = args \<or> buf = None \<and> r = take 4 args)\<rbrace>"
    by (rule arguments_read) (use info(3) about(4) regs(3) bufs(1) e(3) in \<open>auto simp: msg_max_length_def\<close>)
  from f(2)[unfolded decode_def e(1) prod.case fun_app_def info(1)]
  obtain args' s' where a: "(args', s') \<in> fst (get_mrs ?t buf info st)"
      "(Inr i, st) \<in> fst (decode_invocation kind args' (to_bl address) (cn, place bits address) cap extra s')"
    by (auto simp: in_monad)
  from use_valid[OF a(1) read] have here: "s' = st" "args' = args \<or> args' = take 4 args" by auto
  show "\<exists>args' extra ptr. (args' = args \<or> args' = take 4 args)
      \<and> (extra = map (found_at st cn bits) caps \<or> extra = [])
      \<and> (Inr i, st) \<in> fst (decode_invocation kind args' ptr (cn, place bits address)
             (the (caps_of_state st (cn, place bits address))) extra st)"
    using a(2)[unfolded here(1)] here(2) e(2) cap(2) by (metis option.sel)
qed

section \<open>The list and what the kernel allows\<close>

lemma decoded:
  assumes "\<lbrace>\<lambda>s. s = st\<rbrace> f \<lbrace>\<lambda>i _. Good i\<rbrace>, -" "(Inr i, st) \<in> fst (f st)"
  shows "Good i"
  using assms unfolding validE_R_def validE_def valid_def by fastforce

lemma used_slot:
  assumes "follows_plan aag U C use cn bits st" "use p = u" "u \<noteq> Other"
  obtains cap where "p < 2 ^ bits" "caps_of_state st (cn, place bits p) = Some cap" "fits aag U C st u cap"
  using assms unfolding slots_planned_def slot_fits_def by metis

lemma planned:
  assumes plan: "follows_plan aag U C use cn bits st"
  defines "slot \<equiv> \<lambda>p. caps_of_state st (cn, place bits p)"
  shows "use p = Thread \<Longrightarrow> \<exists>x. slot p = Some (ThreadCap x) \<and> pasObjectAbs aag x \<in> U"
    and "use p = DomainCNode first depth \<Longrightarrow> \<exists>x. slot p = Some (CNodeCap x (unat depth) []) \<and> 0 < depth \<and> depth \<le> 64
          \<and> (\<forall>i. for_grants first i \<longrightarrow> cte_wp_at channel_cap (x, place (unat depth) i) st)"
    and "use p = Endpoint \<Longrightarrow> \<exists>ep b R. slot p = Some (EndpointCap ep b R) \<and> pasObjectAbs aag ep \<in> C"
    and "use p = Notification \<Longrightarrow> \<exists>x b R. slot p = Some (NotificationCap x b R)"
    and "use p = Frame \<Longrightarrow> \<exists>q R z d m. slot p = Some (ArchObjectCap (AARCH64_A.FrameCap q R z d m))"
    and "use p = Spare \<Longrightarrow> \<exists>sc. slot p = Some sc
          \<and> (sc = NullCap \<or> (\<exists>ep b R. sc = EndpointCap ep b R \<and> pasObjectAbs aag ep \<in> C))"
    and "use p = Unused \<Longrightarrow> slot p = Some NullCap"
    and "use p = Control \<Longrightarrow> p < 2 ^ bits
          \<and> (\<exists>ep b R. slot p = Some (EndpointCap ep b R) \<and> pasObjectAbs aag ep \<in> C \<and> AllowRead \<in> R)"
  unfolding slot_def by (erule used_slot[OF plan], simp, fastforce)+

text \<open>
  The slots that the monitor's requests fill and empty are its spare ones, and those for grants in
  a domain's CNode. \<open>planned_request\<close> is \<open>may_ask\<close> with the slots that the plan names.
\<close>

definition changing_slot :: "(cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> nat \<Rightarrow> det_state \<Rightarrow> cslot_ptr \<Rightarrow> bool" where
  "changing_slot use cn bits s slot \<longleftrightarrow>
     (\<exists>p. use p = Spare \<and> slot = (cn, place bits p))
   \<or> (\<exists>p first depth x i. use p = DomainCNode first depth
        \<and> caps_of_state s (cn, place bits p) = Some (CNodeCap x (unat depth) [])
        \<and> for_grants first i \<and> slot = (x, place (unat depth) i))"

fun given_cap :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> cap \<Rightarrow> bool" where
  "given_cap aag chans NullCap = True"
| "given_cap aag chans (EndpointCap ep _ R) = (AllowGrant \<notin> R \<and> pasObjectAbs aag ep \<in> chans)"
| "given_cap aag chans _ = False"

definition planned_request :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> 'a set \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> nat
    \<Rightarrow> invocation \<Rightarrow> det_state \<Rightarrow> bool" where
  "planned_request aag U C use cn bits i s = (case i of
     InvokeCNode (InsertCall cap src dest) \<Rightarrow> fst src = cn \<and> given_cap aag C cap \<and> changing_slot use cn bits s dest
       \<and> (\<exists>old R. caps_of_state s src = Some old \<and> copy_of old R cap)
   | InvokeCNode (DeleteCall slot) \<Rightarrow> changing_slot use cn bits s slot \<and> cte_wp_at channel_cap slot s
   | InvokeCNode (RevokeCall slot) \<Rightarrow> changing_slot use cn bits s slot \<and> cte_wp_at channel_cap slot s
   | InvokeArchObject (AARCH64_A.InvokePage p) \<Rightarrow> (\<forall>slot. Arch.frame_slot p = Some slot
       \<longrightarrow> fst slot = cn \<and> (\<exists>c. caps_of_state s slot = Some c \<and> Arch.page_from c slot p))
   | _ \<Rightarrow> may_ask aag U C i s)"

context Arch begin

lemma planned_page:
  "planned_request aag U C use cn bits (InvokeArchObject (InvokePage p)) s
     = (\<forall>slot. frame_slot p = Some slot \<longrightarrow> fst slot = cn \<and> (\<exists>c. caps_of_state s slot = Some c \<and> page_from c slot p))"
  by (simp add: planned_request_def)

lemma planned_request_allowed:
  "planned_request aag U C use cn bits i s \<Longrightarrow> pasObjectAbs aag cn \<notin> U \<Longrightarrow> may_ask aag U C i s"
  by (auto simp: planned_request_def may_ask_def elim!: given_cap.elims(2) split: invocation.splits cnode_invocation.splits
      arch_invocation.splits)

end

lemma listed_request_planned:
  assumes plan: "follows_plan aag U C use cn bits st"
    and call: "listed use c" "carries c st" "has_message c" "c \<noteq> Yield" "tcb_at (cur_thread st) st"
  shows "finds_capabilities st" and "asks st i \<Longrightarrow> planned_request aag U C use cn bits i st"
proof -
  obtain address kind caps args where c: "sends c = (address, kind, caps, args)" by (cases "sends c") auto
  note p = plan[unfolded slots_planned_def]
  have own: "caps_of_state st (cur_thread st, tcb_cnode_index 0) = Some (own_cspace cn bits)" "tcb_at (cur_thread st) st" "0 < bits" "bits < 64"
    and cn: "pasObjectAbs aag cn \<notin> U" using p call(5) by blast+
  have cnode: "own_cnode < 2 ^ bits" "caps_of_state st (cn, place bits own_cnode) = Some (own_cspace cn bits)"
    using p by blast+
  obtain me where thread: "own_thread < 2 ^ bits" "caps_of_state st (cn, place bits own_thread) = Some (ThreadCap me)"
    using p by blast
  note slot = used_slot[OF plan]
  note holds = planned[OF plan]
  have found: "p < 2 ^ bits \<and> caps_of_state st (cn, place bits p) \<noteq> None" if "p = address \<or> p \<in> set caps" for p
    using that call c cnode thread by (cases c) (auto elim: slot)
  note req = request_found[OF own call(2,3) c found]
  show "finds_capabilities st" by (rule req(1))
  assume "asks st i"
  then obtain args' extra ptr where
    disj: "args' = args \<or> args' = take 4 args" "extra = map (found_at st cn bits) caps \<or> extra = []"
    and dec: "(Inr i, st) \<in> fst (decode_invocation kind args' ptr (cn, place bits address)
             (the (caps_of_state st (cn, place bits address))) extra st)"
    using req(2) by blast
  have result: "Good i"
    if "decodes_to c cap (cn, place bits address) (found_at st cn bits) st Good"
      "caps_of_state st (cn, place bits address) = Some cap" for cap Good
  proof -
    have "\<lbrace>\<lambda>s. s = st\<rbrace> decode_invocation kind args' ptr (cn, place bits address) cap extra
          \<lbrace>\<lambda>i _. Good i\<rbrace>, -"
      using that(1) disj unfolding c fst_conv snd_conv by blast
    from decoded[OF this dec[unfolded that(2) option.sel]] show ?thesis .
  qed
  show "planned_request aag U C use cn bits i st"
  proof (cases c)
    case (Suspend t)
    then obtain x where "caps_of_state st (cn, place bits address) = Some (ThreadCap x)" "pasObjectAbs aag x \<in> U"
      using call(1) c by (auto dest!: holds)
    with result[unfolded Suspend, OF decode_thread(1)] show ?thesis by (auto simp: planned_request_def may_ask_def)
  next
    case (Resume t)
    then obtain x where "caps_of_state st (cn, place bits address) = Some (ThreadCap x)" "pasObjectAbs aag x \<in> U"
      using call(1) c by (auto dest!: holds)
    with result[unfolded Resume, OF decode_thread(2)] show ?thesis by (auto simp: planned_request_def may_ask_def)
  next
    case (SetPriority t a prio)
    then have "caps_of_state st (cn, place bits address) = Some (ThreadCap me)" using call(1) c thread by simp
    from result[unfolded SetPriority, OF decode_thread(3) this] show ?thesis by (auto simp: planned_request_def may_ask_def)
  next
    case (ReadRegisters t susp n)
    then have t: "use t = Thread" "susp = 0" "address = t" using call(1) c by simp_all
    from holds(1)[OF t(1)] obtain x where "caps_of_state st (cn, place bits address) = Some (ThreadCap x)"
      unfolding t(3) by blast
    from result[unfolded ReadRegisters t(2), OF decode_thread(4) this] show ?thesis
      by (auto simp: planned_request_def may_ask_def)
  next
    case (Signal n)
    then obtain x b R where "caps_of_state st (cn, place bits address) = Some (NotificationCap x b R)"
      using call(1) c by (auto dest!: holds)
    from result[unfolded Signal, OF decode_notification this] show ?thesis by (auto simp: planned_request_def may_ask_def)
  next
    case (Map f a v r at)
    then obtain q R z d m where k: "caps_of_state st (cn, place bits address) = Some (ArchObjectCap (AARCH64_A.FrameCap q R z d m))"
      using call(1) c by (auto dest!: holds)
    from result[unfolded Map, OF Arch.decode_page(1)[OF refl] this] k show ?thesis by (auto simp: Arch.planned_page)
  next
    case (Unmap f)
    then obtain q R z d m where k: "caps_of_state st (cn, place bits address) = Some (ArchObjectCap (AARCH64_A.FrameCap q R z d m))"
      using call(1) c by (auto dest!: holds)
    from result[unfolded Unmap, OF Arch.decode_page(2)[OF refl] this] k show ?thesis by (auto simp: Arch.planned_page)
  next
    case (Copy root j depth here src d rights)
    have own_slot: "here = own_cnode" "d = 64" "address = root" using call(1) c Copy by auto
    show ?thesis
    proof (cases "use src = Unused")
      case True
      then have to: "root = own_cnode" "depth = 64" using call(1) Copy by auto
      have k: "caps_of_state st (cn, place bits address) = Some (own_cspace cn bits)" using own_slot(3) to(1) cnode by simp
      have False
      proof (rule result[unfolded Copy own_slot(1,2), OF decode_copy(1)[OF _ own(3,4) holds(7)[OF True]] k[unfolded own_cspace_def]])
        show "found_at st cn bits own_cnode = (own_cspace cn bits, (cn, place bits own_cnode))"
          by (simp add: found_at_def cnode)
      qed (use own(3,4) to(2) in \<open>simp_all add: own_cspace_def\<close>)
      then show ?thesis ..
    next
    case False
    then have l: "here = own_cnode" "d = 64" "use src = Spare" "rights AND grant_right = 0" "address = root" "\<exists>first. use root = DomainCNode first depth \<and> for_grants first j"
      using call(1) c Copy by auto
    obtain first where to: "use root = DomainCNode first depth" "for_grants first j" using l(6) by blast
    obtain x where k: "caps_of_state st (cn, place bits address) = Some (CNodeCap x (unat depth) [])" "0 < depth"
      using holds(2)[OF to(1)] unfolding l(5) by blast
    obtain sc where sc: "caps_of_state st (cn, place bits src) = Some sc"
        "sc = NullCap \<or> (\<exists>ep b R. sc = EndpointCap ep b R \<and> pasObjectAbs aag ep \<in> C)"
      using l(3) by (auto dest!: holds)
    show ?thesis
    proof (rule result[unfolded Copy l(1,2), OF decode_copy(1)[OF _ own(3,4) sc(1)] k(1)])
      show "found_at st cn bits own_cnode = (own_cspace cn bits, (cn, place bits own_cnode))"
        by (simp add: found_at_def cnode)
      show "sc = NullCap \<or> (\<exists>ep b R. sc = EndpointCap ep b R)" using sc(2) by blast
      show "length ([] :: bool list) + unat depth = unat depth" "0 < unat depth"
        using k(2) by (simp_all add: word_gt_0 unat_gt_0)
      have "changing_slot use cn bits st (x, place (unat depth) j)"
        unfolding changing_slot_def using to k(1) l(5) by blast
      then show "planned_request aag U C use cn bits (InvokeCNode (InsertCall new (cn, place bits src) (x, place (unat depth) j))) st"
        if "copy_of sc (data_to_rights rights) new" for new
        using that sc no_grant_right[OF l(4)] unfolding planned_request_def by (auto simp: copy_of_def)
    qed
    qed
  next
    case (Mint root j depth here src d rights badge)
    have l: "here = own_cnode" "d = 64" "use src = Endpoint" "rights AND grant_right = 0" "address = own_cnode"
        "depth = 64" "use j = Spare"
      using call(1) c Mint by auto
    have k: "caps_of_state st (cn, place bits address) = Some (own_cspace cn bits)" using l(5) cnode by simp
    obtain ep b R where sc: "caps_of_state st (cn, place bits src) = Some (EndpointCap ep b R)" "pasObjectAbs aag ep \<in> C"
      using l(3) by (auto dest!: holds)
    show ?thesis
    proof (rule result[unfolded Mint l(1,2), OF decode_copy(2)[OF _ own(3,4) sc(1)] k[unfolded own_cspace_def]])
      show "found_at st cn bits own_cnode = (own_cspace cn bits, (cn, place bits own_cnode))"
        by (simp add: found_at_def cnode)
      show "length (replicate (64 - bits) False) + bits = unat depth" "0 < bits" using own(3,4) l(6) by simp_all
      show "planned_request aag U C use cn bits (InvokeCNode (InsertCall new (cn, place bits src) (cn, place bits j))) st"
        if "copy_of (EndpointCap ep b R) (data_to_rights rights) new" for new
        using that sc no_grant_right[OF l(4)] l(7) unfolding planned_request_def by (auto simp: copy_of_def changing_slot_def)
    qed simp
  next
    case (Revoke root j depth)
    have l: "depth = 64" "use j = Spare" "address = own_cnode" using call(1) c Revoke by auto
    have k: "caps_of_state st (cn, place bits address) = Some (own_cspace cn bits)" using l(3) cnode by simp
    from l(2) have "cte_wp_at channel_cap (cn, place bits j) st" by (auto dest!: holds simp: cte_wp_at_caps_of_state)
    with result[unfolded Revoke l(1), OF decode_cnode_one(1) k[unfolded own_cspace_def]] own(3,4) l(2)
    show ?thesis by (auto simp: planned_request_def changing_slot_def)
  next
    case (Delete root j depth)
    show ?thesis
    proof (cases "root = own_cnode \<and> depth = 64 \<and> use j = Spare")
      case True
      have k: "caps_of_state st (cn, place bits address) = Some (own_cspace cn bits)" using True Delete c cnode by simp
      from True have "cte_wp_at channel_cap (cn, place bits j) st" by (auto dest!: holds simp: cte_wp_at_caps_of_state)
      with True result[unfolded Delete, OF decode_cnode_one(2) k[unfolded own_cspace_def]] own(3,4)
      show ?thesis by (auto simp: planned_request_def changing_slot_def)
    next
      case False
      then obtain first where l: "use root = DomainCNode first depth" "for_grants first j" "address = root"
        using call(1) c unfolding Delete listed.simps sends.simps prod.inject by blast
      then obtain x where k: "caps_of_state st (cn, place bits address) = Some (CNodeCap x (unat depth) [])" "0 < depth"
          "cte_wp_at channel_cap (x, place (unat depth) j) st"
        using holds(2)[OF l(1)] by blast
      have "i = InvokeCNode (DeleteCall (x, place (unat depth) j))"
        by (rule result[unfolded Delete, OF decode_cnode_one(2) k(1)]) (use k(2) in \<open>simp_all add: word_gt_0 unat_gt_0\<close>)
      moreover have "changing_slot use cn bits st (x, place (unat depth) j)"
        unfolding changing_slot_def using l k(1) by blast
      ultimately show ?thesis using k(3) by (simp add: planned_request_def)
    qed
  qed (use call(3,4) in \<open>simp_all add: has_message_def\<close>)
qed

lemma listed_request_allowed:
  assumes plan: "follows_plan aag U C use cn bits st"
    and call: "listed use c" "carries c st" "has_message c" "c \<noteq> Yield" "tcb_at (cur_thread st) st"
  shows "finds_capabilities st" and "asks st i \<Longrightarrow> may_ask aag U C i st"
proof -
  show "finds_capabilities st" by (rule listed_request_planned(1)[OF assms])
  have "pasObjectAbs aag cn \<notin> U" using plan unfolding slots_planned_def by blast
  then show "asks st i \<Longrightarrow> may_ask aag U C i st"
    using Arch.planned_request_allowed[OF listed_request_planned(2)[OF assms]] by blast
qed

section \<open>Waiting for a request and answering it\<close>

lemma held:
  assumes "caps_of_state s (p, i) = Some cap" "x \<in> obj_refs_ac cap" "a \<in> cap_auth_conferred cap"
  shows "(pasObjectAbs aag p, a, pasObjectAbs aag x) \<in> authority aag s"
  using auth_graph_map_memI[OF sta_caps[OF assms] refl refl, where f="pasObjectAbs aag"]
  unfolding authority_def by simp

lemma channel_cap_no_grant:
  assumes "authority aag s \<subseteq> harmless U C" "caps_of_state s (p, i) = Some (EndpointCap ep b R)" "pasObjectAbs aag ep \<in> C"
  shows "AllowGrant \<notin> R"
proof
  assume "AllowGrant \<in> R"
  then have "(pasObjectAbs aag p, Types.Grant, pasObjectAbs aag ep) \<in> authority aag s"
    by (intro held[OF assms(2)]) (auto simp: cap_auth_conferred_def cap_rights_to_auth_def)
  with assms(1,3) have "(pasObjectAbs aag p, Types.Grant, pasObjectAbs aag ep) \<in> harmless U C" by blast
  with assms(3) show False by auto
qed

lemma wait_allowed:
  assumes own: "caps_of_state s (cur_thread s, tcb_cnode_index 0) = Some (own_cspace cn bits)" "tcb_at (cur_thread s) s" "0 < bits" "bits < 64"
    and cap: "e < 2 ^ bits" "caps_of_state s (cn, place bits e) = Some (EndpointCap ep b R)"
    and ep: "pasObjectAbs aag ep \<in> C" "AllowRead \<in> R" "AllowGrant \<notin> R"
    and address: "register_of s AARCH64_A.cap_register = e"
  shows "may_wait aag C s"
  unfolding may_wait_def
proof (intro allI impI, elim conjE)
  fix ptr r
  assume "(ptr, s) \<in> fst ((liftM data_to_cptr $ as_user (cur_thread s) $ getRegister AARCH64_A.cap_register) s)"
    and r: "(r, s) \<in> fst (lookup_cap (cur_thread s) ptr s)"
  then have ptr: "ptr = to_bl e" using address_read address by blast
  have "r = Inr (EndpointCap ep b R)"
    using slot_lookup(2)[OF own cap] r unfolding ptr validE_def valid_def by (fastforce split: sum.splits)
  then show "\<exists>ep b R. r = Inr (EndpointCap ep b R) \<and> AllowRead \<in> R \<and> AllowGrant \<notin> R \<and> pasObjectAbs aag ep \<in> C"
    using ep by blast
qed

text \<open>
  An answer comes before the next wait. It changes neither the monitor's registers nor its
  capabilities, except for the reply capability, which it uses up.
\<close>

definition registers_in :: "obj_ref \<Rightarrow> det_state \<Rightarrow> (register \<Rightarrow> machine_word) option" where
  "registers_in t s = map_option (AARCH64_A.arch_tcb_get_registers \<circ> tcb_arch) (get_tcb t s)"

definition untouched :: "det_state \<Rightarrow> obj_ref \<Rightarrow> cslot_ptr \<Rightarrow> det_state \<Rightarrow> bool" where
  "untouched st t slot s \<longleftrightarrow> cur_thread s = cur_thread st \<and> registers_in t s = registers_in t st
     \<and> (\<forall>p. p \<noteq> slot \<longrightarrow> caps_of_state s p = caps_of_state st p)"

lemma untouched_lift:
  assumes "\<And>P. f \<lbrace>\<lambda>s. P (cur_thread s)\<rbrace>" "\<And>P. f \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>" "\<And>P. f \<lbrace>\<lambda>s. P (caps_of_state s)\<rbrace>"
  shows "f \<lbrace>untouched st t slot\<rbrace>"
  unfolding untouched_def by (wp assms)

lemma set_object_registers:
  "\<lbrace>\<lambda>s. (p = t \<longrightarrow> registers_in t s = (case ko of
        TCB tcb \<Rightarrow> Some (AARCH64_A.arch_tcb_get_registers (tcb_arch tcb)) | _ \<Rightarrow> None))
      \<and> P (registers_in t s)\<rbrace>
   set_object p ko \<lbrace>\<lambda>_ s. P (registers_in t s)\<rbrace>"
  apply (wpsimp wp: set_object_wp)
  apply (erule rsubst[where P=P])
  apply (auto simp: registers_in_def get_tcb_def split: option.splits kernel_object.splits)
  done

lemma as_user_registers: "t \<noteq> r \<Longrightarrow> as_user r f \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding as_user_def by (wpsimp wp: set_object_registers)

lemma set_cap_registers: "set_cap c p \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding set_cap_def
  by (wpsimp wp: set_object_registers get_object_wp simp: split_def)
     (auto simp: get_tcb_def obj_at_def registers_in_def)

lemma thread_set_registers:
  assumes "\<And>tcb. tcb_arch (f tcb) = tcb_arch tcb"
  shows "thread_set f r \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding thread_set_def by (wpsimp wp: set_object_registers simp: assms) (simp add: registers_in_def)

lemma kept_registers:
  assumes "\<And>s. kheap (g s) = kheap s"
  shows "registers_in t (g s) = registers_in t s"
  using assms by (simp add: registers_in_def get_tcb_def)

lemma schedule_registers:
  "possible_switch_to r \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  "set_thread_state_act r \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding possible_switch_to_def set_thread_state_act_def reschedule_required_def tcb_sched_action_def
    set_scheduler_action_def set_tcb_queue_def
  by (wpsimp wp: hoare_drop_imps thread_get_wp' simp: kept_registers get_tcb_queue_def)+

lemma set_thread_state_registers: "set_thread_state r x \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding set_thread_state_def by (wpsimp wp: set_object_registers schedule_registers) (simp add: registers_in_def)

lemma memory_registers: "do_machine_op f \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding do_machine_op_def by (wpsimp simp: kept_registers)

lemma extended_registers: "do_extended_op x \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding do_extended_op_def by (wpsimp simp: kept_registers)

lemma empty_slot_ext_registers: "empty_slot_ext slot p \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding empty_slot_ext_def update_cdt_list_def set_cdt_list_def by (wpsimp simp: kept_registers)

lemma copy_mrs_caps: "copy_mrs q sbuf r buf n \<lbrace>\<lambda>s. P (caps_of_state s)\<rbrace>"
  unfolding copy_mrs_def by (wp mapM_wp' | wpc | simp del: upt.simps)+

lemma delete_reply_registers:
  "\<lbrace>\<lambda>s. (\<exists>r m R. caps_of_state s slot = Some (ReplyCap r m R)) \<and> P (registers_in t s)\<rbrace>
   cap_delete_one slot \<lbrace>\<lambda>_ s. P (registers_in t s)\<rbrace>"
  unfolding cap_delete_one_def
  apply (rule bind_wp[OF _ get_cap_sp])
  apply (rule_tac S="\<exists>r m R. cap = ReplyCap r m R" in hoare_gen_asm_spec)
   apply (clarsimp simp: cte_wp_at_caps_of_state)
  apply clarsimp
  apply (wpsimp wp: set_cap_registers extended_registers empty_slot_ext_registers get_cap_wp
      simp: empty_slot_def post_cap_deletion_def set_cdt_def set_original_def is_final_cap_def kept_registers)
  done

lemma writes_registers:
  assumes "t \<noteq> r"
  shows "set_mrs r buf msg \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
    and "copy_mrs q sbuf r buf n \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
    and "set_message_info r mi \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
proof -
  note known = assms[symmetric]
  have store: "store_word_offs p i v \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>" for p i v
    unfolding store_word_offs_def by (wpsimp wp: memory_registers)
  show "set_mrs r buf msg \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
    unfolding set_mrs_def
    by (wp set_object_registers zipWithM_x_inv' store | wpc | simp add: known del: upt.simps)+
  show "copy_mrs q sbuf r buf n \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
    unfolding copy_mrs_def
    by (wp as_user_registers[OF assms] mapM_wp' store | wpc | simp del: upt.simps)+
  show "set_message_info r mi \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
    unfolding set_message_info_def by (wp as_user_registers[OF assms])
qed

lemma send_reply_untouched:
  assumes "t \<noteq> r"
  shows "do_ipc_transfer t None 0 False r \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
    and "do_ipc_transfer t None 0 False r \<lbrace>\<lambda>s :: det_state. Q (caps_of_state s)\<rbrace>"
  unfolding do_ipc_transfer_def do_normal_transfer_def do_fault_transfer_def transfer_caps_def
    if_False return_bind transfer_caps_loop.simps
  by (wp writes_registers[OF assms] as_user_registers[OF assms] copy_mrs_caps thread_get_wp' | wpc | simp)+

lemma fault_reply_untouched:
  assumes "t \<noteq> r"
  shows "handle_fault_reply f r label msg \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
    and "handle_fault_reply f r label msg \<lbrace>\<lambda>s :: det_state. Q (caps_of_state s)\<rbrace>"
    and "handle_fault_reply f r label msg \<lbrace>\<lambda>s :: det_state. R (cur_thread s)\<rbrace>"
  using assms by (cases f; wpsimp wp: as_user_registers simp: AARCH64_A.handle_arch_fault_reply_def)+

abbreviation answering :: "det_state \<Rightarrow> obj_ref \<Rightarrow> cslot_ptr \<Rightarrow> det_state \<Rightarrow> bool" where
  "answering st t slot s \<equiv> untouched st t slot s \<and> (\<exists>r m R. caps_of_state s slot = Some (ReplyCap r m R))"

lemma answering_lift:
  assumes "\<And>P. f \<lbrace>\<lambda>s. P (cur_thread s)\<rbrace>" "\<And>P. f \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>" "\<And>P. f \<lbrace>\<lambda>s. P (caps_of_state s)\<rbrace>"
  shows "f \<lbrace>answering st t slot\<rbrace>"
  by (rule hoare_vcg_conj_lift[OF untouched_lift[OF assms] assms(3)])

lemma delete_reply_untouched: "\<lbrace>answering st t slot\<rbrace> cap_delete_one slot \<lbrace>\<lambda>_. untouched st t slot\<rbrace>"
proof -
  have "\<lbrace>answering st t slot\<rbrace> cap_delete_one slot \<lbrace>\<lambda>_ s. \<forall>p. p \<noteq> slot \<longrightarrow> caps_of_state s p = caps_of_state st p\<rbrace>"
    unfolding cap_delete_one_def untouched_def
    apply (rule bind_wp[OF _ get_cap_sp])
    apply (rule_tac S="\<exists>r m R. cap = ReplyCap r m R" in hoare_gen_asm_spec)
     apply (clarsimp simp: cte_wp_at_caps_of_state)
    apply clarsimp
    apply (wpsimp wp: empty_slot_caps_of_state simp: is_final_cap_def)
    done
  moreover have "\<lbrace>answering st t slot\<rbrace> cap_delete_one slot \<lbrace>\<lambda>_ s. registers_in t s = registers_in t st\<rbrace>"
    by (rule hoare_weaken_pre, rule delete_reply_registers) (simp add: untouched_def)
  moreover have "\<lbrace>answering st t slot\<rbrace> cap_delete_one slot \<lbrace>\<lambda>_ s. cur_thread s = cur_thread st\<rbrace>"
    by (rule hoare_weaken_pre, wp) (simp add: untouched_def)
  ultimately show ?thesis unfolding untouched_def valid_def by blast
qed

lemma reply_untouched:
  assumes "t \<noteq> r"
  shows "\<lbrace>answering st t slot\<rbrace> do_reply_transfer t r slot False \<lbrace>\<lambda>_. untouched st t slot\<rbrace>"
proof -
  have state: "set_thread_state r x \<lbrace>untouched st t slot\<rbrace>" for x
    by (rule untouched_lift[OF _ set_thread_state_registers]) wp+
  have switch: "possible_switch_to r \<lbrace>untouched st t slot\<rbrace>"
    by (rule untouched_lift[OF _ schedule_registers(1)]) wp+
  have clear: "thread_set (tcb_fault_update Map.empty) r \<lbrace>untouched st t slot\<rbrace>"
    by (rule untouched_lift[OF _ thread_set_registers]) (wpsimp wp: thread_set_caps_of_state_trivial simp: ran_tcb_cap_cases)+
  note resume = untouched_lift[OF fault_reply_untouched(3)[OF assms] fault_reply_untouched(1)[OF assms]
      fault_reply_untouched(2)[OF assms]]
  have send: "do_ipc_transfer t None 0 False r \<lbrace>answering st t slot\<rbrace>"
    by (rule answering_lift[OF _ send_reply_untouched(1)[OF assms] send_reply_untouched(2)[OF assms]]) wp
  show ?thesis unfolding do_reply_transfer_def
    by (wp state switch clear resume send delete_reply_untouched thread_get_wp' gts_wp | wpc | simp split del: if_split)+
qed

lemma own_reply_fails:
  assumes "ct_active st"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> do_reply_transfer t (cur_thread st) slot grant \<lbrace>Q\<rbrace>"
  unfolding do_reply_transfer_def
  apply (rule bind_wp[OF _ gts_sp])
  apply (rule hoare_assume_pre)
  using assms
  apply (auto simp: ct_in_state_def st_tcb_at_def obj_at_def)
  done

lemma handle_reply_untouched:
  assumes "ct_active st" "may_answer st"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_reply \<lbrace>\<lambda>_. untouched st (cur_thread st) (cur_thread st, tcb_cnode_index 3)\<rbrace>"
proof -
  let ?slot = "(cur_thread st, tcb_cnode_index 3)"
  have "\<lbrace>\<lambda>s. s = st\<rbrace> do_reply_transfer (cur_thread st) caller ?slot (AllowGrant \<in> R) \<lbrace>\<lambda>_. untouched st (cur_thread st) ?slot\<rbrace>"
    if "caps_of_state st ?slot = Some (ReplyCap caller False R)" for caller R
  proof (cases "caller = cur_thread st")
    case True
    then show ?thesis using own_reply_fails[OF assms(1)] by simp
  next
    case False
    have "AllowGrant \<notin> R" using assms(2) that unfolding may_answer_def by blast
    then show ?thesis using reply_untouched[OF False[symmetric], of st ?slot] that
      by (auto simp: untouched_def elim!: hoare_weaken_pre)
  qed
  then show ?thesis unfolding handle_reply_def
    apply -
    apply (rule bind_wp[OF _ gets_sp])
    apply (rule bind_wp[OF _ get_cap_sp])
    apply (rule hoare_assume_pre)
    apply (clarsimp simp: cte_wp_at_caps_of_state)
    apply (case_tac caller_cap; simp; (solves \<open>wpsimp simp: untouched_def\<close>)?)
    apply (rename_tac caller master R)
    apply (case_tac master; simp; (solves \<open>wpsimp\<close>)?)
    apply (rule hoare_weaken_pre, assumption, simp)
    done
qed

section \<open>One call on the list\<close>

text \<open>
  \<open>alone\<close> says that the monitor's thread is the only one of its party.
\<close>

definition alone :: "'a PAS \<Rightarrow> det_state \<Rightarrow> bool" where
  "alone aag s \<longleftrightarrow> (\<forall>t. tcb_at t s \<and> pasObjectAbs aag t = pasObjectAbs aag (cur_thread s) \<longrightarrow> t = cur_thread s)"

lemma answer_allowed:
  assumes rules: "authority aag st \<subseteq> harmless U C" "alone aag st"
    and kernel: "invs st" "ct_active st"
  shows "may_answer st"
  unfolding may_answer_def
proof (intro allI impI notI)
  fix caller R
  assume cap: "caps_of_state st (cur_thread st, tcb_cnode_index 3) = Some (ReplyCap caller False R)" and "AllowGrant \<in> R"
  then have "(pasObjectAbs aag (cur_thread st), Types.Grant, pasObjectAbs aag caller) \<in> authority aag st"
    by (intro held[OF cap]) (auto simp: cap_auth_conferred_def reply_cap_rights_to_auth_def)
  with rules(1) have same: "pasObjectAbs aag caller = pasObjectAbs aag (cur_thread st)" by fastforce
  have "has_reply_cap caller st"
    unfolding has_reply_cap_def is_reply_cap_to_def using cap by (fastforce simp: cte_wp_at_caps_of_state)
  then have waits: "st_tcb_at awaiting_reply caller st"
    using invs_valid_reply_caps[OF kernel(1)] unfolding valid_reply_caps_def by blast
  then have "caller = cur_thread st" using same rules(2) unfolding alone_def by (blast intro: st_tcb_at_tcb_at)
  with waits kernel(2) show False by (auto simp: ct_in_state_def st_tcb_at_def obj_at_def)
qed

theorem listed_call_may_do:
  assumes plan: "follows_plan aag untrusted chans use cn bits st"
    and call: "listed use c" "carries c st"
    and rules: "authority aag st \<subseteq> harmless untrusted chans" "alone aag st"
    and kernel: "invs st" "ct_active st"
  shows "may_do aag untrusted chans (call_event c) st"
proof -
  have thread: "tcb_at (cur_thread st) st" using invs_cur[OF kernel(1)] unfolding cur_tcb_def .
  note p = plan[unfolded slots_planned_def]
  have own: "caps_of_state st (cur_thread st, tcb_cnode_index 0) = Some (own_cspace cn bits)" "0 < bits" "bits < 64"
    using p by blast+
  have answer: "may_answer st" by (rule answer_allowed[OF rules kernel])
  have "cap_table_at bits cn st"
    using caps_of_state_valid[OF kernel(1) own(1)] unfolding own_cspace_def by (simp add: valid_cap_simps)
  then have apart: "cn \<noteq> cur_thread st" using thread
    unfolding obj_at_def by (auto simp: is_obj_defs)
  have wait: "may_wait aag chans s"
    if e: "use e = Control" "register_of st AARCH64_A.cap_register = e"
      and s: "untouched st (cur_thread st) (cur_thread st, tcb_cnode_index 3) s" for e s
  proof -
    obtain ep b R where k: "e < 2 ^ bits" "caps_of_state st (cn, place bits e) = Some (EndpointCap ep b R)"
        "pasObjectAbs aag ep \<in> chans" "AllowRead \<in> R"
      using planned(8)[OF plan e(1)] by blast
    have right: "AllowGrant \<notin> R" by (rule channel_cap_no_grant[OF rules(1) k(2,3)])
    have same: "cur_thread s = cur_thread st" "registers_in (cur_thread st) s = registers_in (cur_thread st) st"
        "\<And>p. p \<noteq> (cur_thread st, tcb_cnode_index 3) \<Longrightarrow> caps_of_state s p = caps_of_state st p"
      using s unfolding untouched_def by blast+
    have t: "tcb_at (cur_thread s) s"
      using same(2) thread unfolding same(1) registers_in_def by (auto simp: tcb_at_def)
    have r: "register_of s AARCH64_A.cap_register = e"
      using same(1,2) thread t e(2) unfolding registers_in_def register_of_def by (auto simp: tcb_at_def)
    have c: "caps_of_state s (cur_thread s, tcb_cnode_index 0) = Some (own_cspace cn bits)"
      using same(3)[of "(cur_thread st, tcb_cnode_index 0)"] own(1) unfolding same(1) by simp
    have d: "caps_of_state s (cn, place bits e) = Some (EndpointCap ep b R)"
      using same(3)[of "(cn, place bits e)"] k(2) apart by simp
    show ?thesis by (rule wait_allowed[OF c t own(2,3) k(1) d k(3,4) right r])
  qed
  have start: "untouched st (cur_thread st) (cur_thread st, tcb_cnode_index 3) st" by (simp add: untouched_def)
  show ?thesis
  proof (cases "has_message c \<and> c \<noteq> Yield")
    case True
    then have m: "has_message c" "c \<noteq> Yield" by blast+
    note request = listed_request_allowed[OF plan call m thread]
    then show ?thesis using m unfolding has_message_def by (cases c) simp_all
  next
    case False
    then consider "c = Yield" | e where "c = Recv e" | e info where "c = ReplyRecv e info"
      unfolding has_message_def by blast
    then show ?thesis
    proof cases
      case 1
      then show ?thesis by simp
    next
      case 2
      then have "use e = Control" "register_of st AARCH64_A.cap_register = e"
        using call unfolding carries_def by simp_all
      from wait[OF this start] 2 show ?thesis by simp
    next
      case 3
      then have e: "use e = Control" "register_of st AARCH64_A.cap_register = e"
        using call unfolding carries_def by simp_all
      have "may_wait aag chans s" if "(r, s) \<in> fst (handle_reply st)" for r s
        by (rule wait[OF e use_valid[OF that handle_reply_untouched[OF kernel(2) answer] refl]])
      with answer 3 show ?thesis by simp
    qed
  qed
qed

lemma listed_call_allowed:
  assumes "untrusted \<noteq> {}" "may_run aag untrusted st" "ct_running st" "alone aag st"
    and plan: "follows_plan aag untrusted (channels aag untrusted st) use cn bits st"
    and call: "listed use c" "carries c st"
  shows "may_do aag untrusted (channels aag untrusted st) (call_event c) st"
proof -
  obtain u where u: "u \<in> untrusted" using assms(1) by blast
  have rules: "\<forall>u \<in> untrusted. state_keeps_rules (running aag u) st"
    using assms(2) unfolding may_run_def by (elim conjE)
  have "invs st" using assms(2) unfolding may_run_def by (elim conjE) simp
  then show ?thesis
    by (rule listed_call_may_do[OF plan call rules_harmless[OF u rules] assms(4)]) (rule active_from_running[OF assms(3)])
qed

text \<open>The main result. The rules of the integrity theorem still hold after a call on the list.\<close>

theorem listed_call_keeps_rules:
  assumes "untrusted \<noteq> {}" "may_run aag untrusted st" "ct_running st" "no_vcpu_active (arch_state st)" "alone aag st"
    and plan: "follows_plan aag untrusted (channels aag untrusted st) use cn bits st"
    and call: "listed use c" "carries c st"
    and step: "(r, s) \<in> fst (call_kernel (call_event c) st)"
  shows "may_run aag untrusted s"
  by (rule monitor_entry_keeps_rules[OF assms(1,2) impI[OF assms(3)] assms(4)
        listed_call_allowed[OF assms(1-3,5) plan call] step])

section \<open>Runs in which the monitor makes only calls on the list\<close>

text \<open>
  \<open>listed_step\<close> is a step of the monitor, as \<open>monitor_step\<close> is, but its condition is about the calls
  of the C code. Each time that the monitor enters the kernel, this is an interrupt or a call on
  the list, and its slots hold what the plan says.
\<close>

definition listed_step :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> nat
    \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "listed_step aag untrusted use cn bits = {(((tc, s), m, e), g'). (\<exists>uop. (((tc, s), m, e), g') \<in> Step (ADT_A uop) ())
     \<and> (\<forall>ev r s1. m = KernelMode \<and> e = Some ev \<and> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)
          \<longrightarrow> no_vcpu_active (arch_state s1) \<and> (ev = event.Interrupt
            \<or> alone aag s1 \<and> follows_plan aag untrusted (channels aag untrusted s1) use cn bits s1
              \<and> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1)))}"

lemma listed_step_allowed:
  assumes step: "(g, g') \<in> listed_step aag untrusted use cn bits"
    and go: "may_go_on aag untrusted g" and some: "untrusted \<noteq> {}"
  shows "(g, g') \<in> monitor_step aag untrusted"
proof -
  obtain tc s m e where g: "g = ((tc, s), m, e)" by (metis prod.exhaust)
  obtain u where u: "u \<in> untrusted" using some by blast
  have ok: "may_run aag untrusted s" using go g by simp
  have "no_vcpu_active (arch_state s1) \<and> may_do aag untrusted (channels aag untrusted s1) ev s1"
    if now: "m = KernelMode" "e = Some ev" and s1: "(r, s1) \<in> fst (save_registers tc (cur_thread s) s)" for ev r s1
  proof (cases "ev = event.Interrupt")
    case True
    then show ?thesis using step now s1 unfolding listed_step_def g by auto
  next
    case False
    then have "ct_running s" using go now unfolding g by auto
    then have run: "may_run aag untrusted s1" "ct_running s1" using saved_may_run[OF ok u s1] by blast+
    have "no_vcpu_active (arch_state s1) \<and> alone aag s1 \<and> follows_plan aag untrusted (channels aag untrusted s1) use cn bits s1
        \<and> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1)"
      using step now s1 False unfolding listed_step_def g by auto
    then obtain c where c: "ev = call_event c" "listed use c" "carries c s1"
        and s: "no_vcpu_active (arch_state s1)" "alone aag s1"
          "follows_plan aag untrusted (channels aag untrusted s1) use cn bits s1"
      by blast
    from listed_call_allowed[OF some run s(2,3) c(2,3)] show ?thesis unfolding c(1) using s(1) by (rule conjI[rotated])
  qed
  with step show ?thesis unfolding listed_step_def monitor_step_def g by (simp only: mem_Collect_eq prod.case) blast
qed

theorem listed_run_keeps_rules:
  assumes "(g, g') \<in> (untrusted_step aag untrusted \<union> listed_step aag untrusted use cn bits)\<^sup>*"
    and "may_go_on aag untrusted g" "untrusted \<noteq> {}"
  shows "may_go_on aag untrusted g'"
  using assms(1)
proof (induction rule: rtrancl_induct)
  case base
  show ?case by (rule assms(2))
next
  case (step g1 g2)
  from step.hyps(2) show ?case
  proof
    assume "(g1, g2) \<in> untrusted_step aag untrusted"
    from step_goes_on[OF this step.IH] show ?thesis .
  next
    assume "(g1, g2) \<in> listed_step aag untrusted use cn bits"
    from monitor_step_goes_on[OF listed_step_allowed[OF this step.IH assms(3)] step.IH assms(3)] show ?thesis .
  qed
qed

section \<open>The registers that seL4's library sets\<close>

text \<open>
  \<open>proofs/calls/proof/Agentic_Library_Calls.thy\<close> proves from the C code of seL4's library that each
  call enters the kernel once, with an entry that \<open>passes_on\<close> the call. An entry has the values of the
  registers and of the program's memory. \<open>delivered\<close> says that the kernel starts from the same values:
  the thread's saved registers are those of the entry, the event is the one with the number in x7,
  and the message buffer that the kernel finds for the thread holds the words that the program has
  at its own address for the buffer, \<open>ubuf\<close>. That is about the hardware, the first instructions of the
  kernel and the thread's page tables, and is assumed.
\<close>

fun syscall_number :: "syscall \<Rightarrow> 64 word" where
  "syscall_number SysCall = - 1"
| "syscall_number SysReplyRecv = - 2"
| "syscall_number SysSend = - 3"
| "syscall_number SysNBSend = - 4"
| "syscall_number SysRecv = - 5"
| "syscall_number SysReply = - 6"
| "syscall_number SysYield = - 7"
| "syscall_number SysNBRecv = - 8"

definition delivered :: "kernel_entry \<Rightarrow> machine_word \<Rightarrow> event \<Rightarrow> det_state \<Rightarrow> bool" where
  "delivered e ubuf ev s \<longleftrightarrow> (\<exists>number. ev = SyscallEvent number \<and> syscall_number number = entry_number e)
     \<and> map (register_of s) (AARCH64_A.cap_register # AARCH64_A.msg_info_register # AARCH64_A.msg_registers)
         = entry_registers e
     \<and> (\<forall>buf. (Some buf, s) \<in> fst (AARCH64_A.lookup_ipc_buffer False (cur_thread s) s) \<longrightarrow>
          (\<forall>n < 128. buffer_word s buf n = nth_word (entry_memory e) ubuf n))"

lemma message_fits:
  assumes "sends c = (address, kind, caps, args)"
  shows "length caps \<le> 1" "length args \<le> 6"
  using assms by (cases c; auto)+

theorem passed_on_call_carries:
  assumes passed: "passes_on c ubuf e" and there: "delivered e ubuf ev s"
  shows "ev = call_event c" and "carries c s"
proof -
  obtain number where ev: "ev = SyscallEvent number" "syscall_number number = call_number c"
    using passed there unfolding passes_on_def delivered_def by auto
  then show "ev = call_event c" by (cases c; cases number; simp)
  obtain address kind caps args where c: "sends c = (address, kind, caps, args)" by (metis prod.exhaust)
  note few = message_fits[OF c]
  have regs: "register_of s AARCH64_A.cap_register = entry_registers e ! 0"
      "register_of s AARCH64_A.msg_info_register = entry_registers e ! 1"
    using there unfolding delivered_def by (metis (no_types, lifting) list.simps(9) nth_Cons_0 nth_Cons_Suc One_nat_def)+
  have four: "length AARCH64_A.msg_registers = 4"
    using passed arg_cong[where f=length, OF conjunct1[OF conjunct2[OF there[unfolded delivered_def]]]]
    unfolding passes_on_def by simp
  have msg: "register_of s (AARCH64_A.msg_registers ! i) = entry_registers e ! (2 + i)" if "i < 4" for i
    using there that four unfolding delivered_def
    by (metis (no_types, lifting) add_2_eq_Suc list.simps(9) nth_Cons_Suc nth_map)
  have buf: "buffer_word s buf n = nth_word (entry_memory e) ubuf n"
    if "(Some buf, s) \<in> fst (AARCH64_A.lookup_ipc_buffer False (cur_thread s) s)" "n < 128" for buf n
    using there that unfolding delivered_def by blast
  show "carries c s"
  proof (cases "has_message c")
    case True
    then have p: "entry_registers e ! 0 = address" "entry_registers e ! 1 = message_word kind caps args"
        "\<And>i. i < length args \<Longrightarrow> i < 4 \<Longrightarrow> entry_registers e ! (2 + i) = args ! i"
        "\<And>i. i < length args \<Longrightarrow> 4 \<le> i \<Longrightarrow> nth_word (entry_memory e) ubuf (i + 1) = args ! i"
        "\<And>i. i < length caps \<Longrightarrow> nth_word (entry_memory e) ubuf (122 + i) = caps ! i"
      using passed c unfolding passes_on_def has_message_def by (cases c; auto)+
    show ?thesis unfolding carries_def c prod.case
      using few p by (auto simp: regs msg buf buffer_cptr_index_def msg_max_length_def)
  next
    case False
    then show ?thesis using passed c unfolding passes_on_def has_message_def carries_def
      by (cases c) (auto simp: regs)
  qed
qed

end
