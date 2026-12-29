(*
 * An example in which the monitor runs and makes a call, for every kind of call that its C code
 * makes, and the result of one of them. For issue 90.
 *)

theory Agentic_Monitor_At_Work
  imports Agentic_Monitor_Bounds
begin

text \<open>
  \<open>proofs/calls\<close> proves that the monitor makes only calls on a list, and \<open>library_run_keeps_plan\<close>
  says what follows, if the monitor's registers and message buffer hold the call. In
  \<open>agent_at_work\<close> the monitor only waits. This theory builds a second state, in which the monitor
  runs and is about to make a call. It does so for every call on the list for the example's slots,
  and proves that all the conditions hold there. So the theorems do speak of a monitor that uses
  its capabilities.
\<close>

section \<open>A message for each call\<close>

text \<open>
  \<open>call_entry c buf\<close> is what a program hands over for the call \<open>c\<close>: the registers, and a memory
  that is zero but for the message buffer at \<open>buf\<close>.
\<close>

definition message_words :: "kernel_call \<Rightarrow> nat \<Rightarrow> machine_word" where
  "message_words c n = (case sends c of (address, kind, caps, args) \<Rightarrow>
     if 5 \<le> n \<and> n \<le> length args then args ! (n - 1)
     else if 122 \<le> n \<and> n < 122 + length caps then caps ! (n - 122) else 0)"

definition message_memory :: "kernel_call \<Rightarrow> machine_word \<Rightarrow> machine_word \<Rightarrow> 8 word" where
  "message_memory c buf p = (let n = unat (p - buf) in
     if n < 4096 then ucast (drop_bit (8 * (n mod 8)) (message_words c (n div 8))) else 0)"

definition call_entry :: "kernel_call \<Rightarrow> machine_word \<Rightarrow> kernel_entry" where
  "call_entry c buf = (case sends c of (address, kind, caps, args) \<Rightarrow>
     Entry (call_number c)
       (address # (case c of ReplyRecv _ info \<Rightarrow> info | _ \<Rightarrow> message_word kind caps args) # take 4 (args @ [0, 0, 0, 0]))
       (message_memory c buf))"

lemma bit_of_bytes:
  "(word_rcat ws :: machine_word) !! n \<longleftrightarrow> n < 64 \<and> n div 8 < length ws \<and> (rev ws ! (n div 8)) !! (n mod 8)"
  for ws :: "8 word list"
  using bit_horner_sum_uint_exp_iff[of "rev ws" n] by (auto simp: word_rcat_def bit_word_of_int_iff)

lemma eight_bytes:
  "word_rcat (map (\<lambda>i. ucast (drop_bit (8 * (7 - nat i)) w) :: 8 word) [0 .. 7]) = (w :: machine_word)"
proof (rule bit_word_eqI)
  fix n assume n: "n < LENGTH(64)"
  have l: "[0 .. 7 :: int] = [0, 1, 2, 3, 4, 5, 6, 7]" by (simp add: upto.simps)
  define k m where "k = n div 8" and "m = n mod 8"
  then have nkm: "n = 8 * k + m" and m: "m < 8" and k: "k < 8" using n by simp_all
  have d: "(8 * k + m) div 8 = k" "(8 * k + m) mod 8 = m" using m by simp_all
  have "k \<in> {0, 1, 2, 3, 4, 5, 6, 7}" using k by auto
  then show "(word_rcat (map (\<lambda>i. ucast (drop_bit (8 * (7 - nat i)) w) :: 8 word) [0 .. 7]) :: machine_word) !! n = w !! n"
    using m unfolding l nkm bit_of_bytes d
    by (simp only: insert_iff empty_iff, elim disjE) (simp_all add: bit_simps)
qed

lemma word_of_message:
  assumes "n < 512"
  shows "nth_word (message_memory c buf) buf n = message_words c n"
proof -
  have "message_memory c buf (buf + of_nat (n * 8) + (7 - of_int i)) = ucast (drop_bit (8 * (7 - nat i)) (message_words c n))"
    if "i \<in> set [0 .. 7]" for i
  proof -
    from that have i: "0 \<le> i" "i \<le> 7" by auto
    then have "(7 - of_int i :: machine_word) = of_nat (7 - nat i)" by (simp add: of_nat_diff)
    then have "buf + of_nat (n * 8) + (7 - of_int i) - buf = (of_nat (n * 8 + (7 - nat i)) :: machine_word)" by simp
    moreover have "unat (of_nat (n * 8 + (7 - nat i)) :: machine_word) = n * 8 + (7 - nat i)"
      using assms by (subst unat_of_nat) simp
    ultimately have "unat (buf + of_nat (n * 8) + (7 - of_int i) - buf) = n * 8 + (7 - nat i)" by simp
    moreover have "(n * 8 + (7 - nat i)) div 8 = n" "(n * 8 + (7 - nat i)) mod 8 = 7 - nat i" by simp_all
    ultimately show ?thesis using assms unfolding message_memory_def Let_def by simp
  qed
  then show ?thesis unfolding nth_word_def word_in_def
    by (subst eight_bytes[symmetric, of "message_words c n"]) (intro arg_cong[where f=word_rcat] map_cong refl)
qed

lemma entry_words: "n < 512 \<Longrightarrow> nth_word (entry_memory (call_entry c buf)) buf n = message_words c n"
  using word_of_message by (simp add: call_entry_def split: prod.splits)

theorem call_entry_passes_on: "passes_on c buf (call_entry c buf)"
  by (cases c) (simp_all add: passes_on_def entry_words All_less_Suc2 message_words_def, simp_all add: call_entry_def)

section \<open>A state in which the monitor runs\<close>

context Arch begin

text \<open>
  It differs from \<open>agent_at_work\<close> in what a request changes. The monitor runs, and no longer waits
  on its endpoint. The agent is ready to run and waits for its turn. The monitor's message buffer
  holds the rest of the message of the call \<open>c\<close>.
\<close>

definition monitor_running :: tcb where "monitor_running = monitor_tcb\<lparr>tcb_state := Running\<rparr>"

definition woken :: "thread_state \<Rightarrow> det_state" where
  "woken st = agent_at_work\<lparr>kheap := (kheap agent_at_work)(endpoint \<mapsto> kernel_object.Endpoint IdleEP,
     monitor_thread \<mapsto> TCB (monitor_tcb\<lparr>tcb_state := st\<rparr>))\<rparr>"

definition monitor_at_work :: "kernel_call \<Rightarrow> det_state" where
  "monitor_at_work c = (woken Running)\<lparr>cur_thread := monitor_thread,
     ready_queues := (\<lambda>d p. if d = 0 \<and> p = 0 then [agent_thread] else []),
     machine_state := init_machine_state\<lparr>underlying_memory := message_memory c monitor_buffer\<rparr>\<rparr>"

lemma waiting_state: "tcb_state monitor_tcb = BlockedOnReceive endpoint \<lparr>receiver_can_grant = False\<rparr>"
  by (simp add: monitor_tcb_def)

lemma working_simps [simp]:
  "kheap (monitor_at_work c) = (kheap agent_at_work)(endpoint \<mapsto> kernel_object.Endpoint IdleEP,
     monitor_thread \<mapsto> TCB monitor_running)"
  "cur_thread (monitor_at_work c) = monitor_thread" "cdt (monitor_at_work c) = Map.empty"
  "idle_thread (monitor_at_work c) = idle_thread_ptr" "scheduler_action (monitor_at_work c) = resume_cur_thread"
  "interrupt_states (monitor_at_work c) = (\<lambda>_. irq_state.IRQInactive)"
  "interrupt_irq_node (monitor_at_work c) = interrupt_irq_node agent_at_work"
  "arch_state (monitor_at_work c) = arch_state agent_at_work"
  "cdt_list (monitor_at_work c) = (\<lambda>_. [])" "cur_domain (monitor_at_work c) = 0"
  "ready_queues (monitor_at_work c) = (\<lambda>d p. if d = 0 \<and> p = 0 then [agent_thread] else [])"
  "machine_state (monitor_at_work c) = init_machine_state\<lparr>underlying_memory := message_memory c monitor_buffer\<rparr>"
  "is_original_cap (monitor_at_work c) = is_original_cap agent_at_work"
  by (simp_all add: monitor_at_work_def woken_def monitor_running_def)

lemma same_caps [simp]: "caps_of_state (monitor_at_work c) = caps_of_state agent_at_work"
proof (rule ext)
  fix slot :: cslot_ptr
  obtain p i where slot: "slot = (p, i)" by (cases slot)
  show "caps_of_state (monitor_at_work c) slot = caps_of_state agent_at_work slot"
  proof (cases "p = monitor_thread \<or> p = endpoint")
    case True
    then show ?thesis unfolding slot
      by (elim disjE)
         (simp_all add: thread_caps[of _ _ monitor_running] thread_caps[of _ _ monitor_tcb]
            other_caps[of "monitor_at_work c" endpoint "kernel_object.Endpoint IdleEP"]
            other_caps[of agent_at_work endpoint "kernel_object.Endpoint (RecvEP [monitor_thread])"]
            monitor_running_def tcb_cnode_map_def)
  next
    case False
    then show ?thesis unfolding slot by (simp add: caps_of_state_cte_wp_at cte_wp_at_cases)
  qed
qed

lemma same_threads [simp]: "tcb_at p (monitor_at_work c) = tcb_at p agent_at_work"
  by (auto simp: obj_at_def is_tcb)

lemma same_view: "view (monitor_at_work c) = view agent_at_work"
  by (simp add: view_def links_def)

subsection \<open>The kernel's invariants hold in it\<close>

text \<open>
  The change is one that the kernel's own operations make: it takes the monitor out of the queue
  of the endpoint, and lets it run. l4v proves that these keep the invariants.
\<close>

lemma stop_waiting:
  "((), woken Inactive) \<in> fst (blocked_cancel_ipc (tcb_state monitor_tcb) monitor_thread agent_at_work)"
  by (simp add: blocked_cancel_ipc_def waiting_state get_blocking_object_def get_simple_ko_def set_simple_ko_def
      get_object_def set_object_def get_ep_queue_def set_thread_state_def set_thread_state_act_def get_thread_state_def
      thread_get_def in_monad gets_the_def get_tcb_def partial_inv_def a_type_def woken_def is_ep_def
      ep_at_typ obj_at_def fun_upd_twist)

lemma start_running:
  "((), woken Running) \<in> fst (set_thread_state monitor_thread Running (woken Inactive))"
  by (simp add: set_object_def get_object_def set_thread_state_def set_thread_state_act_def get_thread_state_def
      thread_get_def in_monad gets_the_def get_tcb_def a_type_def woken_def)

lemma woken_invs: "invs (woken Running)"
proof -
  have "invs (woken Inactive)"
    by (rule use_valid[OF stop_waiting blocked_cancel_ipc_invs])
       (simp add: agent_at_work_invs pred_tcb_at_def obj_at_def)
  moreover have "ex_nonz_cap_to monitor_thread (woken Inactive)"
  proof -
    have "caps_of_state (woken Inactive) (start_cnode, [False, False, True]) = Some (ThreadCap monitor_thread)"
      by (simp add: cnode_caps[OF _ well_formed_caps(3)] woken_def start_caps_def)
    then show ?thesis unfolding ex_nonz_cap_to_def by (auto simp: cte_wp_at_caps_of_state intro!: exI)
  qed
  moreover have "caps_of_state (woken Inactive) (monitor_thread, tcb_cnode_index 2)
      = Some (ReplyCap monitor_thread True {AllowGrant, AllowWrite})"
    by (simp add: thread_caps woken_def monitor_tcb_def tcb_cnode_map_def)
  moreover have "monitor_thread \<noteq> idle_thread_ptr"
  proof
    assume "monitor_thread = idle_thread_ptr"
    then have "kheap agent_at_work idle_thread_ptr = Some (TCB monitor_tcb)" using new_objects(2) by (simp only:)
    then show False using idle(1) by (simp add: valid_idle_def pred_tcb_at_def obj_at_def waiting_state)
  qed
  ultimately show ?thesis
    by (intro use_valid[OF start_running sts_invs_minor2])
       (auto simp: pred_tcb_at_def obj_at_def woken_def cte_wp_at_caps_of_state is_master_reply_cap_def)
qed

lemma message_in_buffer:
  assumes "message_memory c monitor_buffer p \<noteq> 0"
  shows "p && ~~ mask 12 = monitor_buffer"
proof -
  from assms have "unat (p - monitor_buffer) < 2 ^ 12" by (simp add: message_memory_def Let_def split: if_split_asm)
  then have small: "p - monitor_buffer < 2 ^ 12" by (simp add: word_less_nat_alt)
  have a: "is_aligned monitor_buffer 12" by (rule aligned_places)
  have p: "p = monitor_buffer + (p - monitor_buffer)" by simp
  show "p && ~~ mask 12 = monitor_buffer" using is_aligned_add_helper[OF a small] p by simp
qed

theorem monitor_at_work_invs: "invs (monitor_at_work c)"
proof -
  have m: "valid_machine_state (monitor_at_work c)"
    unfolding valid_machine_state_def
  proof (intro allI)
    fix p
    have "in_user_frame p (monitor_at_work c)" if "message_memory c monitor_buffer p \<noteq> 0"
      unfolding in_user_frame_def
      by (rule exI[of _ ARMSmallPage]) (simp add: message_in_buffer[OF that] pageBits_def obj_at_def a_type_def)
    then show "in_user_frame p (monitor_at_work c) \<or> underlying_memory (machine_state (monitor_at_work c)) p = 0"
      by auto
  qed
  have "tcb_at monitor_thread (woken Running)" by (simp add: obj_at_def is_tcb woken_def)
  moreover have "valid_irq_states (monitor_at_work c)"
    using irqs(3) by (simp add: valid_irq_states_def)
  moreover have "pspace_respects_device_region (monitor_at_work c)" "cap_refs_respects_device_region (monitor_at_work c)"
  proof -
    have mem: "device_mem (monitor_at_work c) = device_mem (woken Running)"
      by (simp add: device_mem_def in_device_frame_def monitor_at_work_def)
    have dev: "device_state (machine_state (woken Running)) = device_state init_machine_state" by (simp add: woken_def)
    show "pspace_respects_device_region (monitor_at_work c)"
      using woken_invs[unfolded invs_def valid_state_def] mem dev
      by (simp add: pspace_respects_device_region_def user_mem_def in_user_frame_def monitor_at_work_def)
    show "cap_refs_respects_device_region (monitor_at_work c)"
      using devices(2) by (simp add: cap_refs_respects_device_region_def cte_wp_at_caps_of_state
          cap_range_respects_device_region_def)
  qed
  ultimately show ?thesis using woken_invs m
    unfolding monitor_at_work_def invs_def valid_state_def cur_tcb_def by simp
qed

lemma monitor_at_work_sched: "valid_list (monitor_at_work c)" "valid_sched (monitor_at_work c)"
proof -
  show "valid_list (monitor_at_work c)" by (simp add: valid_list_2_def)
  have i: "kheap agent_at_work idle_thread_ptr = Some (TCB init_idle_tcb)"
    by (rule old_object) (simp add: init_kheap_defs ptr_defs kernel_elf_base_num)
  then have "idle_thread_ptr \<notin> {monitor_thread, agent_thread, endpoint}"
    by (auto simp: init_idle_tcb_def monitor_tcb_def agent_tcb_def default_tcb_def)
  then show "valid_sched (monitor_at_work c)"
    by (auto simp: valid_sched_def valid_queues_2_def ct_not_in_q_def valid_sched_action_def
      weak_valid_sched_action_def ct_in_cur_domain_2_def not_queued_def is_activatable_def valid_blocked_def
      valid_idle_etcb_def etcb_at'_def is_etcb_at'_def etcbs_of'_def pred_tcb_at_def obj_at_def st_tcb_at_kh_def obj_at_kh_def
      init_idle_tcb_def etcb_of_def agent_tcb_def monitor_running_def monitor_tcb_def default_tcb_def
      default_domain_def default_priority_def in_cur_domain_def minBound_word i
      dest!: init_kheap_TCB elim!: heap_cases objects_cases split: option.splits kernel_object.splits if_split_asm)
qed

subsection \<open>The conditions of the theorems hold in it\<close>

lemma new_objects_cases:
  assumes "kheap (monitor_at_work c) p = Some ko"
  shows "p = endpoint \<and> ko = kernel_object.Endpoint IdleEP \<or> p = monitor_thread \<and> ko = TCB monitor_running
    \<or> p \<noteq> monitor_thread \<and> kheap agent_at_work p = Some ko"
  using assms by (auto split: if_split_asm)

theorem monitor_at_work_set_apart: "set_apart example (monitor_at_work c)"
proof -
  note st = agent_at_work_set_apart[unfolded set_apart_def]
  have "no_grant (monitor_at_work c)"
    using st unfolding no_grant_def
    by (auto simp: monitor_running_def dest!: new_objects_cases)
  moreover have "channels_apart example (monitor_at_work c)"
  proof -
    have "ep_at p agent_at_work \<or> ntfn_at p agent_at_work" if "ep_at p (monitor_at_work c) \<or> ntfn_at p (monitor_at_work c)" for p
      using that by (auto simp: obj_at_def is_ep is_ntfn split: if_split_asm)
    moreover have "\<exists>tcb. kheap agent_at_work t = Some (TCB tcb)" if "kheap (monitor_at_work c) t = Some (TCB tcb)" for t tcb
      using that by (auto split: if_split_asm)
    ultimately show ?thesis using st unfolding channels_apart_def by blast
  qed
  moreover have "own_caps example (monitor_at_work c)" using st unfolding own_caps_def by simp
  moreover have "own_derived example (monitor_at_work c)" by (simp add: own_derived_def)
  moreover have "own_tables example (monitor_at_work c)"
    using st unfolding own_tables_def by (auto split: if_split_asm)
  ultimately show ?thesis by (simp add: set_apart_def)
qed

lemma monitor_runs: "ct_running (monitor_at_work c)"
  by (simp add: ct_in_state_def pred_tcb_at_def obj_at_def monitor_running_def)

theorem monitor_at_work_may_run: "may_run example {Agent} (monitor_at_work c)"
proof -
  have "state_keeps_rules example (monitor_at_work c)"
    by (rule set_apart_keeps_rules[OF monitor_at_work_invs monitor_at_work_set_apart])
  moreover have "irq_map_wellformed example (monitor_at_work c)"
    using may_run_witness unfolding may_run_def by (simp add: irq_map_wellformed_aux_def)
  moreover have "valid_cur_hyp (monitor_at_work c)"
    by (simp add: valid_cur_hyp_def valid_cur_vcpu_def active_cur_vcpu_of_def init_arch_state_def
          pred_tcb_at_def obj_at_def monitor_running_def monitor_tcb_def default_tcb_def default_arch_tcb_def)
  moreover have "domain_sep_inv True (monitor_at_work c) (monitor_at_work c)"
    by (auto simp: domain_sep_inv_def cte_wp_at_caps_of_state cap_defs dest!: every_cap)
  ultimately show ?thesis
    using monitor_at_work_invs monitor_at_work_sched monitor_runs
    by (simp add: may_run_def schact_is_rct_def tcb_domain_map_wellformed_aux_def)
qed

lemma same_channels: "channels example {Agent} agent_at_work \<subseteq> channels example {Agent} (monitor_at_work c)"
proof -
  have ts: "thread_st_auth (monitor_at_work c) p \<subseteq> thread_st_auth agent_at_work p" for p
    by (auto simp: thread_st_auth_def tcb_states_of_state_def get_tcb_def monitor_running_def
        split: option.splits kernel_object.splits if_split_asm)
  have ntfns: "thread_bound_ntfns (monitor_at_work c) = thread_bound_ntfns agent_at_work"
    by (rule ext) (simp add: thread_bound_ntfns_def get_tcb_def monitor_running_def split: option.splits)
  have hyp: "state_hyp_refs_of (monitor_at_work c) = state_hyp_refs_of agent_at_work"
    by (rule ext) (simp add: state_hyp_refs_of_def monitor_running_def)
  have vrefs: "state_vrefs (monitor_at_work c) = state_vrefs agent_at_work"
  proof -
    have a: "aobjs_of (monitor_at_work c) = aobjs_of agent_at_work" by (rule ext) (simp add: opt_map_def)
    have pools: "(asid_pools_of agent_at_work)(endpoint := None, monitor_thread := None) = asid_pools_of agent_at_work"
      and tables: "(pts_of agent_at_work)(endpoint := None, monitor_thread := None) = pts_of agent_at_work"
      by (rule ext, simp add: opt_map_def)+
    have "vs_lookup_table bot asid vref (monitor_at_work c) = vs_lookup_table bot asid vref agent_at_work" for bot asid vref
      unfolding vs_lookup_table_def pool_for_asid_def by (simp add: obind_def pools tables split: option.splits)
    then show ?thesis unfolding state_vrefs_def a by simp
  qed
  have "state_objs_to_policy (monitor_at_work c) \<subseteq> state_objs_to_policy agent_at_work"
  proof
    fix x assume "x \<in> state_objs_to_policy (monitor_at_work c)"
    then show "x \<in> state_objs_to_policy agent_at_work"
      unfolding state_objs_to_policy_def ntfns hyp vrefs same_caps working_simps
      by (cases x, simp, elim state_bits_to_policy.cases)
         (use ts in \<open>auto intro: state_bits_to_policy.intros\<close>)
  qed
  moreover have "state_asids_to_policy example (monitor_at_work c) = state_asids_to_policy example agent_at_work"
    unfolding state_asids_to_policy_arch_def vrefs same_caps by simp
  moreover have "state_irqs_to_policy example (monitor_at_work c) = state_irqs_to_policy example agent_at_work"
    by simp
  ultimately have "authority example (monitor_at_work c) \<subseteq> authority example agent_at_work"
    unfolding authority_def auth_graph_map_def by blast
  then show ?thesis unfolding channels_def by auto
qed

theorem monitor_at_work_on_plan:
  "on_plan example {Agent} example_use monitor_cnode 4 monitor_thread (monitor_at_work c)"
  by (rule view_on_plan[OF on_plan_witness agent_at_work_invs same_view same_channels])

lemma monitor_at_work_home: "own_mappings example Monitor (monitor_at_work c)"
proof -
  have "own_root example Monitor (tcb_vtable monitor_tcb)" "no_vcpu monitor_tcb"
    by (simp_all add: own_root_def no_vcpu_def monitor_tcb_def default_tcb_def default_arch_tcb_def)
  then show ?thesis using example_home unfolding own_mappings_def
    by (auto simp: monitor_running_def split: if_split_asm)
qed

subsection \<open>Its registers and message buffer hold the call\<close>

text \<open>The registers that the monitor's program has when it enters the kernel for the call \<open>c\<close>.\<close>

definition call_context :: "kernel_call \<Rightarrow> user_context" where
  "call_context c = UserContext undefined
     (\<lambda>r. case map_of (zip (cap_register # msg_info_register # msg_registers)
        (entry_registers (call_entry c monitor_buffer))) r of Some v \<Rightarrow> v | None \<Rightarrow> 0)"

lemma registers_apart: "distinct (cap_register # msg_info_register # msg_registers)"
  by (simp add: cap_register_def capRegister_def msg_info_register_def msgInfoRegister_def msg_registers_def
      msgRegisters_def upto_enum_def fromEnum_def toEnum_def enum_register)

lemma context_registers:
  "map (user_regs (call_context c)) (cap_register # msg_info_register # msg_registers)
     = entry_registers (call_entry c monitor_buffer)"
proof -
  have "length (entry_registers (call_entry c monitor_buffer)) = 6"
    using call_entry_passes_on[of c monitor_buffer] by (simp add: passes_on_def)
  then have "length (cap_register # msg_info_register # msg_registers) = length (entry_registers (call_entry c monitor_buffer))"
    by (simp add: four_registers)
  from map_of_zip_nth[OF this registers_apart] this show ?thesis
    by (intro nth_equalityI) (simp_all add: call_context_def del: list.map)
qed

lemma buffer_found:
  assumes "(b, s') \<in> fst (lookup_ipc_buffer False monitor_thread s)"
    and "kheap s monitor_thread = Some (TCB tcb)" "tcb_ipc_buffer tcb = 0" "tcb_ipcframe tcb = buffer_cap"
  shows "b = Some monitor_buffer"
  using assms
  by (auto simp: lookup_ipc_buffer_def in_monad thread_get_def gets_the_def get_tcb_def get_cap_def get_object_def
      buffer_cap_def tcb_cnode_map_def vm_read_write_def)

lemma syscall_of_call:
  "\<exists>number. call_event c = SyscallEvent number \<and> syscall_number number = call_number c"
  by (cases c) auto

theorem example_delivered:
  assumes "(r, s) \<in> fst (save_registers (call_context c) monitor_thread (monitor_at_work c))"
  shows "delivered (call_entry c monitor_buffer) monitor_buffer (call_event c) s"
proof -
  from registers_saved[OF assms] have s: "s = (monitor_at_work c)\<lparr>kheap := (kheap (monitor_at_work c))
      (monitor_thread \<mapsto> TCB (monitor_running\<lparr>tcb_arch := arch_tcb_context_set (call_context c) (tcb_arch monitor_running)\<rparr>))\<rparr>"
    by auto
  have regs: "register_of s = user_regs (call_context c)"
    by (simp add: s register_of_def get_tcb_def arch_tcb_get_registers_def arch_tcb_context_set_def)
  have "b = monitor_buffer" if "(Some b, s) \<in> fst (lookup_ipc_buffer False (cur_thread s) s)" for b
  proof -
    have "cur_thread s = monitor_thread" by (simp add: s)
    from buffer_found[OF that[unfolded this]] show ?thesis
      by (simp add: s monitor_running_def monitor_tcb_def default_tcb_def)
  qed
  moreover have "buffer_word s monitor_buffer n = nth_word (entry_memory (call_entry c monitor_buffer)) monitor_buffer n" for n
    by (simp add: s buffer_word_def word_at_def nth_word_def word_in_def word_size_def call_entry_def split: prod.splits)
  moreover have "entry_number (call_entry c monitor_buffer) = call_number c"
    by (simp add: call_entry_def split: prod.splits)
  ultimately show ?thesis unfolding delivered_def regs context_registers using syscall_of_call by auto
qed

text \<open>
  The main result of this theory. The first line says that the monitor's program is about to enter
  the kernel for the call \<open>c\<close>, and that this is a state from which the runs of
  \<open>library_run_keeps_plan\<close> may start or go on. The others are the conditions on the monitor's turn.
\<close>

theorem monitor_call_witness:
  assumes call: "listed example_use c"
  defines "s \<equiv> monitor_at_work c"
  shows "may_go_on example {Agent} ((call_context c, s), KernelMode, Some (call_event c))
     \<and> on_plan example {Agent} example_use monitor_cnode 4 monitor_thread s
     \<and> own_mappings example (pasObjectAbs example monitor_thread) s"
    and "ct_running s \<and> cur_thread s = monitor_thread"
    and "\<exists>s1. ((), s1) \<in> fst (save_registers (call_context c) (cur_thread s) s)"
    and "(r, s1) \<in> fst (save_registers (call_context c) (cur_thread s) s) \<Longrightarrow>
      no_vcpu_active (arch_state s1) \<and> passes_on c monitor_buffer (call_entry c monitor_buffer)
      \<and> delivered (call_entry c monitor_buffer) monitor_buffer (call_event c) s1 \<and> carries c s1
      \<and> follows_plan example {Agent} (channels example {Agent} s1) example_use monitor_cnode 4 s1 \<and> alone example s1
      \<and> may_do example {Agent} (channels example {Agent} s1) (call_event c) s1"
proof -
  have ok: "may_run example {Agent} s" and plan: "on_plan example {Agent} example_use monitor_cnode 4 monitor_thread s"
    and run: "ct_running s" and ct: "cur_thread s = monitor_thread"
    unfolding s_def by (rule monitor_at_work_may_run monitor_at_work_on_plan monitor_runs working_simps)+
  show "may_go_on example {Agent} ((call_context c, s), KernelMode, Some (call_event c))
     \<and> on_plan example {Agent} example_use monitor_cnode 4 monitor_thread s
     \<and> own_mappings example (pasObjectAbs example monitor_thread) s"
    using ok plan run monitor_at_work_home by (simp add: s_def)
  show "ct_running s \<and> cur_thread s = monitor_thread" using run ct ..
  show "\<exists>s1. ((), s1) \<in> fst (save_registers (call_context c) (cur_thread s) s)"
    by (simp add: s_def thread_set_def set_object_def get_object_def in_monad gets_the_def get_tcb_def a_type_def)
  assume s1: "(r, s1) \<in> fst (save_registers (call_context c) (cur_thread s) s)"
  have "arch_state s1 = arch_state s" using registers_saved[OF s1] by auto
  then have vcpu: "no_vcpu_active (arch_state s1)" by (simp add: s_def no_vcpu_active_def init_arch_state_def)
  have there: "delivered (call_entry c monitor_buffer) monitor_buffer (call_event c) s1"
    by (rule example_delivered) (use s1 ct in \<open>simp add: s_def\<close>)
  note carried = passed_on_call_carries(2)[OF call_entry_passes_on there]
  have saved: "may_run example {Agent} s1" "cur_thread s1 = cur_thread s" "ct_running s1"
    using saved_may_run[OF ok _ s1, of Agent] run by simp_all
  have "on_plan example {Agent} example_use monitor_cnode 4 monitor_thread s1"
    by (rule saved_on_plan[OF plan ok _ s1, of Agent]) simp
  then have follows: "follows_plan example {Agent} (channels example {Agent} s1) example_use monitor_cnode 4 s1"
      and alone: "alone example s1"
    using saved(2) ct unfolding on_plan_def alone_def one_thread_def by metis+
  have "may_do example {Agent} (channels example {Agent} s1) (call_event c) s1"
    by (rule listed_call_allowed[OF _ saved(1,3) alone follows call carried]) simp
  then show "no_vcpu_active (arch_state s1) \<and> passes_on c monitor_buffer (call_entry c monitor_buffer)
      \<and> delivered (call_entry c monitor_buffer) monitor_buffer (call_event c) s1 \<and> carries c s1
      \<and> follows_plan example {Agent} (channels example {Agent} s1) example_use monitor_cnode 4 s1 \<and> alone example s1
      \<and> may_do example {Agent} (channels example {Agent} s1) (call_event c) s1"
    using vcpu there carried follows alone call_entry_passes_on by blast
qed

text \<open>The list for the example's slots has calls of every kind.\<close>

lemma example_calls:
  "listed example_use (Suspend 3)" "listed example_use (Resume 3)" "listed example_use (SetPriority 1 1 p)"
  "listed example_use (ReadRegisters 3 0 n)" "listed example_use (Mint 2 5 64 2 6 64 2 7)"
  "listed example_use (Copy 4 1 2 2 5 64 2)" "listed example_use (Revoke 2 5 64)" "listed example_use (Delete 4 1 2)"
  "listed example_use (Map 8 9 v R a)" "listed example_use (Unmap 8)" "listed example_use (Signal 7)"
  "listed example_use Yield" "listed example_use (Recv 0)" "listed example_use (ReplyRecv 0 info)"
  by (simp_all add: example_use_def own_thread_def own_cnode_def grant_right_def for_grants_def)

end

section \<open>A call and its result\<close>

text \<open>
  The conditions above are about what the monitor asks for. This section follows one call to its
  end: the monitor suspends the agent, with the capability to the agent's thread in slot 3. In
  l4v's model the kernel carries it out, and afterwards the agent is stopped and the monitor goes
  on.
\<close>

context Arch begin

text \<open>What each part of the call needs and keeps, with the states of the two threads.\<close>

definition turn :: "thread_state \<Rightarrow> thread_state \<Rightarrow> det_state \<Rightarrow> bool" where
  "turn m a s \<longleftrightarrow> cur_thread s = monitor_thread \<and> scheduler_action s = resume_cur_thread
     \<and> (\<exists>tcb. kheap s monitor_thread = Some (TCB tcb) \<and> tcb_state tcb = m \<and> tcb_ipc_buffer tcb = 0
          \<and> tcb_ipcframe tcb = buffer_cap)
     \<and> (\<exists>tcb. kheap s agent_thread = Some (TCB tcb) \<and> tcb_state tcb = a)"

lemma can_bindE:
  assumes "\<And>x. \<lbrace>B x\<rbrace> g x \<exists>\<lbrace>C\<rbrace>" "\<lbrace>A\<rbrace> f \<exists>\<lbrace>\<lambda>r s. \<exists>x. r = Inr x \<and> B x s\<rbrace>"
  shows "\<lbrace>A\<rbrace> f >>=E g \<exists>\<lbrace>C\<rbrace>"
  unfolding bindE_def
  by (rule exs_valid_bind[OF _ assms(2)]) (use assms(1) in \<open>auto simp: exs_valid_def lift_def split: sum.splits\<close>)

lemma can_liftE: "\<lbrace>A\<rbrace> f \<exists>\<lbrace>\<lambda>r. B (Inr r)\<rbrace> \<Longrightarrow> \<lbrace>A\<rbrace> liftE f \<exists>\<lbrace>B\<rbrace>"
  unfolding liftE_def by (rule exs_valid_bind[OF exs_valid_return])

lemma can_iff: "\<lbrace>P\<rbrace> f \<exists>\<lbrace>Q\<rbrace> \<longleftrightarrow> (\<forall>s. P s \<longrightarrow> (\<exists>r s'. (r, s') \<in> fst (f s) \<and> Q r s'))"
  unfolding exs_valid_def by (simp add: Bex_def split_paired_Ex)

lemma exactly:
  assumes "\<lbrace>\<lambda>s. s = st\<rbrace> f \<exists>\<lbrace>\<lambda>_ _. True\<rbrace>" "\<lbrace>\<lambda>s. s = st\<rbrace> f \<lbrace>Q\<rbrace>"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> f \<exists>\<lbrace>Q\<rbrace>"
  using assms unfolding exs_valid_def valid_def by fastforce

lemma can_set_state:
  "\<lbrace>turn m a\<rbrace> set_thread_state agent_thread a' \<exists>\<lbrace>\<lambda>_. turn m a'\<rbrace>"
  "runnable m' \<Longrightarrow> \<lbrace>turn m a\<rbrace> set_thread_state monitor_thread m' \<exists>\<lbrace>\<lambda>_. turn m' a\<rbrace>"
  unfolding can_iff set_thread_state_def set_thread_state_act_def get_thread_state_def set_object_def get_object_def
    thread_get_def
  by (clarsimp simp: turn_def in_monad gets_the_def get_tcb_def a_type_def)+

lemma can_use_registers:
  assumes "\<And>uc. fst (f uc) \<noteq> {}" "t \<in> {monitor_thread, agent_thread}"
  shows "\<lbrace>turn m a\<rbrace> as_user t f \<exists>\<lbrace>\<lambda>_. turn m a\<rbrace>"
proof -
  have "\<exists>v s'. (v, s') \<in> fst (as_user t f s) \<and> turn m a s'" if s: "turn m a s" for s
  proof -
    from s assms(2) obtain tcb where tcb: "kheap s t = Some (TCB tcb)" unfolding turn_def by auto
    from assms(1) obtain v uc where "(v, uc) \<in> fst (f (arch_tcb_context_get (tcb_arch tcb)))" by fastforce
    then have "(v, s\<lparr>kheap := (kheap s)(t \<mapsto> TCB (tcb\<lparr>tcb_arch := arch_tcb_context_set uc (tcb_arch tcb)\<rparr>))\<rparr>)
        \<in> fst (as_user t f s)"
      using tcb by (auto simp: as_user_def in_monad gets_the_def get_tcb_def select_f_def set_object_def
          get_object_def a_type_def)
    moreover have "turn m a (s\<lparr>kheap := (kheap s)(t \<mapsto> TCB (tcb\<lparr>tcb_arch := arch_tcb_context_set uc (tcb_arch tcb)\<rparr>))\<rparr>)"
      using s tcb unfolding turn_def by auto
    ultimately show ?thesis by blast
  qed
  then show ?thesis unfolding exs_valid_def by blast
qed

lemma can_schedule:
  "t \<in> {monitor_thread, agent_thread} \<Longrightarrow> \<lbrace>turn m a\<rbrace> tcb_sched_action f t \<exists>\<lbrace>\<lambda>_. turn m a\<rbrace>"
  unfolding can_iff tcb_sched_action_def thread_get_def get_tcb_queue_def set_tcb_queue_def
  by (auto simp: turn_def in_monad gets_the_def get_tcb_def)

lemma can_read_state:
  "\<lbrace>turn m a\<rbrace> get_thread_state monitor_thread \<exists>\<lbrace>\<lambda>r s. r = m \<and> turn m a s\<rbrace>"
  "\<lbrace>turn m a\<rbrace> get_thread_state agent_thread \<exists>\<lbrace>\<lambda>r s. r = a \<and> turn m a s\<rbrace>"
  unfolding can_iff get_thread_state_def thread_get_def
  by (clarsimp simp: turn_def in_monad gets_the_def get_tcb_def)+

lemma can_suspend: "\<lbrace>turn m Running\<rbrace> suspend agent_thread \<exists>\<lbrace>\<lambda>_. turn m Inactive\<rbrace>"
proof -
  have cancel: "\<lbrace>turn m Running\<rbrace> cancel_ipc agent_thread \<exists>\<lbrace>\<lambda>_. turn m Running\<rbrace>"
    unfolding cancel_ipc_def
    by (rule exs_valid_bind[OF _ can_read_state(2)], rule exs_valid_assume_pre, clarsimp, wp)
  have pc: "\<lbrace>turn m Running\<rbrace> update_restart_pc agent_thread \<exists>\<lbrace>\<lambda>_. turn m Running\<rbrace>"
    unfolding update_restart_pc_def
    by (rule can_use_registers) (auto simp: getRegister_def setRegister_def in_monad bind_def gets_def get_def return_def modify_def put_def)
  show ?thesis
    unfolding suspend_def
    apply (rule exs_valid_bind[OF _ cancel], simp only: K_bind_def)
    apply (rule exs_valid_bind[OF _ can_read_state(2)])
    apply (rule exs_valid_assume_pre, simp)
    apply (rule exs_valid_bind[OF _ pc], (simp only: K_bind_def)?)
    apply (rule exs_valid_bind[OF can_set_state(1) can_schedule])
    apply simp
    done
qed

lemma can_find_buffer:
  "\<lbrace>turn m a\<rbrace> lookup_ipc_buffer w monitor_thread \<exists>\<lbrace>\<lambda>r s. r = Some monitor_buffer \<and> turn m a s\<rbrace>"
  unfolding can_iff lookup_ipc_buffer_def thread_get_def get_cap_def get_object_def
  by (clarsimp simp: turn_def in_monad gets_the_def get_tcb_def tcb_cnode_map_def buffer_cap_def)

lemma can_reply: "\<lbrace>turn m a\<rbrace> reply_from_kernel monitor_thread (0, []) \<exists>\<lbrace>\<lambda>_. turn m a\<rbrace>"
proof -
  have reg: "fst (setRegister r v uc) \<noteq> {}" for r v uc by (simp add: setRegister_def modify_def get_def put_def bind_def)
  have mrs: "\<lbrace>turn m a\<rbrace> set_mrs monitor_thread (Some b) [] \<exists>\<lbrace>\<lambda>_. turn m a\<rbrace>" for b
    unfolding can_iff set_mrs_def set_object_def get_object_def zipWithM_x_def zipWith_def sequence_x_def
    by (clarsimp simp: turn_def in_monad gets_the_def get_tcb_def a_type_def)
  show ?thesis
    unfolding reply_from_kernel_def set_message_info_def
    apply simp
    apply (rule exs_valid_bind[OF _ can_find_buffer])
    apply (rule exs_valid_assume_pre, clarsimp)
    apply (rule exs_valid_bind[OF _ can_use_registers[OF reg]])
     apply (rule exs_valid_bind[OF can_use_registers[OF reg] mrs])
     apply simp
    apply simp
    done
qed

lemma can_load:
  assumes "is_aligned buf 3"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> load_word_offs buf n \<exists>\<lbrace>\<lambda>_ s. s = st\<rbrace>"
proof -
  have "is_aligned (of_nat (n * 8) :: machine_word) 3" using is_aligned_mult_triv2[of "of_nat n :: machine_word" 3] by simp
  with assms have "is_aligned (buf + of_nat (n * word_size)) 3" by (simp add: word_size_def is_aligned_add)
  then have "(buf + of_nat (n * word_size)) && mask 3 = 0" by (simp add: is_aligned_mask)
  then show ?thesis
    unfolding load_word_offs_def do_machine_op_def loadWord_def
    by (auto simp: exs_valid_def in_monad select_f_def bind_def gets_def get_def assert_def return_def modify_def put_def)
qed

lemma can_load_all:
  assumes "is_aligned buf 3"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> mapM (load_word_offs buf) ns \<exists>\<lbrace>\<lambda>_ s. s = st\<rbrace>"
proof (induct ns)
  case Nil show ?case by (simp add: mapM_Nil, wp)
next
  case (Cons n ns)
  show ?case unfolding mapM_Cons
    by (rule exs_valid_bind[OF _ can_load[OF assms]], rule exs_valid_bind[OF _ Cons], wp)
qed

text \<open>The kernel finds the capability in the slot that the call names.\<close>

lemma can_look_up:
  assumes "tcb_at (cur_thread st) st" "p < 2 ^ bits" "0 < bits" "bits < 64"
    and "caps_of_state st (cur_thread st, tcb_cnode_index 0) = Some (own_cspace cn bits)"
    and "caps_of_state st (cn, place bits p) = Some cap"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> lookup_cap_and_slot (cur_thread st) (to_bl p) \<exists>\<lbrace>\<lambda>r s. r = Inr (cap, (cn, place bits p)) \<and> s = st\<rbrace>"
proof -
  let ?g = "replicate (64 - bits) False"
  obtain tcb where tcb: "get_tcb (cur_thread st) st = Some tcb" "tcb_ctable tcb = own_cspace cn bits"
    using table_of_thread[OF assms(5,1)] by blast
  have g: "take (64 - bits) (to_bl p) = ?g" by (rule address_split[OF assms(2,4)])
  then have le: "?g \<le> to_bl p" by (metis take_is_prefix less_eq_list_def)
  have one: "resolve_address_bits (own_cspace cn bits, to_bl p) = returnOk ((cn, place bits p), [])"
    unfolding resolve_address_bits_def own_cspace_def
    by (subst resolve_address_bits'.simps) (use assms(3,4) le in \<open>simp add: whenE_def place_def\<close>)
  obtain v where v: "(cap, st) \<in> fst (get_cap (cn, place bits p) st)"
    using assms(6) by (auto simp: caps_of_state_def split: if_split_asm)
  show ?thesis
    unfolding lookup_cap_and_slot_def lookup_slot_for_thread_def exs_valid_def
    using v by (auto simp: in_monad tcb one intro!: bexI[rotated])
qed

lemma given: "(x = v \<Longrightarrow> \<lbrace>P\<rbrace> f \<exists>\<lbrace>Q\<rbrace>) \<Longrightarrow> \<lbrace>\<lambda>s. x = v \<and> P s\<rbrace> f \<exists>\<lbrace>Q\<rbrace>"
  by (auto simp: exs_valid_def)

lemma can_lift_given:
  "\<lbrace>P\<rbrace> f \<exists>\<lbrace>\<lambda>r s. r = v \<and> P s\<rbrace> \<Longrightarrow> \<lbrace>P\<rbrace> liftE f \<exists>\<lbrace>\<lambda>r s. \<exists>x. r = Inr x \<and> x = v \<and> P s\<rbrace>"
  by (rule can_liftE, erule exs_valid_chain) auto

lemma not_handled: "(Inr v, s') \<in> fst (f s) \<Longrightarrow> (Inr v, s') \<in> fst ((f <handle2> h) s)"
  unfolding handleE'_def in_bind by (intro exI conjI, assumption, simp add: return_def)

lemma can_syscall:
  assumes "\<lbrace>P\<rbrace> look \<exists>\<lbrace>\<lambda>r s. r = Inr x \<and> P s\<rbrace>" "\<lbrace>P\<rbrace> settle x \<exists>\<lbrace>\<lambda>r s. r = Inr i \<and> P s\<rbrace>"
    and "\<lbrace>P\<rbrace> act i \<exists>\<lbrace>Q\<rbrace>"
  shows "\<lbrace>P\<rbrace> syscall look h settle h' act \<exists>\<lbrace>Q\<rbrace>"
  unfolding syscall_def fun_app_def without_preemption_def
  apply (rule can_bindE[where B="\<lambda>r s. r = Inr x \<and> P s"])
   apply (rule given, simp only: sum.case)
   apply (rule can_bindE[where B="\<lambda>r s. r = Inr i \<and> P s"])
    apply (rule given, simp only: sum.case, rule assms(3))
   apply (rule can_lift_given, rule assms(2))
  apply (rule can_lift_given, rule assms(1))
  done

lemma suspend_message:
  "mi_label (data_to_message_info (message_word 11 [] [])) = 11"
  "unat (mi_extra_caps (data_to_message_info (message_word 11 [] []))) = 0"
  "unat (mi_length (data_to_message_info (message_word 11 [] []))) = 0"
  using word_about_message[of "Suspend 3" 3 11 "[]" "[]"] by simp_all

lemma can_handle_suspend:
  assumes st: "turn Running Running st" "carries (Suspend 3) st"
    and slots: "caps_of_state st (monitor_thread, tcb_cnode_index 0) = Some (own_cspace monitor_cnode 4)"
      "caps_of_state st (monitor_cnode, place 4 3) = Some (ThreadCap agent_thread)"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event (SyscallEvent SysCall) \<exists>\<lbrace>\<lambda>r s. r = Inr () \<and> turn Running Inactive s\<rbrace>"
proof -
  let ?info = "data_to_message_info (message_word 11 [] [])"
  have cur: "cur_thread st = monitor_thread" using st(1) by (simp add: turn_def)
  have regs: "register_of st cap_register = 3" "register_of st msg_info_register = message_word 11 [] []"
    using st(2) by (simp_all add: carries_def)
  have tcb: "tcb_at (cur_thread st) st" using st(1) by (auto simp: turn_def obj_at_def is_tcb)
  have read: "\<lbrace>\<lambda>s. s = st\<rbrace> as_user monitor_thread (getRegister r) \<exists>\<lbrace>\<lambda>v s. s = st \<and> v = register_of st r\<rbrace>" for r
  proof (rule exactly)
    show "\<lbrace>\<lambda>s. s = st\<rbrace> as_user monitor_thread (getRegister r) \<exists>\<lbrace>\<lambda>_ _. True\<rbrace>"
      by (rule exs_valid_chain[OF can_use_registers[where m=Running and a=Running]])
         (use st(1) in \<open>auto simp: getRegister_def gets_def get_def bind_def return_def\<close>)
    show "\<lbrace>\<lambda>s. s = st\<rbrace> as_user monitor_thread (getRegister r) \<lbrace>\<lambda>v s. s = st \<and> v = register_of st r\<rbrace>"
      using registers_read[of st r] by (simp add: cur)
  qed
  have info: "\<lbrace>\<lambda>s. s = st\<rbrace> get_message_info monitor_thread \<exists>\<lbrace>\<lambda>i s. i = ?info \<and> s = st\<rbrace>"
    unfolding get_message_info_def fun_app_def
    by (rule exs_valid_bind[OF _ read], rule exs_valid_weaken_pre, wp, simp add: regs)
  have address: "\<lbrace>\<lambda>s. s = st\<rbrace> liftM data_to_cptr $ as_user monitor_thread $ getRegister cap_register
      \<exists>\<lbrace>\<lambda>p s. p = to_bl (3 :: machine_word) \<and> s = st\<rbrace>"
    unfolding liftM_def fun_app_def
    by (rule exs_valid_bind[OF _ read], rule exs_valid_weaken_pre, wp, simp add: regs)
  have cap: "\<lbrace>\<lambda>s. s = st\<rbrace> lookup_cap_and_slot monitor_thread (to_bl (3 :: machine_word))
      \<exists>\<lbrace>\<lambda>r s. r = Inr (ThreadCap agent_thread, (monitor_cnode, place 4 3)) \<and> s = st\<rbrace>"
    using can_look_up[OF tcb _ _ _ _ slots(2)] slots(1) by (simp add: cur)
  have buffer: "\<lbrace>\<lambda>s. s = st\<rbrace> lookup_ipc_buffer False monitor_thread \<exists>\<lbrace>\<lambda>r s. s = st \<and> r = Some monitor_buffer\<rbrace>"
    using st(1) unfolding lookup_ipc_buffer_def thread_get_def get_cap_def get_object_def
    by (auto simp: exs_valid_def in_monad turn_def get_tcb_def gets_the_def tcb_cnode_map_def buffer_cap_def Bex_def)
  have mrs: "\<lbrace>\<lambda>s. s = st\<rbrace> get_mrs monitor_thread (Some monitor_buffer) ?info \<exists>\<lbrace>\<lambda>_ s. s = st\<rbrace>"
  proof -
    have a: "is_aligned monitor_buffer 3" by (rule is_aligned_weaken[OF aligned_places(13)]) simp
    show ?thesis unfolding get_mrs_def
      apply (rule exs_valid_bind[where B="\<lambda>_ s. s = st"])
       apply (simp only: option.case fun_app_def return_bind)
       apply (rule exs_valid_bind[OF _ can_load_all[OF a]], wp)
      using st(1) apply (auto simp: exs_valid_def thread_get_def in_monad gets_the_def turn_def get_tcb_def Bex_def)
      done
  qed
  have found: "\<lbrace>\<lambda>s. s = st\<rbrace> look_up monitor_thread ?info (to_bl (3 :: machine_word))
      \<exists>\<lbrace>\<lambda>r s. r = Inr ((monitor_cnode, place 4 3), ThreadCap agent_thread, [], Some monitor_buffer) \<and> s = st\<rbrace>"
    using cap buffer unfolding look_up_def lookup_extra_caps_def cap_fault_on_failure_def
    by (auto intro!: not_handled simp: exs_valid_def in_monad suspend_message mapM_Nil mapME_Nil liftM_def Bex_def split: sum.splits)
  have asked: "\<lbrace>\<lambda>s. s = st\<rbrace> decode monitor_thread ?info (to_bl (3 :: machine_word))
      ((monitor_cnode, place 4 3), ThreadCap agent_thread, [], Some monitor_buffer)
      \<exists>\<lbrace>\<lambda>r s. r = Inr (InvokeTCB (tcb_invocation.Suspend agent_thread)) \<and> s = st\<rbrace>"
    using mrs unfolding decode_def
    by (auto simp: exs_valid_def in_monad suspend_message decode_invocation_def decode_tcb_invocation_def Agentic_Monitor_Calls.kinds liftME_def Bex_def)
  have rest: "\<lbrace>turn Running Running\<rbrace> doE
      without_preemption $ set_thread_state monitor_thread Restart;
      reply \<leftarrow> perform_invocation True True (InvokeTCB (tcb_invocation.Suspend agent_thread));
      without_preemption $ do
        state \<leftarrow> get_thread_state monitor_thread;
        case state of Restart \<Rightarrow> do
            when True $ reply_from_kernel monitor_thread (0, reply);
            set_thread_state monitor_thread Running
          od
        | _ \<Rightarrow> return ()
      od
    odE \<exists>\<lbrace>\<lambda>r s. r = Inr () \<and> turn Running Inactive s\<rbrace>"
    apply (simp only: fun_app_def without_preemption_def)
    apply (rule can_bindE[where B="\<lambda>_. turn Restart Running"], simp only: K_bind_def)
     apply (rule can_bindE[where B="\<lambda>r s. r = [] \<and> turn Restart Inactive s"])
      apply (rule given, hypsubst)
      apply (rule can_liftE)
      apply (rule exs_valid_bind[OF _ can_read_state(1)])
      apply (rule given, hypsubst, simp only: thread_state.case when_def simp_thms if_True)
      apply (rule exs_valid_bind[OF _ can_reply])
      apply (rule exs_valid_chain[OF can_set_state(2)]; simp)
     apply (simp only: perform_invocation.simps invoke_tcb.simps)
     apply (rule can_liftE, rule exs_valid_bind[OF _ can_suspend], (simp only: K_bind_def)?)
     apply (rule exs_valid_weaken_pre, rule exs_valid_return, simp)
    apply (rule can_liftE, rule exs_valid_chain[OF can_set_state(2)]; simp)
    done
  have start: "\<lbrace>\<lambda>s. s = st\<rbrace> gets cur_thread \<exists>\<lbrace>\<lambda>t s. t = monitor_thread \<and> s = st\<rbrace>"
    by (rule exs_valid_weaken_pre, wp, simp add: cur)
  show ?thesis
    unfolding handle_event.simps syscall.case handle_call_def handle_invocation_alt fun_app_def without_preemption_def
    apply (rule can_bindE[OF _ can_lift_given[OF start]])
    apply (rule given, hypsubst)
    apply (rule can_bindE[OF _ can_lift_given[unfolded fun_app_def, OF info]])
    apply (rule given, hypsubst)
    apply (rule can_bindE[OF _ can_lift_given[unfolded fun_app_def, OF address[unfolded fun_app_def]]])
    apply (rule given, hypsubst)
    apply (rule can_syscall[where P="\<lambda>s. s = st"], rule found, rule asked)
    apply (rule exs_valid_weaken_pre[OF rest[unfolded fun_app_def without_preemption_def]])
    using st(1) apply simp
    done
qed

lemma call_can_end:
  assumes "\<lbrace>P\<rbrace> handle_event ev \<exists>\<lbrace>\<lambda>r s. r = Inr () \<and> turn Running a s\<rbrace>"
  shows "\<lbrace>P\<rbrace> call_kernel ev \<exists>\<lbrace>\<lambda>_. turn Running a\<rbrace>"
proof -
  have handled: "\<lbrace>P\<rbrace> handle_event ev <handle> h \<exists>\<lbrace>\<lambda>_. turn Running a\<rbrace>" for h
    using assms unfolding can_iff handleE_def by (blast intro: not_handled)
  have sched: "\<lbrace>turn Running a\<rbrace> schedule \<exists>\<lbrace>\<lambda>_. turn Running a\<rbrace>"
    unfolding schedule_def get_thread_state_def thread_get_def
    by (auto simp: exs_valid_def in_monad turn_def get_tcb_def gets_the_def Bex_def)
  have activate: "\<lbrace>turn Running a\<rbrace> activate_thread \<exists>\<lbrace>\<lambda>_. turn Running a\<rbrace>"
    unfolding activate_thread_def get_thread_state_def thread_get_def
    by (auto simp: exs_valid_def in_monad turn_def get_tcb_def gets_the_def Bex_def)
  show ?thesis unfolding call_kernel_def
    apply (rule exs_valid_bind[OF _ handled], (simp only: K_bind_def)?)
    apply (rule exs_valid_bind[OF _ sched], (simp only: K_bind_def)?)
    apply (rule activate)
    done
qed

text \<open>
  So a step of \<open>library_run_keeps_plan\<close> exists in which the monitor makes this call. It starts in
  a state that meets the conditions and ends with the agent stopped. l4v's kernel may have more
  than one result for a call. This says that one of them is as it should be, and not that all are.
\<close>

theorem suspend_step:
  defines "g \<equiv> ((call_context (Suspend 3), monitor_at_work (Suspend 3)), KernelMode, Some (SyscallEvent SysCall))"
  shows "\<exists>tc' s'. (g, ((tc', s'), UserMode, None)) \<in> library_step example example_use monitor_thread monitor_buffer
     \<and> cur_thread s' = monitor_thread \<and> ct_running s'
     \<and> st_tcb_at ((=) Running) agent_thread (snd (fst g)) \<and> st_tcb_at ((=) Inactive) agent_thread s'"
proof -
  let ?c = "Suspend 3" and ?s = "monitor_at_work (Suspend 3)"
  have listed: "listed example_use ?c" by (rule example_calls)
  note w = monitor_call_witness[OF listed]
  have ct: "cur_thread ?s = monitor_thread" by simp
  obtain s1 where s1: "((), s1) \<in> fst (save_registers (call_context ?c) (cur_thread ?s) ?s)" using w(3) by blast
  have entry: "no_vcpu_active (arch_state s1)" "delivered (call_entry ?c monitor_buffer) monitor_buffer (SyscallEvent SysCall) s1"
      "carries ?c s1"
    using w(4)[OF s1] by simp_all
  have turn: "turn Running Running s1"
    using registers_saved[OF s1]
    by (auto simp: turn_def monitor_running_def monitor_tcb_def default_tcb_def agent_tcb_def)
  have caps: "caps_of_state s1 = caps_of_state agent_at_work" using saved_view[OF s1] by (simp add: view_def)
  have "\<exists>r s'. (r, s') \<in> fst (call_kernel (SyscallEvent SysCall) s1) \<and> turn Running Inactive s'"
    using call_can_end[OF can_handle_suspend[OF turn entry(3)]]
    by (simp add: caps has_caps own_cspace_def monitor_table_def example_places monitor_slots exs_valid_def Bex_def)
  then obtain s' where s': "((), s') \<in> fst (call_kernel (SyscallEvent SysCall) s1)" "turn Running Inactive s'" by auto
  then obtain tcb where t: "kheap s' monitor_thread = Some (TCB tcb)" "tcb_state tcb = Running" "cur_thread s' = monitor_thread"
    unfolding turn_def by auto
  let ?tc = "arch_tcb_context_get (tcb_arch tcb)"
  have run: "ct_running s'" using t by (simp add: ct_in_state_def pred_tcb_at_def obj_at_def)
  have "(?tc, s') \<in> fst (kernel_entry (SyscallEvent SysCall) (call_context ?c) ?s)"
    unfolding kernel_entry_def
    by (simp add: in_monad thread_get_def gets_the_def get_tcb_def, rule exI[of _ s1])
       (use s1 s'(1) t in \<open>simp, intro exI[of _ s'], simp\<close>)
  then have "(g, ((?tc, s'), UserMode, None)) \<in> Step (ADT_A uop) ()" for uop
    using run by (auto simp: g_def ADT_A_def global_automaton_def kernel_call_A_def)
  moreover have "no_vcpu_active (arch_state s2)
      \<and> (\<exists>c entry. listed example_use c \<and> passes_on c monitor_buffer entry \<and> delivered entry monitor_buffer (SyscallEvent SysCall) s2)"
    if "(r, s2) \<in> fst (save_registers (call_context ?c) (cur_thread ?s) ?s)" for r s2
    using w(4)[OF that] listed by (intro conjI exI[of _ ?c] exI[of _ "call_entry ?c monitor_buffer"]) simp_all
  ultimately have "(g, ((?tc, s'), UserMode, None)) \<in> library_step example example_use monitor_thread monitor_buffer"
    unfolding library_step_def g_def by auto
  moreover have "st_tcb_at ((=) Running) agent_thread (snd (fst g))" "st_tcb_at ((=) Inactive) agent_thread s'"
    using s'(2) by (auto simp: g_def pred_tcb_at_def obj_at_def turn_def agent_tcb_def)
  ultimately show ?thesis using run t(3) by blast
qed

end

end
