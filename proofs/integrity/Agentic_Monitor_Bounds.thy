(*
 * What the monitor's calls leave alone: memory and capabilities, over whole runs. For issue 90.
 *)

theory Agentic_Monitor_Bounds
  imports Agentic_Monitor_Plan
begin

text \<open>
  \<open>run_memory_unchanged\<close> and \<open>run_capabilities_unchanged\<close> say what stays the same while untrusted
  parties run, and stop when the monitor gets the processor. This theory goes on through the
  monitor's turns. \<open>planned_run_memory_unchanged\<close> is about memory, and
  \<open>planned_run_capabilities_unchanged\<close> about capabilities. The monitor has to ask only for calls on
  the list, with slots that hold what start-up planned, as in \<open>planned_run_keeps_plan\<close>.
\<close>

section \<open>What the kernel leaves alone\<close>

text \<open>
  \<open>calm\<close> is about one address \<open>p\<close> and the party \<open>me\<close>, which will be the monitor's. It says that the
  memory at \<open>p\<close> holds \<open>m\<close>, that \<open>p\<close> is in no thread's message buffer, and that the page tables of
  \<open>me\<close> lead only to its own page tables. The kernel writes to memory only when it passes on a
  message, so its calls keep \<open>calm\<close>. Each part is about one object at a time (\<open>calm_object\<close>).
  \<open>calm\<close> also says that no thread of \<open>me\<close> has a virtual processor.
\<close>

definition buffer_in :: "cap \<Rightarrow> obj_ref \<Rightarrow> obj_ref set" where
  "buffer_in frame address = (case frame of
       ArchObjectCap (AARCH64_A.FrameCap q R sz False _) \<Rightarrow>
         if AllowWrite \<in> R then ptr_range (q + (address && mask (AARCH64.pageBitsForSize sz))) msg_align_bits else {}
     | _ \<Rightarrow> {})"

context Arch begin

lemma buffer_in_frame:
  "buffer_in (ArchObjectCap (FrameCap q R sz dev x)) a
     = (if \<not> dev \<and> AllowWrite \<in> R then ptr_range (q + (a && mask (pageBitsForSize sz))) msg_align_bits else {})"
  by (cases dev) (simp_all add: buffer_in_def)

end

definition message_buffer :: "tcb \<Rightarrow> obj_ref set" where
  "message_buffer tcb = buffer_in (tcb_ipcframe tcb) (tcb_ipc_buffer tcb)"

definition own_root :: "'a PAS \<Rightarrow> 'a \<Rightarrow> cap \<Rightarrow> bool" where
  "own_root aag me c \<longleftrightarrow> (\<forall>r k d. c = ArchObjectCap (AARCH64_A.PageTableCap r k d) \<longrightarrow> pasObjectAbs aag r = me)"

definition no_vcpu :: "tcb \<Rightarrow> bool" where
  "no_vcpu tcb \<longleftrightarrow> AARCH64_A.tcb_vcpu (tcb_arch tcb) = None"

lemma no_vcpu_simps [simp]:
  "no_vcpu (tcb\<lparr>tcb_ctable := c\<rparr>) = no_vcpu tcb" "no_vcpu (tcb\<lparr>tcb_vtable := c\<rparr>) = no_vcpu tcb"
  "no_vcpu (tcb\<lparr>tcb_reply := c\<rparr>) = no_vcpu tcb" "no_vcpu (tcb\<lparr>tcb_caller := c\<rparr>) = no_vcpu tcb"
  "no_vcpu (tcb\<lparr>tcb_ipcframe := c\<rparr>) = no_vcpu tcb" "no_vcpu (tcb\<lparr>tcb_state := x\<rparr>) = no_vcpu tcb"
  "no_vcpu (tcb\<lparr>tcb_fault_handler := y\<rparr>) = no_vcpu tcb" "no_vcpu (tcb\<lparr>tcb_ipc_buffer := z\<rparr>) = no_vcpu tcb"
  "no_vcpu (tcb_fault_update h tcb) = no_vcpu tcb" "no_vcpu (tcb\<lparr>tcb_bound_notification := n\<rparr>) = no_vcpu tcb"
  "no_vcpu (tcb\<lparr>tcb_mcpriority := p\<rparr>) = no_vcpu tcb" "no_vcpu (tcb\<lparr>tcb_priority := p\<rparr>) = no_vcpu tcb"
  "no_vcpu (tcb\<lparr>tcb_time_slice := k\<rparr>) = no_vcpu tcb" "no_vcpu (tcb\<lparr>tcb_domain := d\<rparr>) = no_vcpu tcb"
  "no_vcpu (tcb\<lparr>tcb_arch := arch_tcb_context_set r (tcb_arch tcb)\<rparr>) = no_vcpu tcb"
  "no_vcpu (tcb\<lparr>tcb_arch := arch_tcb_set_registers q (tcb_arch tcb)\<rparr>) = no_vcpu tcb"
  by (simp_all add: no_vcpu_def AARCH64_A.arch_tcb_context_set_def AARCH64_A.arch_tcb_set_registers_def)

text \<open>\<open>leads_home\<close> says that an object of \<open>me\<close> does not lead to page tables of anyone else, and is
  not a thread with a virtual processor.\<close>

definition leads_home :: "'a PAS \<Rightarrow> 'a \<Rightarrow> kernel_object \<Rightarrow> bool" where
  "leads_home aag me ko \<longleftrightarrow> (\<forall>tcb. ko = TCB tcb \<longrightarrow> own_root aag me (tcb_vtable tcb) \<and> no_vcpu tcb)
     \<and> (\<forall>pt n. ko = ArchObj (AARCH64_A.PageTable pt) \<and> Arch.entry_in (AARCH64_A.PageTablePTE n) pt
          \<longrightarrow> pasObjectAbs aag (ptrFromPAddr (AARCH64_A.paddr_from_ppn n)) = me)"

lemma leads_home_simps [simp]:
  "leads_home aag me (TCB tcb) = (own_root aag me (tcb_vtable tcb) \<and> no_vcpu tcb)" "leads_home aag me (CNode k c)"
  "leads_home aag me (kernel_object.Endpoint e)" "leads_home aag me (kernel_object.Notification f)"
  by (simp_all add: leads_home_def)

context Arch begin

lemma home_arch_simps:
  "leads_home aag me (ArchObj (VCPU v))" "leads_home aag me (ArchObj (ASIDPool entries))"
  by (simp_all add: leads_home_def)

end

lemmas leads_home_arch [simp] = Arch.home_arch_simps

definition calm_object :: "'a PAS \<Rightarrow> 'a \<Rightarrow> obj_ref \<Rightarrow> obj_ref \<Rightarrow> kernel_object \<Rightarrow> bool" where
  "calm_object aag me p x ko \<longleftrightarrow> (\<forall>tcb. ko = TCB tcb \<longrightarrow> p \<notin> message_buffer tcb)
     \<and> (pasObjectAbs aag x = me \<longrightarrow> leads_home aag me ko)"

lemma calm_object_simps [simp]:
  "calm_object aag me p x (TCB tcb) = (p \<notin> message_buffer tcb
     \<and> (pasObjectAbs aag x = me \<longrightarrow> own_root aag me (tcb_vtable tcb) \<and> no_vcpu tcb))"
  "calm_object aag me p x (CNode k c)" "calm_object aag me p x (kernel_object.Endpoint e)"
  "calm_object aag me p x (kernel_object.Notification f)"
  by (simp_all add: calm_object_def)

definition calm :: "'a PAS \<Rightarrow> 'a \<Rightarrow> obj_ref \<Rightarrow> 8 word \<Rightarrow> det_state \<Rightarrow> bool" where
  "calm aag me p m s \<longleftrightarrow> underlying_memory (machine_state s) p = m
     \<and> (\<forall>x ko. kheap s x = Some ko \<longrightarrow> calm_object aag me p x ko)"

context Arch begin

lemma calm_plain_objects [simp]:
  "calm_object aag me p x (ArchObj (VCPU v))" "calm_object aag me p x (ArchObj (ASIDPool entries))"
  by (simp_all add: calm_object_def leads_home_def)

end

lemmas calm_arch_simps [simp] = Arch.calm_plain_objects

lemma buffer_of_thread: "auth_ipc_buffers s t = (case get_tcb t s of None \<Rightarrow> {} | Some tcb \<Rightarrow> message_buffer tcb)"
  unfolding AARCH64.auth_ipc_buffers_def message_buffer_def buffer_in_def by (simp split: option.split)

lemma calm_buffers: "calm aag me p m s \<Longrightarrow> p \<notin> auth_ipc_buffers s t"
  unfolding calm_def buffer_of_thread get_tcb_def
  by (fastforce split: option.splits kernel_object.splits)

lemma calm_same:
  "kheap s' = kheap s \<Longrightarrow> underlying_memory (machine_state s') p = underlying_memory (machine_state s) p
    \<Longrightarrow> calm aag me p m s' = calm aag me p m s"
  by (simp add: calm_def)

lemma calm_simps [simp]:
  "calm aag me p m (trans_state w s) = calm aag me p m s" "calm aag me p m (exst_update v s) = calm aag me p m s"
  "calm aag me p m (cdt_update a s) = calm aag me p m s" "calm aag me p m (cdt_list_update b s) = calm aag me p m s"
  "calm aag me p m (is_original_cap_update c s) = calm aag me p m s"
  "calm aag me p m (scheduler_action_update d s) = calm aag me p m s"
  "calm aag me p m (ready_queues_update e s) = calm aag me p m s"
  "calm aag me p m (cur_thread_update f s) = calm aag me p m s"
  "calm aag me p m (arch_state_update g s) = calm aag me p m s"
  "calm aag me p m (interrupt_states_update h s) = calm aag me p m s"
  "calm aag me p m (domain_time_update i s) = calm aag me p m s"
  "calm aag me p m (domain_index_update j s) = calm aag me p m s"
  "calm aag me p m (cur_domain_update k s) = calm aag me p m s"
  "calm aag me p m (work_units_completed_update l s) = calm aag me p m s"
  by (rule calm_same; simp)+

lemma set_object_calm:
  "\<lbrace>\<lambda>s. calm aag me p m s \<and> calm_object aag me p x ko\<rbrace> set_object x ko \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
  unfolding set_object_def by (wpsimp wp: get_object_wp simp: calm_def)

lemma machine_calm [wp]:
  assumes "\<And>P. f \<lbrace>\<lambda>ms. P (underlying_memory ms)\<rbrace>"
  shows "do_machine_op f \<lbrace>calm aag me p m\<rbrace>"
  unfolding do_machine_op_def
  apply wpsimp
  apply (rename_tac s x ms)
  apply (drule_tac P1="\<lambda>um. um = underlying_memory (machine_state s)" in use_valid[OF _ assms])
   apply (rule refl)
  apply (simp add: calm_def)
  done

lemma calm_thread: "calm aag me p m s \<Longrightarrow> kheap s t = Some (TCB tcb) \<Longrightarrow> calm_object aag me p t (TCB tcb)"
  unfolding calm_def by blast

lemma thread_set_calm:
  assumes "\<And>tcb. tcb_ipcframe (f tcb) = tcb_ipcframe tcb \<and> tcb_ipc_buffer (f tcb) = tcb_ipc_buffer tcb \<and> tcb_vtable (f tcb) = tcb_vtable tcb
    \<and> no_vcpu (f tcb) = no_vcpu tcb"
  shows "thread_set f t \<lbrace>calm aag me p m\<rbrace>"
  unfolding thread_set_def
  apply (wpsimp wp: set_object_calm)
  apply (drule get_tcb_SomeD, drule(1) calm_thread)
  using assms by (simp add: message_buffer_def)

lemma plain_sets_calm [wp]:
  "as_user t g \<lbrace>calm aag me p m\<rbrace>" "set_thread_state_act t \<lbrace>calm aag me p m\<rbrace>"
  "set_thread_state t x \<lbrace>calm aag me p m\<rbrace>" "set_bound_notification t n \<lbrace>calm aag me p m\<rbrace>"
  "set_simple_ko kernel_object.Endpoint q ep \<lbrace>calm aag me p m\<rbrace>"
  "set_simple_ko kernel_object.Notification q ntfn \<lbrace>calm aag me p m\<rbrace>" "thread_set (tcb_fault_update h) t \<lbrace>calm aag me p m\<rbrace>"
  "thread_set_time_slice t k \<lbrace>calm aag me p m\<rbrace>" "thread_set_priority t pr \<lbrace>calm aag me p m\<rbrace>"
  "thread_set_domain t d \<lbrace>calm aag me p m\<rbrace>"
proof -
  have tcb: "\<lbrace>\<lambda>s. calm aag me p m s \<and> (\<exists>tcb. get_tcb t s = Some tcb \<and> tcb_ipcframe tcb' = tcb_ipcframe tcb
      \<and> tcb_ipc_buffer tcb' = tcb_ipc_buffer tcb \<and> tcb_vtable tcb' = tcb_vtable tcb
      \<and> no_vcpu tcb' = no_vcpu tcb)\<rbrace>
    set_object t (TCB tcb') \<lbrace>\<lambda>_. calm aag me p m\<rbrace>" for tcb'
    apply (rule hoare_weaken_pre, rule set_object_calm)
    apply (elim conjE exE, drule get_tcb_SomeD, frule(1) calm_thread)
    apply (simp add: message_buffer_def)
    done
  show act: "set_thread_state_act t \<lbrace>calm aag me p m\<rbrace>"
    unfolding set_thread_state_act_def set_scheduler_action_def by (wpsimp wp: hoare_drop_imps)
  show "as_user t g \<lbrace>calm aag me p m\<rbrace>" unfolding as_user_def by (wpsimp wp: tcb; auto)
  show "set_thread_state t x \<lbrace>calm aag me p m\<rbrace>" unfolding set_thread_state_def by (wpsimp wp: tcb act; auto)
  show "set_bound_notification t n \<lbrace>calm aag me p m\<rbrace>" unfolding set_bound_notification_def by (wpsimp wp: tcb; auto)
  show "set_simple_ko kernel_object.Endpoint q ep \<lbrace>calm aag me p m\<rbrace>"
    "set_simple_ko kernel_object.Notification q ntfn \<lbrace>calm aag me p m\<rbrace>"
    unfolding set_simple_ko_def by (wpsimp wp: set_object_calm get_object_wp)+
qed (simp_all add: thread_set_time_slice_def thread_set_priority_def thread_set_domain_def thread_set_calm)

text \<open>A slot of a thread may take any capability that is not about memory. A slot of a CNode may
  take anything.\<close>

fun about_memory :: "cap \<Rightarrow> bool" where
  "about_memory (ArchObjectCap _) = True"
| "about_memory _ = False"

lemma other_slots [simp]:
  "message_buffer (tcb\<lparr>tcb_ctable := c\<rparr>) = message_buffer tcb" "message_buffer (tcb\<lparr>tcb_vtable := c\<rparr>) = message_buffer tcb"
  "message_buffer (tcb\<lparr>tcb_reply := c\<rparr>) = message_buffer tcb" "message_buffer (tcb\<lparr>tcb_caller := c\<rparr>) = message_buffer tcb"
  by (simp_all add: message_buffer_def)

lemma not_about_memory:
  "\<not> about_memory c \<Longrightarrow> message_buffer (tcb\<lparr>tcb_ipcframe := c\<rparr>) = {}" "\<not> about_memory c \<Longrightarrow> own_root aag me c"
  by (cases c; simp add: message_buffer_def buffer_in_def own_root_def)+

lemma set_cap_calm:
  "\<lbrace>\<lambda>s. calm aag me p m s \<and> (\<not> about_memory c \<or> \<not> tcb_at (fst slot) s)\<rbrace> set_cap c slot \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
  unfolding set_cap_def
  apply (wpsimp wp: set_object_calm get_object_wp)
  apply (intro conjI impI allI; (clarsimp simp: obj_at_def is_tcb)?; (drule(1) calm_thread)?; simp add: not_about_memory)
  done

section \<open>What single operations of the kernel do\<close>

lemma no_op_calm [wp]:
  "set_original q b \<lbrace>calm aag me p m\<rbrace>" "set_cdt g \<lbrace>calm aag me p m\<rbrace>" "do_extended_op (modify (cdt_list_update h)) \<lbrace>calm aag me p m\<rbrace>"
  unfolding set_original_def set_cdt_def by (wpsimp wp: dxo_wp_weak)+

lemma list_update_calm [wp]:
  "cap_insert_ext a b c d e \<lbrace>calm aag me p m\<rbrace>" "empty_slot_ext q r \<lbrace>calm aag me p m\<rbrace>"
  unfolding cap_insert_ext_def empty_slot_ext_def update_cdt_list_def set_cdt_list_def by wpsimp+

crunch possible_switch_to, tcb_sched_action, reschedule_required
  for calm[wp]: "calm aag me p m"
  (wp: crunch_wps simp: crunch_simps)

lemma empty_calm [wp]: "empty_slot slot NullCap \<lbrace>calm aag me p m\<rbrace>"
  unfolding empty_slot_def post_cap_deletion_def by (wpsimp wp: set_cap_calm get_cap_wp)

lemma full_untyped_calm [wp]: "set_untyped_cap_as_full c d slot \<lbrace>calm aag me p m\<rbrace>"
  unfolding set_untyped_cap_as_full_def by (wpsimp wp: set_cap_calm simp: is_cap_simps)

lemma set_plain_cap_calm: "\<not> about_memory c \<Longrightarrow> set_cap c slot \<lbrace>calm aag me p m\<rbrace>"
  by (wpsimp wp: set_cap_calm)

lemma insert_calm: "\<lbrace>calm aag me p m and K (\<not> about_memory c)\<rbrace> cap_insert c src dest \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
  unfolding cap_insert_def update_cdt_def
  apply (rule hoare_gen_asm)
  by (wpsimp wp: set_plain_cap_calm get_cap_wp hoare_drop_imps dxo_wp_weak split_del: if_split)

crunch cancel_all_ipc, cancel_all_signals, unbind_maybe_notification, blocked_cancel_ipc, cancel_signal,
    set_message_info, update_waiting_ntfn, do_nbrecv_failed_transfer, fast_finalise
  for calm[wp]: "calm aag me p m"
  (wp: crunch_wps mapM_x_wp' simp: crunch_simps)

lemma delete_one_calm [wp]: "cap_delete_one slot \<lbrace>calm aag me p m\<rbrace>"
  unfolding cap_delete_one_def by (wpsimp wp: get_cap_wp hoare_drop_imps)

crunch cancel_ipc, send_signal, delete_caller_cap, complete_signal
  for calm[wp]: "calm aag me p m"
  (wp: crunch_wps simp: crunch_simps)

lemma receive_signal_calm [wp]: "receive_signal t cap b \<lbrace>calm aag me p m\<rbrace>"
  unfolding receive_signal_def by (wpsimp wp: get_simple_ko_wp)

lemma caller_calm [wp]: "setup_caller_cap q r g \<lbrace>calm aag me p m\<rbrace>"
  unfolding setup_caller_cap_def by (wpsimp wp: insert_calm)

context Arch begin

lemma arch_thread_set_calm [wp]:
  "\<lbrace>calm aag me p m and K (\<forall>a. tcb_vcpu a = None \<longrightarrow> tcb_vcpu (g a) = None)\<rbrace> arch_thread_set g t \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
  unfolding arch_thread_set_def
  apply (wpsimp wp: set_object_calm)
  apply (drule get_tcb_SomeD, drule(1) calm_thread)
  by (simp add: message_buffer_def no_vcpu_def)

lemma set_vcpu_calm [wp]: "set_vcpu v x \<lbrace>calm aag me p m\<rbrace>"
  unfolding set_vcpu_def by (wpsimp wp: set_object_calm)

crunch arch_prepare_next_domain, arch_switch_to_thread, arch_switch_to_idle_thread, arch_activate_idle_thread, prepare_thread_delete
  for calm[wp]: "calm aag me p m"
  (wp: crunch_wps set_object_calm simp: crunch_simps)

end

lemmas arch_calm [wp] = Arch.arch_prepare_next_domain_calm Arch.arch_switch_to_thread_calm
  Arch.arch_switch_to_idle_thread_calm Arch.arch_activate_idle_thread_calm

lemma next_domain_calm [wp]: "next_domain \<lbrace>calm aag me p m\<rbrace>"
  unfolding next_domain_def by (wpsimp wp: dxo_wp_weak simp: Let_def)

crunch Schedule_A.schedule, activate_thread, timer_tick, handle_yield, suspend, restart, set_priority
  for calm[wp]: "calm aag me p m"
  (wp: crunch_wps dxo_wp_weak simp: crunch_simps)

subsection \<open>Passing on a message\<close>

text \<open>\<open>clear_of p buf\<close> says that \<open>p\<close> is not in the message buffer that starts at \<open>buf\<close>.\<close>

definition clear_of :: "obj_ref \<Rightarrow> obj_ref option \<Rightarrow> bool" where
  "clear_of p buf \<longleftrightarrow> (\<forall>b. buf = Some b \<longrightarrow> p \<notin> ptr_range b msg_align_bits \<and> is_aligned b msg_align_bits)"

lemma store_calm:
  "\<lbrace>calm aag me p m and K (clear_of p (Some b) \<and> i < 2 ^ (msg_align_bits - word_size_bits))\<rbrace>
   store_word_offs b i v \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
  unfolding store_word_offs_def do_machine_op_def
  apply (rule hoare_gen_asm)
  apply wpsimp
  apply (drule use_valid[OF _ AARCH64.storeWord_um_inv[where x=p], OF _ refl])
  apply (erule disjE)
   apply (elim conjE)
   apply (subgoal_tac "\<forall>j \<in> set [0..7]. b + of_nat i * of_nat word_size + of_int j \<in> ptr_range b msg_align_bits")
    apply (fastforce simp: upto.simps clear_of_def)
   apply (fastforce simp add: unat_def word_size_def of_nat_nat[symmetric] word_of_nat_less clear_of_def
                    simp del: of_nat_nat intro: ptr_range_off_off_mems)
  apply (simp add: calm_def)
  done

lemma buffer_found:
  "\<lbrace>calm aag me p m and valid_objs\<rbrace> AARCH64_A.lookup_ipc_buffer True t \<lbrace>\<lambda>rv s. calm aag me p m s \<and> clear_of p rv\<rbrace>"
proof -
  have range: "\<lbrace>calm aag me p m\<rbrace> AARCH64_A.lookup_ipc_buffer True t
      \<lbrace>\<lambda>rv s. calm aag me p m s \<and> (\<forall>b. rv = Some b \<longrightarrow> p \<notin> ptr_range b msg_align_bits)\<rbrace>"
    unfolding AARCH64_A.lookup_ipc_buffer_def
    apply (wpsimp wp: get_cap_wp thread_get_wp')
    apply (clarsimp simp: cte_wp_at_caps_of_state get_tcb_ko_at[symmetric])
    apply (frule calm_buffers[where t=t])
    apply (auto simp: buffer_of_thread message_buffer_def Arch.buffer_in_frame caps_of_state_tcb_index_trans tcb_cnode_map_def vm_read_write_def)
    done
  have aligned: "\<lbrace>valid_objs\<rbrace> AARCH64_A.lookup_ipc_buffer True t
      \<lbrace>\<lambda>rv _. case rv of None \<Rightarrow> True | Some b \<Rightarrow> is_aligned b msg_align_bits\<rbrace>"
    by (rule AARCH64.lookup_ipc_buffer_aligned)
  show ?thesis
    by (rule hoare_strengthen_post[OF hoare_weaken_pre[OF hoare_vcg_conj_lift[OF range aligned]]])
       (auto simp: clear_of_def)
qed

lemma set_mrs_calm:
  "\<lbrace>calm aag me p m and K (clear_of p buf)\<rbrace> set_mrs t buf msgs \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
  unfolding set_mrs_def
  apply (rule hoare_gen_asm)
  apply (wpsimp wp: mapM_x_wp' store_calm set_object_calm simp: split_def zipWithM_x_mapM_x split_del: if_split)+
    apply (clarsimp elim!: in_set_zipE split: if_split_asm)
    apply (rule order_le_less_trans[where y=msg_max_length])
     apply (fastforce simp add: le_eq_less_or_eq)
    apply (simp add: msg_max_length_def msg_align_bits' word_size_bits_def)
   apply simp
   apply (wpsimp wp: set_object_calm split_del: if_split)+
  apply (drule get_tcb_SomeD, drule(1) calm_thread)
  apply (simp add: message_buffer_def)
  done

lemma copy_mrs_calm:
  "\<lbrace>calm aag me p m and K (clear_of p rbuf \<and> unat n < 2 ^ (msg_align_bits - word_size_bits))\<rbrace>
   copy_mrs q sbuf r rbuf n \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
  unfolding copy_mrs_def
  apply (rule hoare_gen_asm)
  apply (wp store_calm mapM_wp' hoare_vcg_const_imp_lift hoare_vcg_all_lift
         | wpc | fastforce split: if_split_asm)+
  done

lemma transfer_calm:
  "\<lbrace>calm aag me p m and valid_objs\<rbrace> do_ipc_transfer q ep b False r \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
  unfolding do_ipc_transfer_def
  apply (rule bind_wp_fwd, rule buffer_found)
  apply (rename_tac buf)
  apply (rule_tac P="clear_of p buf" in hoare_gen_asm_conj)
  apply (unfold do_normal_transfer_def do_fault_transfer_def transfer_caps_def if_False return_bind transfer_caps_loop.simps)
  apply (rule hoare_weaken_pre)
   apply (wp set_mrs_calm copy_mrs_calm thread_get_wp' get_mi_length hoare_vcg_all_lift hoare_drop_imps | wpc | simp)+
  done

lemma reply_from_kernel_calm:
  "\<lbrace>calm aag me p m and valid_objs\<rbrace> reply_from_kernel t x \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
  unfolding reply_from_kernel_def
  apply (cases x; simp)
  apply (rule bind_wp_fwd, rule buffer_found)
  apply (wpsimp wp: set_mrs_calm)
  done

lemma fault_reply_calm [wp]: "handle_fault_reply f t l msg \<lbrace>calm aag me p m\<rbrace>"
  by (cases f; wpsimp simp: AARCH64_A.handle_arch_fault_reply_def)+

section \<open>What the monitor's own calls do\<close>

lemma channel_finalised_calm:
  "channel_cap cap \<Longrightarrow> \<lbrace>calm aag me p m\<rbrace> finalise_cap cap final \<lbrace>\<lambda>rv s. rv = (NullCap, NullCap) \<and> calm aag me p m s\<rbrace>"
  by (cases cap; cases final; simp add: liftM_def; wpsimp)

lemma channel_slot_finalised_calm:
  "\<lbrace>\<lambda>s. calm aag me p m s \<and> cte_wp_at channel_cap slot s\<rbrace> rec_del (FinaliseSlotCall slot exposed)
   \<lbrace>\<lambda>rv s. rv = (True, NullCap) \<and> calm aag me p m s\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
  apply (subst rec_del.simps[abs_def])
  apply (rule bindE_wp_fwd[where Q'="\<lambda>cap s. channel_cap cap \<and> calm aag me p m s"])
   apply (wp without_preemption_wp get_cap_wp)
   apply (clarsimp simp: cte_wp_at_caps_of_state)
  apply (rename_tac cap)
  apply (case_tac "\<not> channel_cap cap", simp)
  apply (case_tac "cap = NullCap")
   apply (simp, wp, simp)
  apply (simp split del: if_split)
  apply (rule bindE_wp_fwd[where Q'="\<lambda>_. calm aag me p m"])
   apply (wp without_preemption_wp)
  apply (rule bindE_wp_fwd[where Q'="\<lambda>rv s. rv = (NullCap, NullCap) \<and> calm aag me p m s"])
   apply (simp only: liftE_validE)
   apply (rule channel_finalised_calm, assumption)
  apply (case_tac "rv \<noteq> (NullCap, NullCap)", simp)
  apply (simp add: cap_removeable_def)
  apply (wp, simp)
  done

lemma delete_calm:
  "\<lbrace>\<lambda>s. calm aag me p m s \<and> cte_wp_at channel_cap slot s\<rbrace> cap_delete slot \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
  unfolding cap_delete_def
  apply (rule validE_valid)
  apply (subst rec_del.simps[abs_def])
  apply (rule bindE_wp[where Q'="\<lambda>_. calm aag me p m"])
   apply wpsimp
  apply (rule bindE_wp_fwd)
   apply (rule hoare_strengthen_postE[OF channel_slot_finalised_calm], assumption, simp)
  apply (case_tac "rv \<noteq> (True, NullCap)", simp)
  apply wpsimp
  done

lemma preempt_calm [wp]: "preemption_point \<lbrace>calm aag me p m\<rbrace>"
  by (rule preemption_point_inv'; simp add: irq_state_independent_A_def calm_def)

lemma revoke_calm:
  "\<lbrace>\<lambda>s. pas_refined (limits aag U C V u) s \<and> einvs s \<and> simple_sched_action s \<and> cte_wp_at channel_cap slot s \<and> calm aag me p m s\<rbrace>
    cap_revoke slot \<lbrace>\<lambda>_. calm aag me p m\<rbrace>, \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
proof -
  let ?ok = "\<lambda>s. revoking (limits aag U C V u) \<top> slot s \<and> calm aag me p m s"
  have delete: "\<lbrace>\<lambda>s. ?ok s \<and> cte_wp_at channel_cap q s\<rbrace> cap_delete q \<lbrace>\<lambda>_. ?ok\<rbrace>" for q
    by (rule hoare_weaken_pre[OF hoare_vcg_conj_lift[OF delete_goes_on delete_calm]]) auto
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

context Arch begin

lemma valid_page_request: "valid_arch_inv (InvokePage q) s = valid_page_inv q s"
  by (simp add: valid_arch_inv_def)

lemma table_changed:
  "calm_object aag me p x (ArchObj (PageTable pt)) \<Longrightarrow> \<not> is_PageTablePTE pte
    \<Longrightarrow> calm_object aag me p x (ArchObj (PageTable (pt_upd pt i pte)))"
  unfolding calm_object_def leads_home_def pt_upd_def
  by (cases pt; fastforce simp: is_PageTablePTE_def split: if_split_asm)

lemma store_pte_calm:
  "\<lbrace>calm aag me p m and K (\<not> is_PageTablePTE pte)\<rbrace> store_pte pt_t q pte \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
  unfolding store_pte_def set_pt_def
  apply (rule hoare_gen_asm)
  apply (wpsimp wp: set_object_calm get_object_wp)
  apply (rename_tac s pt pt')
  apply (subgoal_tac "calm_object aag me p (table_base (pt_type pt) q) (ArchObj (PageTable pt))")
   apply (erule(1) table_changed)
  apply (clarsimp simp: calm_def obj_at_def)
  done

crunch perform_flush, invalidate_tlb_by_asid_va
  for calm[wp]: "calm aag me p m"
  (wp: crunch_wps simp: crunch_simps)

lemma unmap_page_calm: "unmap_page a b c d \<lbrace>calm aag me p m\<rbrace>"
  unfolding unmap_page_def by (wpsimp wp: store_pte_calm hoare_drop_imps)

lemma page_calm:
  "\<lbrace>\<lambda>s. calm aag me p m s \<and> valid_page_inv i s \<and> (\<forall>slot. frame_slot i = Some slot \<longrightarrow> \<not> tcb_at (fst slot) s)\<rbrace>
   perform_page_invocation i \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
proof (cases i)
  case (PageMap cap slot x)
  obtain pte q level where x: "x = (pte, q, level)" by (cases x)
  show ?thesis
    unfolding perform_page_invocation_def PageMap x perform_pg_inv_map_def
    apply (simp split del: if_split)
    apply (rule hoare_weaken_pre)
     apply (rule bind_wp, wp)
     apply (rule bind_wp)
      apply (rule bind_wp)
       apply (rule bind_wp)
        apply (rule bind_wp[where Q'="\<lambda>_. calm aag me p m"])
         apply wpsimp
        apply wpsimp
       apply (rule store_pte_calm)
      apply (wpsimp wp: set_cap_calm)
     apply wpsimp
    apply (cases pte; clarsimp simp: valid_page_inv_def is_PageTablePTE_def)
    done
next
  case (PageUnmap cap slot)
  have cnode: "unmap_page a b c d \<lbrace>\<lambda>s. calm aag me p m s \<and> \<not> tcb_at (fst slot) s\<rbrace>" for a b c d
    by (wpsimp wp: unmap_page_calm page_views(1)[where Q="\<lambda>(_, _, T). \<not> T (fst slot)", unfolded view_def prod.case])
  show ?thesis
    unfolding perform_page_invocation_def PageUnmap perform_pg_inv_unmap_def
    by (wpsimp wp: set_cap_calm hoare_drop_imps cnode)
qed (unfold perform_page_invocation_def perform_pg_inv_get_addr_def, wpsimp+)

end

lemma request_calm:
  assumes request: "planned_request aag U C use cn bits i s" and cn: "\<not> tcb_at cn s"
  shows "\<lbrace>\<lambda>s'. s' = s \<and> calm aag me p m s \<and> pas_refined (limits aag U C V u) s \<and> einvs s \<and> simple_sched_action s \<and> valid_invocation i s\<rbrace>
    perform_invocation blocking calling i \<lbrace>\<lambda>_. calm aag me p m\<rbrace>, \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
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
    have "\<lbrace>calm aag me p m\<rbrace> invoke_tcb (ThreadControl t slot None None prio None None None)
        \<lbrace>\<lambda>_. calm aag me p m\<rbrace>, \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
      by (cases prio; simp add: option_update_thread_def; wpsimp)
    then show ?thesis unfolding InvokeTCB ThreadControl none
      by (simp only: perform_invocation.simps) (erule hoare_weaken_preE, simp)
  qed (use request in \<open>simp add: planned_request_def may_ask_def; wpsimp\<close>)+
next
  case (InvokeCNode j)
  then show ?thesis
  proof (cases j)
    case (InsertCall cap src dest)
    have "\<not> about_memory cap"
      using request unfolding InvokeCNode InsertCall planned_request_def by (cases cap; simp)
    then show ?thesis unfolding InvokeCNode InsertCall by (wpsimp wp: insert_calm simp: invoke_cnode_def)
  next
    case (DeleteCall slot)
    then show ?thesis using request unfolding InvokeCNode planned_request_def
      by (wpsimp wp: delete_calm[THEN valid_validE] simp: invoke_cnode_def)
  next
    case (RevokeCall slot)
    then show ?thesis using request unfolding InvokeCNode planned_request_def
      by (wpsimp wp: revoke_calm[where U=U and C=C and V=V and u=u] simp: invoke_cnode_def)
  qed (use request in \<open>simp add: planned_request_def may_ask_def\<close>)+
next
  case (InvokeArchObject j)
  then obtain q where i: "i = InvokeArchObject (AARCH64_A.InvokePage q)" using request Arch.only_pages by blast
  have slots: "\<forall>slot. Arch.frame_slot q = Some slot \<longrightarrow> \<not> tcb_at (fst slot) s"
    using request cn unfolding i Arch.planned_page by blast
  show ?thesis
    unfolding i perform_invocation.simps fun_app_def AARCH64_A.arch_perform_invocation_def
    by (rule hoare_weaken_preE, rule valid_validE, simp only: AARCH64_A.arch_invocation.case, rule liftE_wp[THEN validE_valid],
        rule Arch.page_calm)
       (use slots in \<open>auto simp: Arch.valid_page_request\<close>)
qed (use request in \<open>simp add: planned_request_def may_ask_def\<close>)+

lemma receive_calm:
  "\<lbrace>calm aag me p m and invs and pas_refined (limits aag U C V u) and tcb_at t and K (pasObjectAbs aag ep \<in> C)\<rbrace>
   receive_ipc t (EndpointCap ep b R) blocking \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
proof (rule hoare_gen_asm)
  assume ep: "pasObjectAbs aag ep \<in> C"
  let ?P = "calm aag me p m and invs and pas_refined (limits aag U C V u) and tcb_at t"
  have sender: "\<lbrace>?P and ko_at (kernel_object.Endpoint (SendEP q)) ep and K (q \<noteq> [])\<rbrace>
      set_endpoint ep (case tl q of [] \<Rightarrow> IdleEP | _ \<Rightarrow> SendEP (tl q)) \<lbrace>\<lambda>_ s. calm aag me p m s \<and> valid_objs s
        \<and> (\<forall>r data. st_tcb_at ((=) (BlockedOnSend r data)) (hd q) s \<longrightarrow> \<not> sender_can_grant data)\<rbrace>" for q
    apply (wpsimp wp: hoare_vcg_all_lift hoare_vcg_imp_lift)
    apply (intro conjI)
      apply fastforce
     apply (rule waiting_rest_valid; simp)
    apply (blast dest: channel_no_grant[OF _ _ _ hd_in_set _ ep])
    done
  show "\<lbrace>?P\<rbrace> receive_ipc t (EndpointCap ep b R) blocking \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
    unfolding receive_ipc_def
    apply simp
    apply (rule bind_wp[OF _ get_simple_ko_sp])
    apply (rule bind_wp[OF _ gbn_sp])
    apply (rename_tac e ntfnptr)
    apply (rule_tac Q'="\<lambda>_. calm aag me p m and invs and pas_refined (limits aag U C V u) and tcb_at t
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
     apply (case_tac "sender_is_call data"; case_tac "sender_can_grant_reply data"; simp; wpsimp wp: transfer_calm)
    apply wpsimp
    done
qed

lemma answer_calm: "\<lbrace>\<lambda>s. calm aag me p m s \<and> valid_objs s \<and> may_answer s\<rbrace> handle_reply \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
proof -
  have reply: "\<lbrace>calm aag me p m and valid_objs\<rbrace> do_reply_transfer t r slot False \<lbrace>\<lambda>_. calm aag me p m\<rbrace>" for t r slot
    unfolding do_reply_transfer_def
    by (wpsimp wp: transfer_calm thread_get_wp' gts_wp hoare_drop_imps split_del: if_split)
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

lemma monitor_receives_calm:
  assumes st: "calm aag me p m st" "invs st" "pas_refined (limits aag U C V u) st" and may: "may_wait aag C st"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_recv blocking \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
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
      \<lbrace>\<lambda>_ s. (pas_refined (limits aag U C V u) s \<and> invs s) \<and> calm aag me p m s \<and> tcb_at ?t s\<rbrace>"
    by (rule hoare_weaken_pre, rule hoare_vcg_conj_lift[OF forget_caller_keeps_limits
          hoare_vcg_conj_lift[OF delete_caller_cap_calm]], wpsimp) (use st t in auto)
  have wait: "\<lbrace>\<lambda>s. s = st\<rbrace> delete_caller_cap ?t >>= (\<lambda>_. receive_ipc ?t (EndpointCap ep b R) blocking) \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
    if "pasObjectAbs aag ep \<in> C" for ep b R
    by (rule bind_wp_fwd, rule forget, rule hoare_weaken_pre, rule receive_calm[where U=U and C=C and V=V and u=u]) (simp add: that)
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

lemma interrupt_calm:
  "\<lbrace>\<lambda>s. calm aag me p m s \<and> no_vcpu_active (arch_state s)\<rbrace> maybe_handle_interrupt \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
proof -
  let ?P = "\<lambda>s. calm aag me p m s \<and> no_vcpu_active (arch_state s)"
  have "\<lbrace>?P\<rbrace> handle_interrupt irq \<lbrace>\<lambda>_. calm aag me p m\<rbrace>" for irq
    unfolding handle_interrupt_def AARCH64_A.arch_mask_irq_signal_def
    by (wpsimp wp: Arch.reserved_no_change get_cap_wp simp: get_irq_slot_def get_irq_state_def)
  moreover have "\<lbrace>?P\<rbrace> do_machine_op getActiveIRQ \<lbrace>\<lambda>_. ?P\<rbrace>"
    by (wpsimp wp: getActiveIRQ_inv dmo_wp simp: calm_def)
  ultimately show ?thesis
    unfolding maybe_handle_interrupt_def AARCH64_A.handle_spurious_irq_def
    apply -
    apply (rule bind_wp_fwd, assumption)
    apply (rename_tac found, case_tac found; simp)
    apply wpsimp
    done
qed

lemma listed_event_calm:
  assumes st: "calm aag me p m st" "einvs st" "ct_active st" "schact_is_rct st" "pas_refined (limits aag U C V u) st"
    and may: "may_do aag U C (call_event c) st" and cn: "\<not> tcb_at cn st"
    and request: "\<And>i. has_message c \<Longrightarrow> c \<noteq> Yield \<Longrightarrow> asks st i \<Longrightarrow> planned_request aag U C use cn bits i st"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event (call_event c) \<lbrace>\<lambda>_. calm aag me p m\<rbrace>, \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
proof -
  let ?t = "cur_thread st" and ?good = "calm aag me p m"
  have inv: "invs st" using st(2) by simp
  have asks: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking \<lbrace>\<lambda>_. ?good\<rbrace>, \<lbrace>\<lambda>_. ?good\<rbrace>"
    if c: "has_message c" "c \<noteq> Yield" and found: "finds_capabilities st" for calling blocking
  proof (rule invocation_lift[where P="calm aag me p m", OF st(1-4) disjI1[OF found],
        where R="\<lambda>s. view s = view st \<and> ct_active s \<and> pas_refined (limits aag U C V u) s \<and> ?good s"])
    show "set_thread_state t x \<lbrace>?good\<rbrace>" for t x by wp
    show "\<lbrace>\<lambda>s. ?good s \<and> invs s\<rbrace> reply_from_kernel t x \<lbrace>\<lambda>_. ?good\<rbrace>" for t x
      by (rule hoare_weaken_pre[OF reply_from_kernel_calm]) auto
    show "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state ?t Restart
        \<lbrace>\<lambda>_ s. view s = view st \<and> ct_active s \<and> pas_refined (limits aag U C V u) s \<and> ?good s\<rbrace>"
      by (rule hoare_weaken_pre, rule hoare_vcg_conj_lift[OF steady(1)[where Q="\<lambda>v. v = view st"]
            hoare_vcg_conj_lift[OF now_active hoare_vcg_conj_lift[OF set_thread_state_pas_refined plain_sets_calm(3)]]])
         (simp add: st)
    fix i assume "asks st i"
    note r = request[OF c this]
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
        have "\<not> tcb_at cn s" using s(4) cn by (auto simp: view_def dest: fun_cong[where x=cn])
        note k = request_calm[OF _ this, where i=i and U=U and C=C and use=use and bits=bits and V=V and u=u]
        show "\<lbrace>\<lambda>s'. s' = s\<rbrace> perform_invocation blocking calling i \<lbrace>\<lambda>_. ?good\<rbrace>, \<lbrace>\<lambda>_. ?good\<rbrace>"
          by (intro hoare_weaken_preE[OF k]) (use r s in \<open>simp_all add: planned_request_same[OF s(4)]\<close>)
      qed
    qed auto
  qed
  have waits: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_recv b \<lbrace>\<lambda>_. ?good\<rbrace>" if "may_wait aag C st" for b
    by (rule monitor_receives_calm[OF st(1) inv st(5) that])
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
      moreover have "?good s'" by (rule use_valid[OF step answer_calm]) (use st(1) inv k(1) in auto)
      ultimately show "?good s' \<and> invs s' \<and> pas_refined (limits aag U C V u) s' \<and> may_wait aag C s'"
        using k(2) step by blast
    qed
    show ?thesis
      by (rule bind_wp_fwd, rule after, simp only: K_bind_def) (rule pointwise, elim conjE, rule monitor_receives_calm)
  qed
  have answers: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_reply \<lbrace>\<lambda>_. ?good\<rbrace>" if "may_answer st"
    by (rule hoare_weaken_pre[OF answer_calm]) (use st(1) inv that in auto)
  have yield: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_yield \<lbrace>\<lambda>_. ?good\<rbrace>"
    by (rule hoare_weaken_pre, rule handle_yield_calm) (simp add: st(1))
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

lemma call_calm:
  assumes "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. calm aag me p m\<rbrace>,
      \<lbrace>\<lambda>_ s. calm aag me p m s \<and> no_vcpu_active (arch_state s)\<rbrace>"
    and step: "(r, s) \<in> fst (call_kernel ev st)"
  shows "calm aag me p m s"
proof -
  have "\<lbrace>\<lambda>s. s = st\<rbrace> call_kernel ev \<lbrace>\<lambda>_. calm aag me p m\<rbrace>"
    unfolding call_kernel_def
    apply (wp schedule_calm)
      apply (rule interrupt_calm)
     apply (rule hoare_strengthen_postE[OF assms(1)]; simp)
    apply simp
    done
  from use_valid[OF step this] show ?thesis by simp
qed

context Arch begin

lemma page_within:
  assumes "\<forall>slot. frame_slot j = Some slot \<longrightarrow> fst slot = cn \<and> (\<exists>c. caps_of_state s slot = Some c \<and> page_from c slot j)"
    and V: "\<And>x y. (pasObjectAbs aag cn, Types.Write, y) \<in> authority aag s \<Longrightarrow> (x, Types.Write, y) \<notin> V"
  shows "writes_within aag V j"
proof (cases j)
  case (PageMap cap slot x)
  obtain pte q level where x: "x = (pte, q, level)" by (cases x)
  obtain p R sz dev m m' small attrs R' where f: "fst slot = cn" "caps_of_state s slot = Some (ArchObjectCap (FrameCap p R sz dev m))"
      "cap = FrameCap p R sz dev m'" "pte = PagePTE (addrFromPPtr p) small attrs R'" "R' \<subseteq> R" "pt_bits_left level = pageBitsForSize sz"
    using assms(1) unfolding PageMap x by auto
  have own: "(pasObjectAbs aag cn, Types.Write, pasObjectAbs aag y) \<in> authority aag s"
    if "AllowWrite \<in> R" "y \<in> ptr_range p (pageBitsForSize sz)" for y
    by (rule held[where i="snd slot" and cap="ArchObjectCap (FrameCap p R sz dev m)"])
       (use f(1,2) that in \<open>auto simp: cap_auth_conferred_def arch_cap_auth_conferred_def vspace_cap_rights_to_auth_def\<close>)
  show ?thesis
    unfolding PageMap x writes_within.simps entry_within_def cap_within_def
    using V[OF own] f(3-6)
    by (auto simp: pte_ref2_def vspace_cap_rights_to_auth_def cap_auth_conferred_def arch_cap_auth_conferred_def split: if_splits)
qed simp_all

end

context
  fixes aag :: "'a PAS" and U :: "'a set" and use :: "cptr \<Rightarrow> slot_use" and cn :: obj_ref and bits :: nat
    and mt :: obj_ref and st :: det_state and ev :: event and r s and u and V :: "('a \<times> Types.auth \<times> 'a) set"
  assumes u: "u \<in> U" and run: "may_run aag U st" and plan: "on_plan aag U use cn bits mt st"
    and step: "(r, s) \<in> fst (call_kernel ev st)" and running: "ev \<noteq> event.Interrupt \<longrightarrow> ct_running st"
    and ct: "ct_running st \<Longrightarrow> cur_thread st = mt" and vcpu: "no_vcpu_active (arch_state st)"
    and ev: "ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c st)"
begin

private abbreviation (input) "C \<equiv> channels aag U st"

lemma entry_facts:
  "einvs st" "invs st" "schact_is_rct st" "ev \<noteq> event.Interrupt \<longrightarrow> ct_active st" "U \<inter> C = {}" "\<not> tcb_at cn st"
proof -
  have table: "caps_of_state st (cn, place bits own_cnode) = Some (CNodeCap cn bits (replicate (64 - bits) False))"
    using plan unfolding on_plan_def slots_planned_def own_cspace_def by blast
  show "einvs st" "invs st" "schact_is_rct st" "ev \<noteq> event.Interrupt \<longrightarrow> ct_active st" "U \<inter> C = {}"
    using run running by (auto simp: may_run_def active_from_running channels_def)
  then show "\<not> tcb_at cn st" using cnode_not_thread[OF _ table] by blast
qed

lemma entry_request:
  assumes "ev = call_event c" "listed use c" "carries c st"
  shows "may_do aag U C (call_event c) st"
    and "has_message c \<Longrightarrow> c \<noteq> Yield \<Longrightarrow> asks st i \<Longrightarrow> planned_request aag U C use cn bits i st"
proof -
  have r: "ct_running st" using running assms(1) by (cases c) auto
  note follows = plan_follows[OF u run plan step running ct[OF r]]
  show "may_do aag U C (call_event c) st"
    by (rule listed_call_allowed[OF _ run r follows(2,1) assms(2,3)]) (use u in blast)
  show "planned_request aag U C use cn bits i st" if "has_message c" "c \<noteq> Yield" "asks st i"
    by (rule listed_request_planned(2)[OF follows(1) assms(2,3) that(1,2) _ that(3)]) (simp add: entry_facts(2) tcb_at_invs)
qed

text \<open>
  The monitor asks only for pages that it holds a capability to. So a new mapping gives no right to
  write to anything that the monitor could not already write to. In the same way, a copy gives no
  right to send to an endpoint unless the monitor has that right.
\<close>

lemma request_is_within:
  assumes "planned_request aag U C use cn bits i st"
    and V: "\<And>x y. (pasObjectAbs aag cn, Types.Write, y) \<in> authority aag st \<Longrightarrow> (x, Types.Write, y) \<notin> V"
      "\<And>x y. (pasObjectAbs aag cn, Types.SyncSend, y) \<in> authority aag st \<Longrightarrow> (x, Types.SyncSend, y) \<notin> V"
  shows "request_within aag V i"
  unfolding request_within_def
proof (intro conjI allI impI)
  fix cap src dest assume i: "i = InvokeCNode (InsertCall cap src dest)"
  obtain old R where old: "fst src = cn" "caps_of_state st src = Some old" "copy_of old R cap"
    using assms(1) unfolding i planned_request_def by auto
  have own: "(pasObjectAbs aag cn, a, pasObjectAbs aag x) \<in> authority aag st"
    if "x \<in> obj_refs_ac old" "a \<in> cap_auth_conferred old" for a x
    by (rule held[where i="snd src", OF _ that]) (use old(1,2) in auto)
  have less: "x \<in> obj_refs_ac old \<and> a \<in> cap_auth_conferred old"
    if "x \<in> obj_refs_ac cap" "a \<in> cap_auth_conferred cap" for a x
    using old(3) that unfolding copy_of_def
    by (auto simp: cap_auth_conferred_def cap_rights_to_auth_def split: if_split_asm)
  show "Arch.cap_within aag V (pasObjectAbs aag (fst dest)) cap"
    using V own less unfolding Arch.cap_within_def by blast
next
  fix j assume i: "i = InvokeArchObject (AARCH64_A.InvokePage j)"
  have held: "\<forall>slot. Arch.frame_slot j = Some slot
      \<longrightarrow> fst slot = cn \<and> (\<exists>c. caps_of_state st slot = Some c \<and> Arch.page_from c slot j)"
    using assms(1) unfolding i Arch.planned_page .
  show "Arch.writes_within aag V j"
    by (rule Arch.page_within[OF held V(1)])
qed

text \<open>
  The first result. One kernel entry of the monitor changes no memory outside the message buffers
  of the threads, and gives nobody a new right to write or to send that \<open>V\<close> rules out.
\<close>

lemma monitor_entry_calm:
  assumes "calm aag me p m st"
  shows "calm aag me p m s"
proof (rule call_calm[OF _ step])
  show "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. calm aag me p m\<rbrace>, \<lbrace>\<lambda>_ s. calm aag me p m s \<and> no_vcpu_active (arch_state s)\<rbrace>"
  proof (cases "ev = event.Interrupt")
    case True
    show ?thesis unfolding True using assms vcpu by simp (rule hoare_weaken_pre[OF interrupt_calm], simp)
  next
    case False
    then obtain c where c: "ev = call_event c" "listed use c" "carries c st" using ev by blast
    note active = entry_facts(4)[rule_format, OF False]
    note L = may_run_limits[OF run u]
    note a = listed_event_calm[OF assms entry_facts(1) active entry_facts(3) L entry_request(1)[OF c] entry_facts(6)
        entry_request(2)[OF c]]
    have b: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. pas_refined (limits aag U C {} u)\<rbrace>,
        \<lbrace>\<lambda>_ s. pas_refined (limits aag U C {} u) s \<and> no_vcpu_active (arch_state s)\<rbrace>"
      by (rule event_keeps_limits[OF u entry_facts(5) nothing_twice L entry_facts(1,4,3) vcpu])
         (use entry_request(1)[OF c] c(1) in auto)
    show ?thesis unfolding c(1)
      by (rule hoare_strengthen_postE[OF both_outcomes[OF a b[unfolded c(1)]]]) auto
  qed
qed

lemma monitor_entry_within:
  assumes "\<And>v a. (v, a, v) \<notin> V" "\<And>x a y. (x, a, y) \<in> authority aag st \<Longrightarrow> keeps_out V x a y"
    and "\<And>x y. (pasObjectAbs aag cn, Types.Write, y) \<in> authority aag st \<Longrightarrow> (x, Types.Write, y) \<notin> V"
      "\<And>x y. (pasObjectAbs aag cn, Types.SyncSend, y) \<in> authority aag st \<Longrightarrow> (x, Types.SyncSend, y) \<notin> V"
    and "(x, a, y) \<in> authority aag s"
  shows "keeps_out V x a y"
proof -
  have L: "pas_refined (limits aag U C V u) st"
    using may_run_limits[OF run u] assms(2)
    unfolding limits_refined[OF u entry_facts(5) nothing_twice] limits_refined[OF u entry_facts(5) assms(1)] by auto
  have may: "may_do aag U C ev st" using ev entry_request(1) by auto
  have within: "request_within aag V i" if e: "ev \<in> SyscallEvent ` {SysSend, SysNBSend, SysCall}" and "asks st i" for i
  proof -
    obtain c where c: "ev = call_event c" "listed use c" "carries c st" using ev e by auto
    have "has_message c \<and> c \<noteq> Yield" using e unfolding c(1) has_message_def by (cases c) auto
    then show ?thesis using request_is_within[OF entry_request(2)[OF c] assms(3,4)] that(2) by blast
  qed
  from entry_keeps_limits[OF u entry_facts(5) assms(1) L entry_facts(1,4,3) vcpu may within step]
  show ?thesis using assms(5) unfolding limits_refined[OF u entry_facts(5) assms(1)] by blast
qed

end

section \<open>Page tables of the monitor\<close>

text \<open>
  \<open>own_mappings\<close> is the part of \<open>calm\<close> about page tables and virtual processors. It keeps the
  monitor's own program away from memory that it has no right to write to. \<open>Agentic_From_Boot\<close> uses
  the part about virtual processors.
\<close>

definition own_mappings :: "'a PAS \<Rightarrow> 'a \<Rightarrow> det_state \<Rightarrow> bool" where
  "own_mappings aag me s \<longleftrightarrow> (\<forall>x ko. kheap s x = Some ko \<and> pasObjectAbs aag x = me \<longrightarrow> leads_home aag me ko)"

lemma calm_parts:
  "calm aag me p m s \<longleftrightarrow> underlying_memory (machine_state s) p = m \<and> (\<forall>t. p \<notin> auth_ipc_buffers s t) \<and> own_mappings aag me s"
  unfolding calm_def own_mappings_def calm_object_def buffer_of_thread get_tcb_def
  by (fastforce split: option.splits kernel_object.splits)

lemma home_same: "own_mappings (for_state (running aag u) st) me s = own_mappings aag me s"
  by (simp add: own_mappings_def leads_home_def own_root_def)

lemma no_vcpu_refs: "no_vcpu tcb \<longleftrightarrow> AARCH64.tcb_hyp_refs (tcb_arch tcb) = {}"
  unfolding no_vcpu_def AARCH64.tcb_hyp_refs_def
  by (cases "AARCH64_A.tcb_vcpu (tcb_arch tcb)") (simp_all add: AARCH64.tcb_vcpu_refs_def)

lemma home_step:
  assumes "integrity_obj_atomic aag activate subjects l ko ko'" "l \<notin> subjects" "\<forall>k. ko = Some k \<longrightarrow> leads_home aag' me k"
  shows "\<forall>k. ko' = Some k \<longrightarrow> leads_home aag' me k"
  using assms by (cases rule: integrity_obj_atomic.cases) (auto simp: no_vcpu_refs elim!: AARCH64.arch_integrity_obj_atomic.cases)

lemma home_kept:
  assumes "integrity aag X st s" "pasSubject aag \<noteq> me" "own_mappings aag me st"
  shows "own_mappings aag me s"
proof -
  have "\<forall>k. kheap s x = Some k \<longrightarrow> leads_home aag me k" if x: "pasObjectAbs aag x = me" for x
  proof -
    have "integrity_obj aag (pasMayActivate aag) {pasSubject aag} (pasObjectAbs aag x) (kheap st x) (kheap s x)"
      using assms(1) unfolding integrity_subjects_def by blast
    then show ?thesis unfolding integrity_obj_def
      by (induction rule: rtranclp_induct)
         (use assms(2,3) x in \<open>auto simp: own_mappings_def dest: home_step[rotated 2]\<close>)
  qed
  then show ?thesis unfolding own_mappings_def by blast
qed

context Arch begin

lemma own_walk:
  "\<lbrakk> own_mappings aag me s; valid_vspace_objs s; valid_asid_table s; pspace_aligned s;
     pt_walk level bot_level pt_ptr vptr (ptes_of s) = Some (level', pt);
     vs_lookup_table level asid vptr s = Some (level, pt_ptr);
     level \<le> max_pt_level; vptr \<in> user_region; pasObjectAbs aag pt_ptr = me \<rbrakk>
   \<Longrightarrow> pasObjectAbs aag pt = me"
  apply (induct level arbitrary: pt_ptr; clarsimp)
  apply (erule_tac x="pptr_from_pte (the (ptes_of s (level_type level) (pt_slot_offset level pt_ptr vptr)))"
                in meta_allE)
  apply (subst (asm) pt_walk.simps)
  apply (clarsimp simp: obind_def split: if_splits option.splits)
  apply (drule meta_mp)
   apply (erule vs_lookup_table_extend)
    apply (subst pt_walk.simps, clarsimp simp: obind_def)
   apply clarsimp
  apply (erule meta_mp)
  apply (subst (asm) ptes_of_Some)
  apply (frule vs_lookup_table_is_aligned; clarsimp)
  apply (clarsimp simp: own_mappings_def leads_home_def pts_of_Some aobjs_of_Some)
  apply (drule spec, drule spec, drule mp, erule conjI, rule refl)
  apply (clarsimp simp: is_PageTablePTE_def pptr_from_pte_def)
  apply (erule allE, erule mp)
  apply (clarsimp simp: pt_apply_def split: pt.splits)
   apply (rule range_eqI, erule sym)+
  done

lemma root_is_own:
  "\<lbrakk> own_mappings aag me s; kheap s t = Some (TCB tcb); pasObjectAbs aag t = me; tcb_vtable tcb = ArchObjectCap (PageTableCap r k d) \<rbrakk>
   \<Longrightarrow> pasObjectAbs aag r = me"
  unfolding own_mappings_def leads_home_def own_root_def by blast

lemma own_program_access:
  "\<lbrakk> invs s; own_mappings aag me s; pasObjectAbs aag tcb = me; ptable_lift tcb s x = Some ptr;
     auth \<in> vspace_cap_rights_to_auth (ptable_rights tcb s x) (ptable_exec tcb s x) \<rbrakk>
   \<Longrightarrow> (me, auth, pasObjectAbs aag (ptrFromPAddr ptr)) \<in> authority aag s"
  apply (clarsimp simp: ptable_lift_def split: option.splits)
  apply (insert get_vspace_of_thread_asid_or_global_pt)
  apply (erule_tac x=s in meta_allE)
  apply (erule_tac x=tcb in meta_allE)
  apply (cases "get_vspace_of_thread (kheap s) (arch_state s) tcb = global_pt s"; clarsimp)
   apply (frule get_page_info_gpd_kmaps[rotated 3]; fastforce simp: get_page_info_def)
  apply (frule (2) ptr_offset_in_ptr_range)
  apply (frule get_vspace_of_thread_reachable; clarsimp)
  apply (frule vs_lookup_table_vspace)
     apply fastforce+
  apply (clarsimp simp: vspace_for_asid_def entry_for_asid_def pool_for_asid_def entry_for_pool_def)
  apply (clarsimp simp: get_vspace_of_thread_def get_page_info_def ptable_rights_def ptable_exec_def
                        pt_lookup_slot_def
                 split: if_splits option.splits kernel_object.splits cap.splits arch_cap.splits
                        pt_type.splits)
  apply (frule(1) root_is_own, rule refl, assumption)
  apply (clarsimp simp: pt_lookup_slot_from_level_def)
  apply (drule_tac vref'=x in vs_lookup_table_vref_independent, rule order_refl)
  apply (frule own_walk[rotated 4], assumption, rule order_refl, assumption, assumption, assumption, fastforce, fastforce, fastforce)
  apply (drule pt_walk_level)
  apply (drule (1) vs_lookup_table_extend, rule order_refl)
  apply (rename_tac level vref)
  apply (case_tac "level = asid_pool_level", simp add: pt_walk_top)
  apply (frule vs_lookup_table_is_aligned; clarsimp)
  apply (clarsimp simp: pte_info_def split: pte.splits)
  apply (unfold authority_def, rule UnI1, rule UnI1)
  apply (clarsimp simp: auth_graph_map_def state_objs_to_policy_def vspace_for_asid_def)
  apply (drule_tac s="pasObjectAbs aag vref" in sym)
  apply (clarsimp simp: ptes_of_Some pts_of_Some)
  apply (clarsimp simp: pt_apply_def split: pt.splits)
   apply (intro exI conjI sbta_vref | simp add: state_vrefs_def vspace_objs_of_Some)+
   apply (clarsimp simp: vs_refs_aux_def graph_of_def pte_ref2_def)
   apply (rule_tac x="UCAST(64 \<rightarrow> vs_index_len) (pt_index max_pt_level x)" in exI)
   apply (fastforce simp: image_iff ptrFromPAddr_def mult_is_add.mult_ac split: pte.splits)
  apply (intro exI conjI sbta_vref | simp add: state_vrefs_def vspace_objs_of_Some)+
  apply (clarsimp simp: vs_refs_aux_def graph_of_def pte_ref2_def)
  apply (rule_tac x="UCAST(64 \<rightarrow> 9) (pt_index level x)" in exI)
  apply (fastforce simp: image_iff ptrFromPAddr_def mult_is_add.mult_ac split: pte.splits)
  done

end

section \<open>One step of the monitor or of another party\<close>

lemma program_calm:
  assumes "calm aag me p m st" "invs st" "pasObjectAbs aag (cur_thread st) = me"
    and "(me, Types.Write, pasObjectAbs aag p) \<notin> authority aag st"
    and step: "(r, s) \<in> fst (do_user_op uop tc st)"
  shows "underlying_memory (machine_state s) p = m"
proof -
  have home: "own_mappings aag me st" using assms(1) unfolding calm_parts by blast
  have no: "AllowWrite \<notin> ptable_rights (cur_thread st) st va"
    if "ptable_lift (cur_thread st) st va = Some (AARCH64.addrFromPPtr p)" for va
  proof
    assume "AllowWrite \<in> ptable_rights (cur_thread st) st va"
    from Arch.own_program_access[OF assms(2) home assms(3) that write_in_vspace_cap_rights[OF this]] assms(4)
    show False by (simp add: AARCH64.ptrFormPAddr_addFromPPtr)
  qed
  have "\<lbrace>\<lambda>s. s = st\<rbrace> do_user_op uop tc \<lbrace>\<lambda>_ s. underlying_memory (machine_state s) p = m\<rbrace>"
    unfolding do_user_op_def user_memory_update_def device_memory_update_def do_machine_op_def
    apply (wpsimp simp: simpler_modify_def)
    using no assms(1) unfolding calm_def
    by (auto simp: restrict_map_def split: if_splits option.splits)
  from use_valid[OF step this refl] show ?thesis .
qed

lemma machine_only_calm:
  assumes "only_machine st s" "calm aag me p m st" "underlying_memory (machine_state s) p = m"
  shows "calm aag me p m s"
proof -
  obtain x where "s = st\<lparr>machine_state := x\<rparr>" using assms(1) unfolding only_machine_def by blast
  then show ?thesis using assms(2,3) unfolding calm_def by simp
qed

lemma saved_calm: "save_registers tc t \<lbrace>calm aag me p m\<rbrace>"
  by (rule thread_set_calm) simp

text \<open>\<open>R\<close> are the untrusted parties that take turns with the monitor. The rest of \<open>U\<close> does not run.\<close>

lemma fewer_may_go_on: "may_go_on aag U g \<Longrightarrow> R \<subseteq> U \<Longrightarrow> may_go_on aag R g"
  by (cases "(aag, U, g)" rule: may_go_on.cases) (auto simp: may_run_def)

lemma fewer_step: "R \<subseteq> U \<Longrightarrow> untrusted_step aag R \<subseteq> untrusted_step aag U"
  unfolding untrusted_step_def by auto

lemma machine_home: "only_machine st s \<Longrightarrow> own_mappings aag me s = own_mappings aag me st"
  unfolding only_machine_def own_mappings_def by auto

lemma saved_home:
  assumes "(r, s) \<in> fst (save_registers tc t st)" "own_mappings aag me st"
  shows "own_mappings aag me s"
  using registers_saved[OF assms(1)] assms(2) unfolding own_mappings_def by (fastforce split: if_split_asm)

lemma untrusted_step_home:
  assumes step: "(g, g') \<in> untrusted_step aag R" and go: "may_go_on aag R g" and me: "me \<notin> R"
    and home: "own_mappings aag me (snd (fst g))"
  shows "own_mappings aag me (snd (fst g'))"
proof -
  obtain tc s k e tc' s' k' e' where g: "g = ((tc, s), k, e)" "g' = ((tc', s'), k', e')" by (metis prod.exhaust)
  note c = home[unfolded g fst_conv snd_conv]
  have "own_mappings aag me s'"
    using step[unfolded g] go[unfolded g]
  proof (cases rule: step_cases)
    case (enter u ev s1 r r1)
    have "integrity (for_state (running aag u) s1) {} s1 s'"
      using use_valid[OF enter(3) kernel_entry_integrity] may_run_may_enter[OF enter(4,1,5)] by blast
    then have "own_mappings (for_state (running aag u) s1) me s'"
      by (rule home_kept) (use enter(1) me saved_home[OF enter(2) c] in \<open>auto simp: home_same\<close>)
    then show ?thesis by (simp add: home_same)
  next
    case (compute u uop r)
    have "only_machine s s'" by (rule use_valid[OF compute(4) program_only_machine]) (rule only_machine_refl)
    with c show ?thesis by (simp add: machine_home)
  next
    case (interrupt r)
    have "only_machine s s'" by (rule use_valid[OF interrupt(1) irq_only_machine]) (rule only_machine_refl)
    with c show ?thesis by (simp add: machine_home)
  qed
  then show ?thesis by (simp add: g)
qed

lemma untrusted_step_calm:
  assumes step: "(g, g') \<in> untrusted_step aag R" and go: "may_go_on aag R g"
    and reach: "out_of_reach aag W (snd (fst g)) p" and W: "R \<subseteq> W" and me: "me \<notin> R"
    and calm: "calm aag me p m (snd (fst g))"
  shows "calm aag me p m (snd (fst g'))"
proof -
  obtain tc s k e tc' s' k' e' where g: "g = ((tc, s), k, e)" "g' = ((tc', s'), k', e')" by (metis prod.exhaust)
  note after = step_out_of_reach[OF step go reach W, unfolded g fst_conv snd_conv]
  note c = calm[unfolded g fst_conv snd_conv]
  have memory: "underlying_memory (machine_state s') p = m" using after c unfolding calm_def by simp
  have "own_mappings aag me s'"
    using untrusted_step_home[OF step go me] c unfolding calm_parts g by simp
  then show ?thesis using after memory unfolding calm_parts g by (simp add: out_of_reach_def)
qed

lemma planned_step_calm:
  assumes step: "(g, g') \<in> planned_step aag use mt" and go: "may_go_on aag U g"
    and plan: "on_plan aag U use cn bits mt (snd (fst g))" and some: "U \<noteq> {}"
    and reach: "out_of_reach aag W (snd (fst g)) p" and W: "pasObjectAbs aag mt \<in> W" "pasObjectAbs aag cn \<in> W"
    and calm: "calm aag (pasObjectAbs aag mt) p m (snd (fst g))"
  shows "calm aag (pasObjectAbs aag mt) p m (snd (fst g'))" and "out_of_reach aag W (snd (fst g')) p"
proof -
  let ?me = "pasObjectAbs aag mt"
  obtain tc s k e tc' s' k' e' where g: "g = ((tc, s), k, e)" "g' = ((tc', s'), k', e')" by (metis prod.exhaust)
  obtain u where u: "u \<in> U" using some by blast
  have ok: "may_run aag U s" and plan': "on_plan aag U use cn bits mt s" and c: "calm aag ?me p m s"
    and p: "out_of_reach aag W s p" using go plan calm reach g by simp_all
  then have inv: "invs s" by (simp add: may_run_def)
  obtain uop where uop: "(((tc, s), k, e), ((tc', s'), k', e')) \<in> Step (ADT_A uop) ()"
    and mt: "ct_running s \<Longrightarrow> cur_thread s = mt"
    and entry: "\<And>ev r s1. k = KernelMode \<Longrightarrow> e = Some ev \<Longrightarrow> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)
          \<Longrightarrow> no_vcpu_active (arch_state s1)
            \<and> (ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1))"
    using step unfolding planned_step_def g by auto
  have "calm aag ?me p m s' \<and> out_of_reach aag W s' p"
    using uop go[unfolded g(1)]
  proof (cases rule: step_shape)
    case (enter ev r1 s1 r)
    note now = entry[OF enter(1,2,4)]
    note saved = saved_may_run[OF ok u enter(4)] saved_on_plan[OF plan' ok u enter(4)]
    have p1: "out_of_reach aag W s1 p" using saved_out_of_reach[OF ok u enter(4) p] by blast
    have c1: "calm aag ?me p m s1" by (rule use_valid[OF enter(4) saved_calm c])
    have run: "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s1" "ct_running s1 \<Longrightarrow> cur_thread s1 = mt" using enter(3) saved(1) mt by auto
    have run1: "may_run aag U s1" using saved(1) by blast
    note facts = u run1 saved(2) enter(5) run conjunct1[OF now] conjunct2[OF now]
    have c2: "calm aag ?me p m s'" by (rule monitor_entry_calm[OF facts c1])
    let ?V = "W \<times> {Types.Write} \<times> {pasObjectAbs aag p}"
    have "keeps_out ?V x a y" if "(x, a, y) \<in> authority aag s'" for x a y
      by (rule monitor_entry_within[OF facts _ _ _ _ that]) (use p1 W(2) in \<open>auto simp: out_of_reach_def\<close>)
    then have "out_of_reach aag W s' p" using c2 p unfolding out_of_reach_def calm_parts by blast
    then show ?thesis using c2 by blast
  next
    case machine
    have "underlying_memory (machine_state s') p = m" using machine(2)
    proof (elim disjE exE conjE)
      fix r assume r: "ct_running s" "(r, s') \<in> fst (do_user_op uop tc s)"
      show ?thesis by (rule program_calm[OF c inv _ _ r(2)]) (use mt[OF r(1)] p W(1) in \<open>auto simp: out_of_reach_def\<close>)
    next
      fix r assume "(r, s') \<in> fst (check_active_irq s)"
      from irq_may_run[OF ok this] c show ?thesis unfolding calm_def by simp
    qed
    from machine_only_calm[OF machine(1) c this] machine_out_of_reach[OF machine(1) p] show ?thesis by blast
  qed
  then show "calm aag ?me p m (snd (fst g'))" "out_of_reach aag W (snd (fst g')) p" by (simp_all add: g)
qed

section \<open>Memory over runs that include the monitor\<close>

text \<open>
  The parties in \<open>R\<close> and the monitor take turns, in any order. Memory stays the same if none of them
  owns it, none of them has the right to write to it, and it is no thread's message buffer. So
  what the monitor does for one domain does not change the memory of another.
\<close>

theorem planned_run_memory_unchanged:
  assumes run: "(((tc, s), k, e), ((tc', s'), k', e')) \<in> (untrusted_step aag R \<union> planned_step aag use mt)\<^sup>*"
    and start: "R \<subseteq> U" "U \<noteq> {}" "may_go_on aag U ((tc, s), k, e)" "on_plan aag U use cn bits mt s"
    and own: "own_mappings aag (pasObjectAbs aag mt) s"
    and reach: "out_of_reach aag (R \<union> {pasObjectAbs aag mt, pasObjectAbs aag cn}) s p"
  shows "underlying_memory (machine_state s') p = underlying_memory (machine_state s) p"
proof -
  let ?me = "pasObjectAbs aag mt" and ?m = "underlying_memory (machine_state s) p"
  let ?W = "R \<union> {?me, pasObjectAbs aag cn}"
  have me: "?me \<notin> R" using start(1,4) unfolding on_plan_def by blast
  have "may_go_on aag U g \<and> on_plan aag U use cn bits mt (snd (fst g)) \<and> out_of_reach aag ?W (snd (fst g)) p
      \<and> calm aag ?me p ?m (snd (fst g))"
    if "(((tc, s), k, e), g) \<in> (untrusted_step aag R \<union> planned_step aag use mt)\<^sup>*" for g
    using that
  proof (induction rule: rtrancl_induct)
    case base
    show ?case using start(3,4) own reach unfolding calm_parts by (auto simp: out_of_reach_def)
  next
    case (step g1 g2)
    then have go: "may_go_on aag U g1" and plan: "on_plan aag U use cn bits mt (snd (fst g1))"
      and p: "out_of_reach aag ?W (snd (fst g1)) p" and c: "calm aag ?me p ?m (snd (fst g1))" by blast+
    have "(g1, g2) \<in> (untrusted_step aag U \<union> planned_step aag use mt)\<^sup>*"
      using step.hyps(2) fewer_step[OF start(1), of aag] by blast
    note next' = planned_run_keeps_plan[OF this go plan start(2)]
    from step.hyps(2) show ?case
    proof
      assume s: "(g1, g2) \<in> untrusted_step aag R"
      note go' = fewer_may_go_on[OF go start(1)]
      show ?thesis using next' step_out_of_reach[OF s go' p] untrusted_step_calm[OF s go' p _ me c] by blast
    next
      assume s: "(g1, g2) \<in> planned_step aag use mt"
      show ?thesis using next' planned_step_calm[OF s go plan start(2) p _ _ c] by blast
    qed
  qed
  from this[OF run] show ?thesis unfolding calm_def by simp
qed

section \<open>Capabilities over runs that include the monitor\<close>

text \<open>
  \<open>settled use cn bits slot c c'\<close> says what may become of a capability \<open>c\<close> in a slot that is not
  among those that the monitor refills. It stays, except that a page may be mapped elsewhere, and
  that a reply capability, or a channel that the plan does not need, may be deleted.
\<close>

definition settled :: "(cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> nat \<Rightarrow> cslot_ptr \<Rightarrow> cap \<Rightarrow> cap \<Rightarrow> bool" where
  "settled use cn bits slot c c' \<longleftrightarrow> c' = c \<or> same_frame c c'
     \<or> c' = NullCap \<and> (reply_cap c \<or> channel_cap c \<and> slot \<notin> needed use cn bits)"

lemma settled_trans: "settled use cn bits slot a b \<Longrightarrow> settled use cn bits slot b c \<Longrightarrow> settled use cn bits slot a c"
  using frame_kinds[of a b] frame_kinds[of b c] unfolding settled_def
  by (auto simp: reply_cap_def frame_cap_def intro: frame_trans)

lemma becomes_settled:
  "may_become aag C M (needed use cn bits) slot (Some c) new \<Longrightarrow> slot \<notin> M \<Longrightarrow> \<exists>c'. new = Some c' \<and> settled use cn bits slot c c'"
  unfolding may_become_def settled_def by auto

lemma changing_in_monitor:
  assumes "on_plan aag U use cn bits mt s" "changing_slot use cn bits s (cn, i)"
  shows "\<exists>p. use p = Spare \<and> i = place bits p"
  using assms unfolding on_plan_def slots_planned_def changing_slot_def domain_cnodes_def by blast

lemma same_changing:
  assumes plan: "on_plan aag U use cn bits mt s" "on_plan aag U use cn bits mt s'"
    and slots: "\<And>i. \<not> changing_slot use cn bits s (cn, i)
      \<Longrightarrow> may_become aag C {} (needed use cn bits) (cn, i) (caps_of_state s (cn, i)) (caps_of_state s' (cn, i))"
  shows "changing_slot use cn bits s' slot = changing_slot use cn bits s slot"
proof -
  have "caps_of_state s' (cn, i) = Some (CNodeCap x b g) \<longleftrightarrow> caps_of_state s (cn, i) = Some (CNodeCap x b g)" for i x b g
  proof (cases "changing_slot use cn bits s (cn, i)")
    case True
    then have "changing_slot use cn bits s' (cn, i)" using changing_in_monitor[OF plan(1)] unfolding changing_slot_def by blast
    then show ?thesis
      using True changing_holds_channel[of aag U _ use cn bits mt _ "(cn, i)"] plan unfolding on_plan_def by fastforce
  next
    case False
    from slots[OF this] show ?thesis unfolding may_become_def by (auto simp: reply_cap_def same_frame_def)
  qed
  then show ?thesis unfolding changing_slot_def by simp
qed

lemma saved_view:
  "(r, s1) \<in> fst (save_registers tc t s) \<Longrightarrow> view s1 = view s"
  using use_valid[of r s1 "save_registers tc t" s "\<lambda>s'. view s' = view s" "\<lambda>_ s'. view s' = view s"]
    thread_set_view[where f="\<lambda>tcb. tcb\<lparr>tcb_arch := arch_tcb_context_set tc (tcb_arch tcb)\<rparr>" and Q="\<lambda>v. v = view s" and t=t]
  by (simp add: ran_tcb_cap_cases)

lemma machine_view_same: "only_machine s s' \<Longrightarrow> view s' = view s"
  unfolding only_machine_def by auto

lemma step_slots:
  assumes step: "(g, g') \<in> untrusted_step aag R \<union> planned_step aag use mt" and go: "may_go_on aag U g"
    and plan: "on_plan aag U use cn bits mt (snd (fst g))" and U: "R \<subseteq> U" "U \<noteq> {}"
    and q: "pasObjectAbs aag q \<notin> R" "\<not> tcb_at q (snd (fst g))" "\<not> changing_slot use cn bits (snd (fst g)) (q, i)"
  shows "\<exists>C. may_become aag C {} (needed use cn bits) (q, i) (caps_of_state (snd (fst g)) (q, i)) (caps_of_state (snd (fst g')) (q, i))"
    and "\<not> tcb_at q (snd (fst g'))"
proof -
  obtain tc s k e tc' s' k' e' where g: "g = ((tc, s), k, e)" "g' = ((tc', s'), k', e')" by (metis prod.exhaust)
  let ?N = "needed use cn bits"
  have ok: "may_run aag U s" and plan': "on_plan aag U use cn bits mt s" and t: "\<not> tcb_at q s"
    and still: "\<not> changing_slot use cn bits s (q, i)" using go plan q g by simp_all
  have parts: "caps_of_state y = caps_of_state x" "tcb_at q y = tcb_at q x" "changing_slot use cn bits y = changing_slot use cn bits x"
    if "view y = view x" for x y
  proof -
    show a: "caps_of_state y = caps_of_state x" using that by (simp add: view_def)
    show "tcb_at q y = tcb_at q x" using that by (auto simp: view_def dest: fun_cong[where x=q])
    show "changing_slot use cn bits y = changing_slot use cn bits x" unfolding changing_slot_def a by (rule refl)
  qed
  have same: "may_become aag C {} ?N (q, i) (caps_of_state s (q, i)) (caps_of_state s' (q, i)) \<and> \<not> tcb_at q s'"
    if "view s' = view s" for C
    using parts[OF that] t by (simp add: may_become_def)
  have "(\<exists>C. may_become aag C {} ?N (q, i) (caps_of_state s (q, i)) (caps_of_state s' (q, i))) \<and> \<not> tcb_at q s'"
    using step
  proof
    assume "(g, g') \<in> untrusted_step aag R"
    from this[unfolded g] fewer_may_go_on[OF go U(1), unfolded g(1)] show ?thesis
    proof (cases rule: step_cases)
      case (enter u ev s1 r r1)
      note v = parts[OF saved_view[OF enter(2)]]
      have int: "integrity (for_state (running aag u) s1) {} s1 s'"
        using use_valid[OF enter(3) kernel_entry_integrity] may_run_may_enter[OF enter(4,1,5)] by blast
      have "\<not> is_subject (for_state (running aag u) s1) q" using q(1) enter(1) by auto
      note k = objects_kept[OF int this]
      have "may_run aag R s'" by (rule kernel_entry_keeps_rules[OF enter(1,4,5,3)])
      then have objs: "valid_objs s1" "valid_objs s'" using enter(4) by (auto simp: may_run_def)
      have "\<not> tcb_at q s1" using t v(2) by simp
      then have "watched (\<lambda>p. tcb_at p s1) (q, i)" by (simp add: watched_def)
      from object_kept_caps[OF k this objs, where M="{}" and N="?N"] show ?thesis
        using object_kept_threads[OF k] \<open>\<not> tcb_at q s1\<close> unfolding v(1) by blast
    next
      case (compute u uop r)
      have "only_machine s s'" by (rule use_valid[OF compute(4) program_only_machine]) (rule only_machine_refl)
      from same[OF machine_view_same[OF this]] show ?thesis by blast
    next
      case (interrupt r)
      have "only_machine s s'" by (rule use_valid[OF interrupt(1) irq_only_machine]) (rule only_machine_refl)
      from same[OF machine_view_same[OF this]] show ?thesis by blast
    qed
  next
    assume "(g, g') \<in> planned_step aag use mt"
    then obtain uop where uop: "(((tc, s), k, e), ((tc', s'), k', e')) \<in> Step (ADT_A uop) ()"
      and mt: "ct_running s \<Longrightarrow> cur_thread s = mt"
      and entry: "\<And>ev r s1. k = KernelMode \<Longrightarrow> e = Some ev \<Longrightarrow> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)
            \<Longrightarrow> no_vcpu_active (arch_state s1)
              \<and> (ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1))"
      unfolding planned_step_def g by auto
    obtain u where u: "u \<in> U" using U(2) by blast
    from uop go[unfolded g(1)] show ?thesis
    proof (cases rule: step_shape)
      case (enter ev r1 s1 r)
      note now = entry[OF enter(1,2,4)]
      note saved = saved_may_run[OF ok u enter(4)] saved_on_plan[OF plan' ok u enter(4)]
      note v = parts[OF saved_view[OF enter(4)]]
      have run: "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s1" "ct_running s1 \<Longrightarrow> cur_thread s1 = mt" using enter(3) saved(1) mt by auto
      have "may_run aag U s1" using saved(1) by blast
      note stays = planned_entry_on_plan(3)[OF u this saved(2) enter(5) run conjunct1[OF now] conjunct2[OF now]]
      have T: "(\<lambda>p. tcb_at p s') = (\<lambda>p. tcb_at p s1)" using stays unfolding kept_view_def view_def by simp
      have "watched (\<lambda>p. tcb_at p s1) (q, i)" using t v(2) by (simp add: watched_def)
      then have "may_become aag (channels aag U s1) {slot. changing_slot use cn bits s1 slot} ?N (q, i)
          (caps_of_state s1 (q, i)) (caps_of_state s' (q, i))"
        using stays unfolding kept_view_def view_def by simp
      then have "may_become aag (channels aag U s1) {} ?N (q, i) (caps_of_state s (q, i)) (caps_of_state s' (q, i))"
        using still unfolding v(1,3) may_become_def by blast
      moreover have "\<not> tcb_at q s'" using fun_cong[OF T, of q] t v(2) by simp
      ultimately show ?thesis by blast
    next
      case machine
      from same[OF machine_view_same[OF machine(1)]] show ?thesis by blast
    qed
  qed
  then show "\<exists>C. may_become aag C {} ?N (q, i) (caps_of_state (snd (fst g)) (q, i)) (caps_of_state (snd (fst g')) (q, i))"
    "\<not> tcb_at q (snd (fst g'))" by (auto simp: g)
qed

text \<open>
  The second result. In a CNode of a party that does not run, the monitor's own included, every
  slot that the plan does not let the monitor refill keeps its capability, up to \<open>settled\<close>. An
  empty slot stays empty.
\<close>

theorem planned_run_capabilities_unchanged:
  assumes run: "(((tc, s), k, e), ((tc', s'), k', e')) \<in> (untrusted_step aag R \<union> planned_step aag use mt)\<^sup>*"
    and start: "R \<subseteq> U" "U \<noteq> {}" "may_go_on aag U ((tc, s), k, e)" "on_plan aag U use cn bits mt s"
    and slot: "pasObjectAbs aag q \<notin> R" "\<not> tcb_at q s" "\<not> changing_slot use cn bits s (q, i)"
      "caps_of_state s (q, i) = Some c"
  shows "\<exists>c'. caps_of_state s' (q, i) = Some c' \<and> settled use cn bits (q, i) c c'"
proof -
  have "may_go_on aag U g \<and> on_plan aag U use cn bits mt (snd (fst g)) \<and> \<not> tcb_at q (snd (fst g))
      \<and> changing_slot use cn bits (snd (fst g)) = changing_slot use cn bits s
      \<and> (\<exists>c'. caps_of_state (snd (fst g)) (q, i) = Some c' \<and> settled use cn bits (q, i) c c')"
    if "(((tc, s), k, e), g) \<in> (untrusted_step aag R \<union> planned_step aag use mt)\<^sup>*" for g
    using that
  proof (induction rule: rtrancl_induct)
    case base
    show ?case using start(3,4) slot by (auto simp: settled_def)
  next
    case (step g1 g2)
    then obtain c1 where go: "may_go_on aag U g1" and plan: "on_plan aag U use cn bits mt (snd (fst g1))"
      and t: "\<not> tcb_at q (snd (fst g1))" and ch: "changing_slot use cn bits (snd (fst g1)) = changing_slot use cn bits s"
      and c1: "caps_of_state (snd (fst g1)) (q, i) = Some c1" "settled use cn bits (q, i) c c1" by blast
    have "(g1, g2) \<in> (untrusted_step aag U \<union> planned_step aag use mt)\<^sup>*"
      using step.hyps(2) fewer_step[OF start(1), of aag] by blast
    note next' = planned_run_keeps_plan[OF this go plan start(2)]
    have cn: "pasObjectAbs aag cn \<notin> R" "\<not> tcb_at cn (snd (fst g1))"
    proof -
      have inv: "invs (snd (fst g1))" using go by (cases "(aag, U, g1)" rule: may_go_on.cases) (auto simp: may_run_def)
      have p: "pasObjectAbs aag cn \<notin> U" "caps_of_state (snd (fst g1)) (mt, tcb_cnode_index 0) = Some (own_cspace cn bits)"
        using plan unfolding on_plan_def slots_planned_def by blast+
      show "pasObjectAbs aag cn \<notin> R" using p(1) start(1) by blast
      show "\<not> tcb_at cn (snd (fst g1))" by (rule cnode_not_thread[OF inv p(2)[unfolded own_cspace_def]])
    qed
    have "changing_slot use cn bits (snd (fst g2)) slot = changing_slot use cn bits (snd (fst g1)) slot" for slot
    proof (rule same_changing[OF plan conjunct2[OF next'], where C="{}"])
      fix j assume "\<not> changing_slot use cn bits (snd (fst g1)) (cn, j)"
      from step_slots(1)[OF step.hyps(2) go plan start(1,2) cn this]
      show "may_become aag {} {} (needed use cn bits) (cn, j) (caps_of_state (snd (fst g1)) (cn, j)) (caps_of_state (snd (fst g2)) (cn, j))"
        unfolding may_become_def by blast
    qed
    then have same: "changing_slot use cn bits (snd (fst g2)) = changing_slot use cn bits s" using ch by auto
    note now = step_slots[OF step.hyps(2) go plan start(1,2) slot(1) t, of i, unfolded ch, OF slot(3)]
    from now(1) obtain c2 where "caps_of_state (snd (fst g2)) (q, i) = Some c2" "settled use cn bits (q, i) c1 c2"
      using becomes_settled[where M="{}" and slot="(q, i)"] unfolding c1(1) by blast
    then show ?case using next' same now(2) settled_trans[OF c1(2)] by blast
  qed
  from this[OF run] show ?thesis by simp
qed

section \<open>The same through seL4's library\<close>

lemma library_run_planned:
  "x \<in> (untrusted_step aag R \<union> library_step aag use mt ubuf)\<^sup>* \<Longrightarrow> x \<in> (untrusted_step aag R \<union> planned_step aag use mt)\<^sup>*"
  using rtrancl_mono[of "untrusted_step aag R \<union> library_step aag use mt ubuf" "untrusted_step aag R \<union> planned_step aag use mt"]
    library_step_planned[of aag use mt ubuf] by blast

corollary library_run_memory_unchanged:
  assumes "(((tc, s), k, e), ((tc', s'), k', e')) \<in> (untrusted_step aag R \<union> library_step aag use mt ubuf)\<^sup>*"
    and "R \<subseteq> U" "U \<noteq> {}" "may_go_on aag U ((tc, s), k, e)" "on_plan aag U use cn bits mt s"
    and "own_mappings aag (pasObjectAbs aag mt) s"
    and "out_of_reach aag (R \<union> {pasObjectAbs aag mt, pasObjectAbs aag cn}) s p"
  shows "underlying_memory (machine_state s') p = underlying_memory (machine_state s) p"
  by (rule planned_run_memory_unchanged[OF library_run_planned[OF assms(1)] assms(2-7)])

corollary library_run_capabilities_unchanged:
  assumes "(((tc, s), k, e), ((tc', s'), k', e')) \<in> (untrusted_step aag R \<union> library_step aag use mt ubuf)\<^sup>*"
    and "R \<subseteq> U" "U \<noteq> {}" "may_go_on aag U ((tc, s), k, e)" "on_plan aag U use cn bits mt s"
    and "pasObjectAbs aag q \<notin> R" "\<not> tcb_at q s" "\<not> changing_slot use cn bits s (q, i)"
      "caps_of_state s (q, i) = Some c"
  shows "\<exists>c'. caps_of_state s' (q, i) = Some c' \<and> settled use cn bits (q, i) c c'"
  by (rule planned_run_capabilities_unchanged[OF library_run_planned[OF assms(1)] assms(2-9)])

section \<open>The conditions can hold\<close>

context Arch begin

lemma writable_page:
  assumes "(q, x, y, Types.Write) \<in> state_vrefs agent_at_work r"
  shows "r = agent_table \<and> q \<in> ptr_range agent_page 30"
proof -
  from assms obtain lvl ao bot asid vref where l: "vs_lookup_table bot asid vref agent_at_work = Some (lvl, r)"
    and ao: "kheap agent_at_work r = Some (ArchObj ao)" and w: "(q, x, y, Types.Write) \<in> vs_refs_aux lvl ao"
    unfolding state_vrefs_def by (auto simp: vspace_objs_of_Some aobjs_of_Some)
  have small: "pt_bits_left 2 = 30" by (simp add: pt_bits_left_def bit_simps levels asid_pool_level_def level_type_def size_bit1_def)
  from every_lookup[OF l] show ?thesis
  proof (elim disjE conjE)
    assume "r = pool"
    then show ?thesis using ao w by (auto simp: vs_refs_aux_def)
  next
    assume "r = agent_root"
    then show ?thesis using ao w
      by (auto simp: vs_refs_aux_def root_table_def pte_ref2_def graph_of_def split: if_split_asm)
  next
    assume "lvl = 2" "r = agent_table"
    then show ?thesis using ao w
      by (auto simp: vs_refs_aux_def second_table_def pte_ref2_def graph_of_def small split: if_split_asm)
  qed
qed

text \<open>
  In the example state there is a right to write only to what belongs to the agent or the monitor. So
  what belongs to anyone but the agent and the monitor is out of reach for both.
\<close>

lemma only_own_writes:
  assumes "(x, Types.Write, y) \<in> authority example agent_at_work"
  shows "y \<in> {Agent, Monitor}"
proof -
  have page: "belongs_to q = Agent" if "q \<in> ptr_range agent_page 30" for q
    using that by (simp add: belongs_to_def)
  have buffer: "belongs_to q = Agent" if "q \<in> ptr_range monitor_buffer 12" "belongs_to q \<noteq> Monitor" for q
    using that by (simp add: belongs_to_def split: if_split_asm)
  have "belongs_to q \<in> {Agent, Monitor}" if "(r, Types.Write, q) \<in> state_objs_to_policy agent_at_work" for r q
    using that unfolding state_objs_to_policy_def
  proof (cases rule: state_bits_to_policy.cases)
    case (sbta_caps ptr cap)
    then show ?thesis using every_cap[of ptr cap] page buffer
      by (auto simp: cap_defs cap_auth_conferred_def arch_cap_auth_conferred_def cap_rights_to_auth_def
          reply_cap_rights_to_auth_def vspace_cap_rights_to_auth_def vm_read_only_def sizes pageBits_def ptTranslationBits_def
          split: if_split_asm)
  next
    case sbta_ts
    then obtain tcb where "kheap agent_at_work r = Some (TCB tcb)" "(q, Types.Write) \<in> tcb_st_to_auth (tcb_state tcb)"
      using ts_auth by blast
    then show ?thesis
      by (auto simp: agent_tcb_def monitor_tcb_def default_tcb_def init_idle_tcb_def
          dest!: init_kheap_TCB elim!: heap_cases objects_cases)
  next
    case (sbta_vref a b)
    then show ?thesis using page writable_page by blast
  qed simp_all
  moreover have "(x, Types.Write, y) \<notin> state_asids_to_policy example agent_at_work"
    unfolding state_asids_to_policy_arch_def
    by (auto elim!: state_asids_to_policy_aux.cases dest!: writable_page split: if_split_asm)
  moreover have "(x, Types.Write, y) \<notin> state_irqs_to_policy example agent_at_work"
    using irqs_auth[of x Types.Write y example agent_at_work] by blast
  ultimately show ?thesis using assms by (auto simp: authority_def auth_graph_map_def)
qed

lemma example_out_of_reach:
  assumes "belongs_to p \<notin> {Agent, Monitor}"
  shows "out_of_reach example {Agent, Monitor} agent_at_work p"
proof -
  have "p \<notin> auth_ipc_buffers agent_at_work t" for t
    using buffer_authority[of p agent_at_work t example] valid_objs only_own_writes assms by auto
  then show ?thesis unfolding out_of_reach_def using assms only_own_writes by auto
qed

lemma example_home: "own_mappings example Monitor agent_at_work"
  unfolding own_mappings_def
  by (auto dest: old_belongs elim!: heap_cases objects_cases simp: leads_home_def own_root_def no_vcpu_def monitor_tcb_def
           default_tcb_def default_arch_tcb_def)

theorem monitor_bounds_witness:
  "may_go_on example {Agent} ((tc, agent_at_work), UserMode, None)
   \<and> on_plan example {Agent} example_use monitor_cnode 4 monitor_thread agent_at_work
   \<and> own_mappings example (pasObjectAbs example monitor_thread) agent_at_work
   \<and> out_of_reach example ({Agent} \<union> {pasObjectAbs example monitor_thread, pasObjectAbs example monitor_cnode})
       agent_at_work endpoint
   \<and> \<not> tcb_at monitor_cnode agent_at_work
   \<and> \<not> changing_slot example_use monitor_cnode 4 agent_at_work (monitor_cnode, [False, False, True, True])
   \<and> caps_of_state agent_at_work (monitor_cnode, [False, False, True, True]) = Some (ThreadCap agent_thread)"
proof -
  have "\<not> changing_slot example_use monitor_cnode 4 agent_at_work (monitor_cnode, [False, False, True, True])"
    by (auto simp: changing_slot_def example_use_def example_places monitor_slots split: if_split_asm)
  moreover have "\<not> tcb_at monitor_cnode agent_at_work" by (simp add: obj_at_def is_tcb)
  ultimately show ?thesis
    using planned_run_witness example_home example_out_of_reach[of endpoint] monitor_slots(4)
    by (simp add: insert_commute)
qed

end

end
