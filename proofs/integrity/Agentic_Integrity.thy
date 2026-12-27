(*
 * seL4's integrity theorem for one kernel entry by an untrusted party. For issue 46.
 *)

theory Agentic_Integrity
  imports "Access.ArchADT_AC" "Agentic_seL4.Agentic_Integrity_Policy"
begin

text \<open>
  \<open>Agentic_Integrity_Policy\<close> copies two definitions from l4v and shows that three rules about
  what the parties hold are enough for a policy. This theory imports l4v instead. It shows that
  the copy says the same as the original, and that the policy suits every kernel state in which
  the rules hold. seL4's own theorem then bounds what one kernel entry changes.

  Both theories define \<open>auth\<close> and \<open>policy_wellformed\<close>, so the names here are qualified:
  l4v's are in \<open>Types\<close> and \<open>Access\<close>.
\<close>

section \<open>The copied definitions agree with l4v\<close>

fun copied :: "Types.auth \<Rightarrow> Agentic_Integrity_Policy.auth" where
  "copied Types.Control = Agentic_Integrity_Policy.Control"
| "copied Types.Receive = Agentic_Integrity_Policy.Receive"
| "copied Types.SyncSend = Agentic_Integrity_Policy.SyncSend"
| "copied Types.Notify = Agentic_Integrity_Policy.Notify"
| "copied Types.Reset = Agentic_Integrity_Policy.Reset"
| "copied Types.Grant = Agentic_Integrity_Policy.Grant"
| "copied Types.Call = Agentic_Integrity_Policy.Call"
| "copied Types.Reply = Agentic_Integrity_Policy.Reply"
| "copied Types.Write = Agentic_Integrity_Policy.Write"
| "copied Types.Read = Agentic_Integrity_Policy.Read"
| "copied Types.DeleteDerived = Agentic_Integrity_Policy.DeleteDerived"
| "copied (AAuth a) = Agentic_Integrity_Policy.ASIDPoolMapsASID"

lemma copied_inj: "copied a = copied b \<longleftrightarrow> a = b"
  by (cases a; cases b; simp; metis arch_auth.exhaust)

lemma copied_surj: "\<exists>a. copied a = b"
proof (cases b)
  case ASIDPoolMapsASID
  then show ?thesis using copied.simps(12) by blast
qed (use copied.simps in blast)+

definition to_copy :: "'l auth_graph \<Rightarrow> 'l graph" where
  "to_copy g = {(x, copied a, y) | x a y. (x, a, y) \<in> g}"

definition from_copy :: "'l graph \<Rightarrow> 'l auth_graph" where
  "from_copy g = {(x, a, y). (x, copied a, y) \<in> g}"

lemma in_from_copy: "(x, a, y) \<in> from_copy g \<longleftrightarrow> (x, copied a, y) \<in> g"
  by (simp add: from_copy_def)

lemma in_to_copy: "(x, copied a, y) \<in> to_copy g \<longleftrightarrow> (x, a, y) \<in> g"
  by (auto simp: to_copy_def copied_inj)

lemma from_to_copy: "from_copy (to_copy g) = g"
  by (auto simp: in_from_copy in_to_copy)

theorem copied_policy_wellformed:
  "Access.policy_wellformed (from_copy g) maySendIrqs irqs agent
   \<longleftrightarrow> Agentic_Integrity_Policy.policy_wellformed g maySendIrqs irqs agent"
proof -
  have own: "(\<forall>a. (agent, copied a, agent) \<in> g) \<longleftrightarrow> (\<forall>b. (agent, b, agent) \<in> g)"
    by (metis copied_surj)
  show ?thesis
    unfolding Access.policy_wellformed_def Agentic_Integrity_Policy.policy_wellformed_def
      in_from_copy own copied.simps
    by (rule refl)
qed

section \<open>The policy for a kernel state\<close>

text \<open>
  \<open>aag\<close> says which party each object, address space and interrupt belongs to, and who runs.
  \<open>authority aag s\<close> is all the authority that l4v reads from the state \<open>s\<close>: from capabilities,
  threads, page tables, derivations, address spaces and interrupts. It does not depend on the
  policy in \<open>aag\<close>.
\<close>

definition authority :: "'a PAS \<Rightarrow> det_state \<Rightarrow> 'a auth_graph" where
  "authority aag s = auth_graph_map (pasObjectAbs aag) (state_objs_to_policy s)
     \<union> state_asids_to_policy aag s \<union> state_irqs_to_policy aag s"

definition state_policy :: "'a PAS \<Rightarrow> det_state \<Rightarrow> 'a auth_graph" where
  "state_policy aag s = from_copy
     (policy (to_copy (authority aag s)) (range (pasIRQAbs aag)) (pasSubject aag))"

definition for_state :: "'a PAS \<Rightarrow> det_state \<Rightarrow> 'a PAS" where
  "for_state aag s = aag\<lparr>pasPolicy := state_policy aag s\<rparr>"

definition state_keeps_rules :: "'a PAS \<Rightarrow> det_state \<Rightarrow> bool" where
  "state_keeps_rules aag s \<longleftrightarrow> keeps_rules (to_copy (authority aag s)) (pasSubject aag)"

lemma for_state_simps [simp]:
  "pasObjectAbs (for_state aag s) = pasObjectAbs aag"
  "pasASIDAbs (for_state aag s) = pasASIDAbs aag"
  "pasIRQAbs (for_state aag s) = pasIRQAbs aag"
  "pasSubject (for_state aag s) = pasSubject aag"
  "pasMayActivate (for_state aag s) = pasMayActivate aag"
  "pasMayEditReadyQueues (for_state aag s) = pasMayEditReadyQueues aag"
  "pasMaySendIrqs (for_state aag s) = pasMaySendIrqs aag"
  "pasDomainAbs (for_state aag s) = pasDomainAbs aag"
  "pasPolicy (for_state aag s) = state_policy aag s"
  by (simp_all add: for_state_def)

lemma asids_for_state: "state_asids_to_policy (for_state aag s) t = state_asids_to_policy aag t"
  by (auto simp: AARCH64.state_asids_to_policy_arch_def AARCH64.state_asids_to_policy_aux.simps)

lemma irqs_for_state: "state_irqs_to_policy (for_state aag s) t = state_irqs_to_policy aag t"
  by (auto simp: state_irqs_to_policy_aux.simps)

lemma authority_in_state_policy: "authority aag s \<subseteq> state_policy aag s"
  by (auto simp: state_policy_def in_from_copy intro!: policy.held in_to_copy[THEN iffD2])

theorem state_policy_wellformed:
  assumes "state_keeps_rules aag s"
  shows "pas_wellformed (for_state aag s)"
  using policy_is_wellformed[OF assms[unfolded state_keeps_rules_def]]
  by (simp add: state_policy_def copied_policy_wellformed)

text \<open>The other two conditions are about how the parties are named: an interrupt belongs with
  the object that stores its handler, and each thread runs in a scheduler domain of its party.\<close>

theorem state_policy_refined:
  assumes "state_keeps_rules aag s" "irq_map_wellformed aag s" "tcb_domain_map_wellformed aag s"
  shows "pas_refined (for_state aag s) s"
proof -
  have "irq_map_wellformed (for_state aag s) s" "tcb_domain_map_wellformed (for_state aag s) s"
    using assms(2,3) by (simp_all add: irq_map_wellformed_aux_def tcb_domain_map_wellformed_aux_def)
  then show ?thesis
    using state_policy_wellformed[OF assms(1)] authority_in_state_policy[of aag s]
    unfolding pas_refined_def asids_for_state irqs_for_state
    by (simp add: authority_def)
qed

section \<open>What one kernel entry can change\<close>

text \<open>
  \<open>may_enter\<close> collects what l4v's theorem asks of the state \<open>s\<close> in which the party
  \<open>pasSubject aag\<close> enters the kernel with the event \<open>ev\<close>. The kernel's own invariants are
  \<open>einvs\<close>, \<open>valid_cur_hyp\<close> and \<open>schact_is_rct\<close>. The rest is about our system: the rules above, who
  runs, and that nobody holds the control over scheduler domains (\<open>domain_sep_inv\<close>).
\<close>

definition may_enter :: "'a PAS \<Rightarrow> event \<Rightarrow> det_state \<Rightarrow> bool" where
  "may_enter aag ev s \<longleftrightarrow>
     einvs s \<and> valid_cur_hyp s \<and> schact_is_rct s
   \<and> (ev \<noteq> event.Interrupt \<longrightarrow> ct_active s) \<and> (ct_active or ct_idle) s
   \<and> state_keeps_rules aag s \<and> irq_map_wellformed aag s \<and> tcb_domain_map_wellformed aag s
   \<and> domain_sep_inv (pasMaySendIrqs aag) s s
   \<and> guarded_pas_domain aag s \<and> (ct_active s \<longrightarrow> is_subject aag (cur_thread s))
   \<and> pasMayActivate aag \<and> pasMayEditReadyQueues aag"

theorem kernel_entry_integrity:
  "\<lbrace>\<lambda>s. s = st \<and> may_enter aag ev s\<rbrace> call_kernel ev \<lbrace>\<lambda>_. integrity (for_state aag st) X st\<rbrace>"
  apply (rule hoare_weaken_pre)
   apply (rule call_kernel_integrity[where aag="for_state aag st" and st'=st])
  apply (auto simp: may_enter_def state_policy_refined guarded_pas_domain_def)
  done

section \<open>Memory and capabilities of the other parties\<close>

lemma state_policy_adds_no_write:
  assumes "(x, Types.Write, y) \<in> state_policy aag s"
  shows "(x, Types.Write, y) \<in> authority aag s \<or> x = pasSubject aag \<and> y = pasSubject aag"
proof -
  let ?h = "to_copy (authority aag s)"
  have "(x, Agentic_Integrity_Policy.Write, y) \<in> policy ?h (range (pasIRQAbs aag)) (pasSubject aag)"
    using assms by (simp add: state_policy_def in_from_copy)
  then have "(x, Agentic_Integrity_Policy.Write, y) \<in> ?h \<or> x = pasSubject aag \<and> y = pasSubject aag"
    by (cases rule: policy.cases) auto
  then show ?thesis using in_to_copy[of x Types.Write y] by simp
qed

text \<open>Memory stays as it was if it belongs to someone else, the party that runs has no right to
  write to it, and it is no thread's message buffer.\<close>

theorem memory_unchanged:
  assumes "integrity (for_state aag st) {} st s"
    and "\<not> is_subject aag p"
    and "(pasSubject aag, Types.Write, pasObjectAbs aag p) \<notin> authority aag st"
    and "\<And>t. p \<notin> auth_ipc_buffers st t"
  shows "underlying_memory (machine_state s) p = underlying_memory (machine_state st) p"
proof -
  have "integrity_mem (for_state aag st) {pasSubject aag} p
      (tcb_states_of_state st) (tcb_states_of_state s) (auth_ipc_buffers st) {}
      (underlying_memory (machine_state st) p) (underlying_memory (machine_state s) p)"
    using assms(1) by (simp add: integrity_subjects_def)
  then show ?thesis
    using assms(2-4) state_policy_adds_no_write[of "pasSubject aag" "pasObjectAbs aag p" aag st]
    by (cases rule: integrity_mem.cases) auto
qed

text \<open>A CNode of someone else keeps every capability. The one exception is a reply capability
  that answers a thread of the party that runs, which may disappear.\<close>

lemma cnode_step:
  assumes "integrity_obj_atomic aag activate subjects l (Some (CNode n c)) ko" "l \<notin> subjects"
  shows "\<exists>c'. ko = Some (CNode n c') \<and> cnode_integrity subjects aag c c'"
  using assms by (cases rule: integrity_obj_atomic.cases) auto

lemma cnode_integrity_trans:
  "cnode_integrity subjects aag a b \<Longrightarrow> cnode_integrity subjects aag b c
    \<Longrightarrow> cnode_integrity subjects aag a c"
  unfolding cnode_integrity_def
proof (intro allI)
  fix l
  assume ab: "\<forall>l. a l = b l \<or> (\<exists>cap cap'. a l = Some cap \<and> b l = Some cap'
      \<and> reply_cap_deletion_integrity subjects aag cap cap')"
    and bc: "\<forall>l. b l = c l \<or> (\<exists>cap cap'. b l = Some cap \<and> c l = Some cap'
      \<and> reply_cap_deletion_integrity subjects aag cap cap')"
  show "a l = c l \<or> (\<exists>cap cap'. a l = Some cap \<and> c l = Some cap'
      \<and> reply_cap_deletion_integrity subjects aag cap cap')"
    using ab[THEN spec[of _ l]] bc[THEN spec[of _ l]]
    by (auto simp: reply_cap_deletion_integrity_def)
qed

lemma cnode_kept:
  assumes "integrity_obj aag activate subjects l (Some (CNode n c)) ko" "l \<notin> subjects"
  shows "\<exists>c'. ko = Some (CNode n c') \<and> cnode_integrity subjects aag c c'"
  using assms(1)[unfolded integrity_obj_def]
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (simp add: cnode_integrity_def reply_cap_deletion_integrity_def)
next
  case (step y z)
  then obtain c' where y: "y = Some (CNode n c')" "cnode_integrity subjects aag c c'" by auto
  from cnode_step[OF step(2)[unfolded y(1)] assms(2)] obtain c'' where
    z: "z = Some (CNode n c'')" "cnode_integrity subjects aag c' c''" by (elim exE conjE)
  show ?case by (intro exI conjI, rule z(1), rule cnode_integrity_trans[OF y(2) z(2)])
qed

theorem capabilities_unchanged:
  assumes "integrity (for_state aag st) X st s"
    and "kheap st p = Some (CNode n c)" and "\<not> is_subject aag p" and "c slot = Some cap"
  shows "\<exists>c'. kheap s p = Some (CNode n c') \<and>
    (c' slot = Some cap
     \<or> (\<exists>caller R. cap = ReplyCap caller False R \<and> is_subject aag caller \<and> c' slot = Some NullCap))"
proof -
  have "integrity_obj (for_state aag st) (pasMayActivate aag) {pasSubject aag}
      (pasObjectAbs aag p) (Some (CNode n c)) (kheap s p)"
    using assms(1)[unfolded integrity_subjects_def, THEN conjunct1, THEN spec, of p] assms(2) by simp
  from cnode_kept[OF this] assms(3) obtain c' where
    "kheap s p = Some (CNode n c')" "cnode_integrity {pasSubject aag} (for_state aag st) c c'"
    by auto
  moreover from this(2)[unfolded cnode_integrity_def, THEN spec, of slot] assms(4)
  have "c' slot = Some cap
     \<or> (\<exists>caller R. cap = ReplyCap caller False R \<and> is_subject aag caller \<and> c' slot = Some NullCap)"
    by (auto simp: reply_cap_deletion_integrity_def)
  ultimately show ?thesis by blast
qed

section \<open>The conditions can hold\<close>

text \<open>The state in which l4v starts the kernel, before there is any thread but the idle one,
  meets all of them for a party that has nothing yet.\<close>

context Arch begin

definition nothing_yet :: "bool PAS" where
  "nothing_yet = \<lparr>pasObjectAbs = \<lambda>_. False, pasASIDAbs = \<lambda>_. False, pasIRQAbs = \<lambda>_. False,
     pasPolicy = {}, pasSubject = True, pasMayActivate = True, pasMayEditReadyQueues = True,
     pasMaySendIrqs = True, pasDomainAbs = \<lambda>_. UNIV\<rparr>"

lemma init_caps: "caps_of_state (init_A_st :: det_state) slot = Some cap \<Longrightarrow> cap = NullCap"
  by (simp add: caps_of_state_init_A_st_Null split: if_split_asm)

lemma init_authority: "authority nothing_yet init_A_st = {}"
proof -
  have asids: "arm_asid_table (arch_state (init_A_st :: det_state)) = Map.empty"
    by (simp add: init_A_st_def init_arch_state_def)
  have vrefs: "state_vrefs (init_A_st :: det_state) = (\<lambda>_. {})"
    by (rule ext) (auto simp: state_vrefs_def vs_lookup_table_def pool_for_asid_def asids
                        in_omonad obind_def split: option.splits if_splits)
  have hyp: "state_hyp_refs_of (init_A_st :: det_state) = (\<lambda>_. {})"
    by (rule ext) (auto simp: state_hyp_refs_of_def init_A_st_def state_defs hyp_refs_of_def
                        global_pt_obj_def split: option.splits)
  have ts: "thread_st_auth (init_A_st :: det_state) = (\<lambda>_. {})"
    by (rule ext) (auto simp: thread_st_auth_def tcb_states_of_state_def get_tcb_def init_A_st_def
                        state_defs split: option.splits)
  have ntfn: "thread_bound_ntfns (init_A_st :: det_state) = (\<lambda>_. None)"
    by (rule ext) (auto simp: thread_bound_ntfns_def get_tcb_def init_A_st_def state_defs
                        split: option.splits)
  have cdt: "cdt (init_A_st :: det_state) = Map.empty"
    by (simp add: init_A_st_def init_cdt_def)
  have "state_objs_to_policy init_A_st = {}"
    unfolding state_objs_to_policy_def vrefs hyp ts ntfn cdt
    by (auto elim!: state_bits_to_policy.cases dest!: init_caps)
  moreover have "state_asids_to_policy nothing_yet init_A_st = {}"
    unfolding state_asids_to_policy_arch_def vrefs asids
    by (auto elim!: state_asids_to_policy_aux.cases dest!: init_caps)
  moreover have "state_irqs_to_policy nothing_yet (init_A_st :: det_state) = {}"
    by (auto elim!: state_irqs_to_policy_aux.cases dest!: init_caps)
  ultimately show ?thesis by (simp add: authority_def auth_graph_map_def)
qed

theorem may_enter_witness: "may_enter nothing_yet event.Interrupt init_A_st"
proof -
  have "state_keeps_rules nothing_yet init_A_st"
    by (simp add: state_keeps_rules_def init_authority to_copy_def keeps_rules_def)
  moreover have "domain_sep_inv True (init_A_st :: det_state) (init_A_st :: det_state)"
    by (auto simp: domain_sep_inv_def cte_wp_at_caps_of_state dest: init_caps)
  moreover have "valid_cur_hyp (init_A_st :: det_state)"
    by (simp add: valid_cur_hyp_def valid_cur_vcpu_def active_cur_vcpu_of_def init_A_st_def
                  init_arch_state_def pred_tcb_at_def obj_at_def state_defs)
  moreover have "ct_idle (init_A_st :: det_state)" by (rule ct_idle_init_A_st)
  moreover from this have "\<not> ct_active (init_A_st :: det_state)"
    by (auto simp: ct_in_state_def pred_tcb_at_def obj_at_def)
  ultimately show ?thesis
    using invs_A valid_list_init_A_st valid_sched_init_A_st
    by (simp add: may_enter_def nothing_yet_def irq_map_wellformed_aux_def
                  tcb_domain_map_wellformed_aux_def guarded_pas_domain_def schact_is_rct_def
                  init_A_st_simps)
qed

end

end
