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

text \<open>Each party also controls itself. That lets it do nothing new, and it saves asking the rules
  for it.\<close>

definition held_by_parties :: "'a PAS \<Rightarrow> det_state \<Rightarrow> 'a graph" where
  "held_by_parties aag s = to_copy (authority aag s) \<union> {(x, Agentic_Integrity_Policy.Control, x) | x. True}"

definition state_policy :: "'a PAS \<Rightarrow> det_state \<Rightarrow> 'a auth_graph" where
  "state_policy aag s = from_copy
     (policy (held_by_parties aag s) (range (pasIRQAbs aag)) (pasSubject aag))"

definition for_state :: "'a PAS \<Rightarrow> det_state \<Rightarrow> 'a PAS" where
  "for_state aag s = aag\<lparr>pasPolicy := state_policy aag s\<rparr>"

definition state_keeps_rules :: "'a PAS \<Rightarrow> det_state \<Rightarrow> bool" where
  "state_keeps_rules aag s \<longleftrightarrow> keeps_rules (held_by_parties aag s) (pasSubject aag)"

lemma in_held_by_parties:
  "(x, copied a, y) \<in> held_by_parties aag s \<longleftrightarrow> (x, a, y) \<in> authority aag s \<or> a = Types.Control \<and> x = y"
  using copied_inj[of a Types.Control] by (auto simp: held_by_parties_def in_to_copy)

lemma state_keeps_rules_iff:
  "state_keeps_rules aag s \<longleftrightarrow>
     (\<forall>x y. (x, Types.Grant, y) \<in> authority aag s \<longrightarrow> x = y)
   \<and> (\<forall>y. (pasSubject aag, Types.Control, y) \<in> authority aag s \<longrightarrow> y = pasSubject aag)
   \<and> (\<forall>x y. (x, Types.Call, y) \<in> authority aag s \<or> (x, Types.Receive, y) \<in> authority aag s
          \<longrightarrow> x = y \<or> y \<noteq> pasSubject aag \<and> (y, Types.Grant, y) \<notin> authority aag s)"
  unfolding state_keeps_rules_def keeps_rules_def
  using in_held_by_parties[of _ Types.Grant _ aag s] in_held_by_parties[of _ Types.Control _ aag s]
    in_held_by_parties[of _ Types.Call _ aag s] in_held_by_parties[of _ Types.Receive _ aag s]
  by auto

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
  by (auto simp: state_policy_def in_from_copy intro!: policy.held in_held_by_parties[THEN iffD2])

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
  let ?h = "held_by_parties aag s"
  have "(x, Agentic_Integrity_Policy.Write, y) \<in> policy ?h (range (pasIRQAbs aag)) (pasSubject aag)"
    using assms by (simp add: state_policy_def in_from_copy)
  then have "(x, Agentic_Integrity_Policy.Write, y) \<in> ?h \<or> x = pasSubject aag \<and> y = pasSubject aag"
    by (cases rule: policy.cases) auto
  then show ?thesis using in_held_by_parties[of x Types.Write y aag s] by simp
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

section \<open>Plain conditions that keep the rules\<close>

text \<open>
  \<open>authority\<close> collects everything that l4v reads from a state. The conditions below are about
  capabilities, threads, page tables and derivations one at a time, as the kernel's list and the
  description of the system show them. Together with the kernel's own invariants they give the
  three rules.
\<close>

context Arch begin

text \<open>Nobody can pass capabilities on: not through an endpoint, not in a reply, and not in a
  message that still waits. Only the master of a thread's own reply capabilities is left out,
  because every thread has it.\<close>

fun waits_with_grant :: "thread_state \<Rightarrow> bool" where
  "waits_with_grant (BlockedOnSend _ p) = sender_can_grant p"
| "waits_with_grant (BlockedOnReceive _ p) = receiver_can_grant p"
| "waits_with_grant _ = False"

definition no_grant :: "det_state \<Rightarrow> bool" where
  "no_grant s \<longleftrightarrow>
     (\<forall>slot ep b R. caps_of_state s slot = Some (EndpointCap ep b R) \<longrightarrow> AllowGrant \<notin> R)
   \<and> (\<forall>slot t R. caps_of_state s slot = Some (ReplyCap t False R) \<longrightarrow> AllowGrant \<notin> R)
   \<and> (\<forall>t tcb. kheap s t = Some (TCB tcb) \<longrightarrow> \<not> waits_with_grant (tcb_state tcb))"

text \<open>An endpoint or notification belongs to none of the parties that have a thread.\<close>

definition channels_apart :: "'a PAS \<Rightarrow> det_state \<Rightarrow> bool" where
  "channels_apart aag s \<longleftrightarrow>
     (\<forall>p. ep_at p s \<or> ntfn_at p s \<longrightarrow>
        \<not> is_subject aag p
      \<and> (\<forall>t tcb. kheap s t = Some (TCB tcb) \<longrightarrow> pasObjectAbs aag t \<noteq> pasObjectAbs aag p))"

text \<open>What the untrusted party may have in its CNodes and threads: endpoints, notifications,
  replies, pages, and what controls its own objects, interrupts and address space.\<close>

fun own_arch_cap :: "'a PAS \<Rightarrow> arch_cap \<Rightarrow> bool" where
  "own_arch_cap aag (FrameCap _ _ _ _ m) = (\<forall>(asid, _) \<in> set_option m. pasASIDAbs aag asid = pasSubject aag)"
| "own_arch_cap aag (PageTableCap p _ m) =
     (is_subject aag p \<and> (\<forall>(asid, _) \<in> set_option m. pasASIDAbs aag asid = pasSubject aag))"
| "own_arch_cap aag _ = False"

fun own_cap :: "'a PAS \<Rightarrow> cap \<Rightarrow> bool" where
  "own_cap aag NullCap = True"
| "own_cap aag (EndpointCap _ _ _) = True"
| "own_cap aag (NotificationCap _ _ _) = True"
| "own_cap aag (ReplyCap _ _ _) = True"
| "own_cap aag (CNodeCap p _ _) = is_subject aag p"
| "own_cap aag (ThreadCap p) = is_subject aag p"
| "own_cap aag (Zombie p _ _) = is_subject aag p"
| "own_cap aag (UntypedCap d p sz f) = (\<forall>q \<in> untyped_range (UntypedCap d p sz f). is_subject aag q)"
| "own_cap aag (IRQHandlerCap irq) = (pasIRQAbs aag irq = pasSubject aag)"
| "own_cap aag (ArchObjectCap c) = own_arch_cap aag c"
| "own_cap aag IRQControlCap = False"
| "own_cap aag DomainCap = False"

definition own_caps :: "'a PAS \<Rightarrow> det_state \<Rightarrow> bool" where
  "own_caps aag s \<longleftrightarrow>
     (\<forall>p i cap. caps_of_state s (p, i) = Some cap \<and> is_subject aag p \<longrightarrow> own_cap aag cap)"

text \<open>Nobody else holds a capability that was derived from one of its own. A reply is the
  exception, since the kernel derives it from the caller's master.\<close>

definition own_derived :: "'a PAS \<Rightarrow> det_state \<Rightarrow> bool" where
  "own_derived aag s \<longleftrightarrow>
     (\<forall>p i q j. cdt s (q, j) = Some (p, i) \<and> is_subject aag p
        \<and> \<not> is_transferable (caps_of_state s (q, j)) \<longrightarrow> is_subject aag q)"

text \<open>Its page tables lead only to its own page tables. It has no virtual processor and no table
  of address spaces, and its address-space numbers stand for its own address spaces.\<close>

fun entry_in :: "pte \<Rightarrow> pt \<Rightarrow> bool" where
  "entry_in e (VSRootPT f) = (e \<in> range f)"
| "entry_in e (NormalPT f) = (e \<in> range f)"

definition own_tables :: "'a PAS \<Rightarrow> det_state \<Rightarrow> bool" where
  "own_tables aag s \<longleftrightarrow>
     (\<forall>p. is_subject aag p \<longrightarrow>
        (\<forall>pt n. kheap s p = Some (ArchObj (PageTable pt)) \<and> entry_in (PageTablePTE n) pt
           \<longrightarrow> is_subject aag (ptrFromPAddr (paddr_from_ppn n)))
      \<and> (\<forall>pool. kheap s p \<noteq> Some (ArchObj (ASIDPool pool)))
      \<and> (\<forall>v. kheap s p \<noteq> Some (ArchObj (VCPU v)))
      \<and> (\<forall>tcb. kheap s p = Some (TCB tcb) \<longrightarrow> tcb_vcpu (tcb_arch tcb) = None))
   \<and> (\<forall>asid p pool e. arm_asid_table (arch_state s) (asid_high_bits_of asid) = Some p
        \<and> kheap s p = Some (ArchObj (ASIDPool pool)) \<and> pool (asid_low_bits_of asid) = Some e
        \<and> pasASIDAbs aag asid = pasSubject aag \<longrightarrow> is_subject aag (ap_vspace e))"

definition set_apart :: "'a PAS \<Rightarrow> det_state \<Rightarrow> bool" where
  "set_apart aag s \<longleftrightarrow> no_grant s \<and> channels_apart aag s \<and> own_caps aag s \<and> own_derived aag s
     \<and> own_tables aag s"

subsection \<open>From the conditions to the rules\<close>

lemma page_auth: "a \<in> vspace_cap_rights_to_auth R x \<Longrightarrow> a = Types.Read \<or> a = Types.Write"
  by (auto simp: vspace_cap_rights_to_auth_def split: if_splits)

lemma entry_auth:
  "pte_ref2 lvl e = Some (p, sz, A) \<Longrightarrow> a \<in> A \<Longrightarrow> a \<in> {Types.Control, Types.Read, Types.Write}"
  by (auto simp: pte_ref2_def split: pte.splits dest: page_auth)

lemma table_auth:
  assumes "(q, x, y, a) \<in> vs_refs_aux lvl ao"
  shows "a \<in> {Types.Control, Types.Read, Types.Write}"
proof (cases ao)
  case (PageTable pt)
  with assms show ?thesis
    by (cases pt; auto simp: vs_refs_aux_def graph_of_def dest: entry_auth)
qed (use assms in \<open>auto simp: vs_refs_aux_def\<close>)

lemma vrefs_auth:
  assumes "(q, x, y, a) \<in> state_vrefs s p"
  shows "a \<in> {Types.Control, Types.Read, Types.Write}"
  using assms unfolding state_vrefs_def by (blast dest: table_auth)

lemma reply_is_master:
  assumes "caps_of_state s ptr = Some (ReplyCap t m R)" "no_grant s"
    and "a \<in> cap_auth_conferred (ReplyCap t m R)" "a \<noteq> Types.Reply" and "invs s"
  shows "ptr = (t, tcb_cnode_index 2)"
proof -
  have "m"
    using assms(1-4) unfolding no_grant_def
    by (cases m; cases ptr) (fastforce simp: cap_auth_conferred_def reply_cap_rights_to_auth_def)+
  with assms(1) have cap: "cte_wp_at ((=) (ReplyCap t True R)) ptr s"
    by (simp add: cte_wp_at_caps_of_state)
  have "valid_reply_masters s" using assms(5) by (simp add: invs_def valid_state_def)
  from valid_reply_mastersD'[OF cap this] show ?thesis .
qed

lemma ts_auth:
  assumes "(q, a) \<in> thread_st_auth s p"
  shows "\<exists>tcb. kheap s p = Some (TCB tcb) \<and> (q, a) \<in> tcb_st_to_auth (tcb_state tcb)"
  using assms
  by (auto simp: thread_st_auth_def tcb_states_of_state_def get_tcb_def
           split: option.splits kernel_object.splits)

lemma grant_cap_is_reply:
  assumes "Types.Grant \<in> cap_auth_conferred cap" "q \<in> obj_refs_ac cap"
    and "\<And>ep b R. cap = EndpointCap ep b R \<Longrightarrow> AllowGrant \<notin> R"
  shows "\<exists>m R. cap = ReplyCap q m R"
  using assms
  by (cases cap) (auto simp: cap_auth_conferred_def cap_rights_to_auth_def arch_cap_auth_conferred_def
                       split: if_splits dest: page_auth)

lemma entry_control:
  "pte_ref2 lvl e = Some (p, sz, A) \<Longrightarrow> Types.Control \<in> A
    \<Longrightarrow> \<exists>n. e = PageTablePTE n \<and> p = ptrFromPAddr (paddr_from_ppn n) \<and> sz = 0"
  by (auto simp: pte_ref2_def split: pte.splits dest: page_auth)

lemma table_control:
  assumes "(q, x, y, Types.Control) \<in> vs_refs_aux lvl (PageTable pt)"
  shows "\<exists>n. entry_in (PageTablePTE n) pt \<and> q = ptrFromPAddr (paddr_from_ppn n)"
proof (cases pt)
  case (VSRootPT f)
  with assms obtain r p sz A where e: "pte_ref2 lvl (f r) = Some (p, sz, A)" "Types.Control \<in> A"
      "q \<in> ptr_range p sz"
    by (auto simp: vs_refs_aux_def graph_of_def)
  from entry_control[OF e(1,2)] obtain n where n: "f r = PageTablePTE n"
      "p = ptrFromPAddr (paddr_from_ppn n)" "sz = 0" by (elim exE conjE)
  have "PageTablePTE n \<in> range f" using n(1) by (metis rangeI)
  moreover have "q = ptrFromPAddr (paddr_from_ppn n)" using e(3) n(2,3) by (simp add: ptr_range_def)
  ultimately show ?thesis using VSRootPT by auto
next
  case (NormalPT f)
  with assms obtain r p sz A where e: "pte_ref2 lvl (f r) = Some (p, sz, A)" "Types.Control \<in> A"
      "q \<in> ptr_range p sz"
    by (auto simp: vs_refs_aux_def graph_of_def)
  from entry_control[OF e(1,2)] obtain n where n: "f r = PageTablePTE n"
      "p = ptrFromPAddr (paddr_from_ppn n)" "sz = 0" by (elim exE conjE)
  have "PageTablePTE n \<in> range f" using n(1) by (metis rangeI)
  moreover have "q = ptrFromPAddr (paddr_from_ppn n)" using e(3) n(2,3) by (simp add: ptr_range_def)
  ultimately show ?thesis using NormalPT by auto
qed

lemma waiting_grant: "(q, Types.Grant) \<in> tcb_st_to_auth st \<Longrightarrow> waits_with_grant st"
  by (cases st) (auto split: if_splits)

lemma grant_only_own:
  assumes edge: "(p, Types.Grant, q) \<in> state_objs_to_policy s"
    and s: "invs s" "no_grant s"
  shows "p = q \<and> (\<exists>tcb. kheap s p = Some (TCB tcb))"
  using edge unfolding state_objs_to_policy_def
proof (cases rule: state_bits_to_policy.cases)
  case (sbta_caps ptr cap)
  then obtain m R where cap: "caps_of_state s ptr = Some (ReplyCap q m R)"
      "Types.Grant \<in> cap_auth_conferred (ReplyCap q m R)"
    using grant_cap_is_reply[of cap q] s(2) unfolding no_grant_def by (cases ptr) blast
  have "ptr = (q, tcb_cnode_index 2)" by (rule reply_is_master[OF cap(1) s(2) cap(2) _ s(1)]) simp
  moreover have "tcb_at q s"
    using caps_of_state_valid[OF s(1) cap(1)] by (simp add: valid_cap_def)
  ultimately show ?thesis using sbta_caps by (auto simp: obj_at_def is_tcb)
next
  case (sbta_ts)
  then obtain tcb where "kheap s p = Some (TCB tcb)" "(q, Types.Grant) \<in> tcb_st_to_auth (tcb_state tcb)"
    using ts_auth by blast
  then show ?thesis using s(2) waiting_grant unfolding no_grant_def by blast
qed (auto dest: vrefs_auth)

lemma reach_only_channels:
  assumes edge: "(p, a, q) \<in> state_objs_to_policy s" "a = Types.Call \<or> a = Types.Receive"
    and s: "invs s" "no_grant s"
  shows "p = q \<or> ep_at q s \<or> ntfn_at q s"
proof -
  have objs: "valid_objs s" using s(1) by (simp add: invs_def valid_state_def valid_pspace_def)
  show ?thesis
    using edge(1) unfolding state_objs_to_policy_def
  proof (cases rule: state_bits_to_policy.cases)
    case (sbta_caps ptr cap)
    show ?thesis
    proof (cases cap)
      case (ReplyCap t m R)
      then have "ptr = (t, tcb_cnode_index 2)"
        using sbta_caps edge(2) reply_is_master[OF _ s(2) _ _ s(1), of ptr t m R a] by auto
      then show ?thesis using sbta_caps ReplyCap by simp
    qed (use sbta_caps edge(2) caps_of_state_valid[OF s(1), of ptr cap] in
         \<open>auto simp: cap_auth_conferred_def arch_cap_auth_conferred_def
                    vspace_cap_rights_to_auth_def valid_cap_def split: if_splits\<close>)
  next
    case (sbta_ts)
    then obtain tcb where t: "kheap s p = Some (TCB tcb)" "(q, a) \<in> tcb_st_to_auth (tcb_state tcb)"
      using ts_auth by blast
    from objs t(1) have "valid_tcb_state (tcb_state tcb) s"
      by (auto simp: valid_objs_def valid_obj_def valid_tcb_def dom_def)
    with t(2) show ?thesis
      by (cases "tcb_state tcb") (auto simp: valid_tcb_state_def split: if_splits)
  next
    case (sbta_bounds)
    then obtain tcb where t: "kheap s p = Some (TCB tcb)" "tcb_bound_notification tcb = Some q"
      by (auto simp: thread_bound_ntfns_def get_tcb_def split: option.splits kernel_object.splits)
    from objs t(1) have "valid_bound_ntfn (tcb_bound_notification tcb) s"
      by (auto simp: valid_objs_def valid_obj_def valid_tcb_def dom_def)
    with t(2) show ?thesis by (simp add: valid_bound_ntfn_def)
  qed (use edge(2) in \<open>auto dest: vrefs_auth\<close>)
qed

lemma control_only_own:
  assumes edge: "(p, Types.Control, q) \<in> state_objs_to_policy s" and own: "is_subject aag p"
    and s: "invs s" "set_apart aag s"
  shows "is_subject aag q"
proof -
  note apart = s(2)[unfolded set_apart_def]
  show ?thesis
    using edge unfolding state_objs_to_policy_def
  proof (cases rule: state_bits_to_policy.cases)
    case (sbta_caps ptr cap)
    then have c: "caps_of_state s (p, snd ptr) = Some cap" by simp
    then have "own_cap aag cap" using apart own unfolding own_caps_def by blast
    show ?thesis
    proof (cases cap)
      case (ReplyCap t m R)
      then have "ptr = (t, tcb_cnode_index 2)"
        using sbta_caps apart reply_is_master[OF _ _ _ _ s(1), of ptr t m R Types.Control] by auto
      then show ?thesis using sbta_caps ReplyCap own by simp
    next
      case (EndpointCap ep b R)
      then have "AllowGrant \<notin> R" using c apart unfolding no_grant_def by blast
      then show ?thesis using sbta_caps EndpointCap
        by (auto simp: cap_auth_conferred_def cap_rights_to_auth_def split: if_splits)
    next
      case (ArchObjectCap c)
      with sbta_caps \<open>own_cap aag cap\<close> show ?thesis
        by (cases c) (auto simp: cap_auth_conferred_def arch_cap_auth_conferred_def
                        vspace_cap_rights_to_auth_def split: if_splits)
    qed (use sbta_caps \<open>own_cap aag cap\<close> in
         \<open>auto simp: cap_auth_conferred_def cap_rights_to_auth_def split: if_splits\<close>)
  next
    case (sbta_untyped ptr cap)
    then have "caps_of_state s (p, snd ptr) = Some cap" by simp
    then have "own_cap aag cap" using apart own unfolding own_caps_def by blast
    then show ?thesis using sbta_untyped by (cases cap) auto
  next
    case (sbta_ts)
    then have "(q, Types.Control) \<in> thread_st_auth s p" by simp
    from ts_auth[OF this] obtain tcb where "kheap s p = Some (TCB tcb)" "(q, Types.Control) \<in> tcb_st_to_auth (tcb_state tcb)"
      by blast
    then show ?thesis by (cases "tcb_state tcb") (auto split: if_splits)
  next
    case (sbta_cdt slot' slot)
    then show ?thesis using apart own unfolding own_derived_def by (cases slot; cases slot') auto
  next
    case (sbta_vref x y)
    then obtain lvl ao where ao: "kheap s p = Some (ArchObj ao)" "(q, x, y, Types.Control) \<in> vs_refs_aux lvl ao"
      by (auto simp: state_vrefs_def vspace_objs_of_Some aobjs_of_Some)
    have t: "\<And>pt n. kheap s p = Some (ArchObj (PageTable pt)) \<Longrightarrow> entry_in (PageTablePTE n) pt
        \<Longrightarrow> is_subject aag (ptrFromPAddr (paddr_from_ppn n))"
      and np: "\<And>pool. kheap s p \<noteq> Some (ArchObj (ASIDPool pool))"
      using apart own unfolding own_tables_def by blast+
    show ?thesis
    proof (cases ao)
      case (PageTable pt)
      with ao(2) table_control obtain n where "entry_in (PageTablePTE n) pt"
          "q = ptrFromPAddr (paddr_from_ppn n)" by blast
      then show ?thesis using t ao(1) PageTable by blast
    qed (use ao np in \<open>auto simp: vs_refs_aux_def\<close>)
  next
    case (sbta_href x)
    then show ?thesis using apart own unfolding own_tables_def
      by (auto simp: state_hyp_refs_of_def hyp_refs_of_def tcb_hyp_refs_def refs_of_ao_def tcb_vcpu_refs_def
               split: option.splits kernel_object.splits arch_kernel_obj.splits)
  qed auto
qed

lemma low_bits_unique:
  "ucast (r :: asid_low_index) = (ucast (asid && mask asid_low_bits) :: obj_ref) \<Longrightarrow> r = asid_low_bits_of asid"
  unfolding asid_low_bits_of_def asid_low_bits_def by (word_eqI_solve)

lemma pool_entry:
  assumes "(q, ucast (asid && mask asid_low_bits), AASIDPool, a) \<in> vs_refs_aux lvl ao"
  shows "\<exists>pool e. ao = ASIDPool pool \<and> pool (asid_low_bits_of asid) = Some e \<and> q = ap_vspace e"
proof (cases ao)
  case (ASIDPool pool)
  with assms show ?thesis by (auto simp: vs_refs_aux_def graph_of_def dest!: low_bits_unique[OF sym])
next
  case (PageTable pt)
  with assms show ?thesis by (cases pt) (auto simp: vs_refs_aux_def)
qed (use assms in \<open>auto simp: vs_refs_aux_def\<close>)

lemma asid_control_only_own:
  assumes "(x, Types.Control, y) \<in> state_asids_to_policy aag s" "x = pasSubject aag" "set_apart aag s"
  shows "y = pasSubject aag"
proof -
  note apart = assms(3)[unfolded set_apart_def]
  show ?thesis
    using assms(1) unfolding state_asids_to_policy_arch_def
  proof (cases rule: state_asids_to_policy_aux.cases)
    case (sata_asid ptr acap asid)
    then have "caps_of_state s (fst ptr, snd ptr) = Some (ArchObjectCap acap)" by simp
    moreover have "is_subject aag (fst ptr)" using sata_asid assms(2) by simp
    ultimately have "own_cap aag (ArchObjectCap acap)" using apart unfolding own_caps_def by blast
    then show ?thesis using sata_asid by (cases acap) auto
  next
    case (sata_asid_lookup asid poolptr pdptr)
    then obtain lvl ao where ao: "kheap s poolptr = Some (ArchObj ao)"
        "(pdptr, ucast (asid && mask asid_low_bits), AASIDPool, Types.Control) \<in> vs_refs_aux lvl ao"
      by (auto simp: state_vrefs_def vspace_objs_of_Some aobjs_of_Some)
    from pool_entry[OF ao(2)] obtain pool e where "ao = ASIDPool pool"
        "pool (asid_low_bits_of asid) = Some e" "pdptr = ap_vspace e" by blast
    then show ?thesis using ao(1) sata_asid_lookup assms(2) apart unfolding own_tables_def by metis
  qed
qed

lemma asids_auth:
  assumes "(x, a, y) \<in> state_asids_to_policy aag s"
  shows "a \<notin> {Types.Grant, Types.Call, Types.Receive}"
  using assms unfolding state_asids_to_policy_arch_def
  by (cases rule: state_asids_to_policy_aux.cases) (auto dest: vrefs_auth)

lemma irqs_auth: "(x, a, y) \<in> state_irqs_to_policy aag s \<Longrightarrow> a = Types.Control"
  by (auto elim: state_irqs_to_policy_aux.cases)

lemma irq_control_only_own:
  assumes "(x, Types.Control, y) \<in> state_irqs_to_policy aag s" "x = pasSubject aag" "own_caps aag s"
  shows "y = pasSubject aag"
  using assms(1)
proof (cases rule: state_irqs_to_policy_aux.cases)
  case (sita_controlled ptr cap irq)
  then have "caps_of_state s (fst ptr, snd ptr) = Some cap" by simp
  moreover have "is_subject aag (fst ptr)" using sita_controlled assms(2) by simp
  ultimately have "own_cap aag cap" using assms(3) unfolding own_caps_def by blast
  then show ?thesis using sita_controlled by (cases cap) auto
qed

theorem set_apart_keeps_rules:
  assumes "invs s" "set_apart aag s"
  shows "state_keeps_rules aag s"
proof -
  note apart = assms(2)[unfolded set_apart_def]
  have grant: "\<exists>t tcb. kheap s t = Some (TCB tcb) \<and> x = pasObjectAbs aag t \<and> y = x"
    if "(x, Types.Grant, y) \<in> authority aag s" for x y
    using that asids_auth[of x _ y aag s] irqs_auth[of x _ y aag s] grant_only_own[OF _ assms(1)] apart
    unfolding authority_def auth_graph_map_def by blast
  have reach: "x = y \<or> (\<exists>q. y = pasObjectAbs aag q \<and> (ep_at q s \<or> ntfn_at q s))"
    if "(x, a, y) \<in> authority aag s" "a = Types.Call \<or> a = Types.Receive" for x a y
    using that asids_auth[of x a y aag s] irqs_auth[of x a y aag s]
      reach_only_channels[OF _ that(2) assms(1)] apart
    unfolding authority_def auth_graph_map_def by blast
  have control: "y = pasSubject aag" if "(pasSubject aag, Types.Control, y) \<in> authority aag s" for y
    using that asid_control_only_own[OF _ refl assms(2)] irq_control_only_own[OF _ refl]
      control_only_own[OF _ _ assms] apart
    unfolding authority_def auth_graph_map_def by (auto 0 3)
  show ?thesis
    unfolding state_keeps_rules_iff
  proof (intro conjI allI impI)
    show "x = y" if "(x, Types.Grant, y) \<in> authority aag s" for x y using grant[OF that] by blast
    show "y = pasSubject aag" if "(pasSubject aag, Types.Control, y) \<in> authority aag s" for y
      using control[OF that] .
    show "x = y \<or> y \<noteq> pasSubject aag \<and> (y, Types.Grant, y) \<notin> authority aag s"
      if e: "(x, Types.Call, y) \<in> authority aag s \<or> (x, Types.Receive, y) \<in> authority aag s" for x y
    proof (cases "x = y")
      case False
      with e reach obtain q where q: "y = pasObjectAbs aag q" "ep_at q s \<or> ntfn_at q s" by blast
      then have "\<not> is_subject aag q"
        "\<And>t tcb. kheap s t = Some (TCB tcb) \<Longrightarrow> pasObjectAbs aag t \<noteq> pasObjectAbs aag q"
        using apart unfolding channels_apart_def by blast+
      with grant[of y y] q(1) show ?thesis by metis
    qed simp
  qed
qed

end

section \<open>The rules outlast what untrusted parties do\<close>

text \<open>
  \<open>untrusted\<close> are the parties that the rules hold for. \<open>may_run\<close> is what the kernel keeps
  whichever of them runs, so the theorem below applies again after every entry, until a party
  outside \<open>untrusted\<close> has its turn. In our system that is the monitor.
\<close>

definition running :: "'a PAS \<Rightarrow> 'a \<Rightarrow> 'a PAS" where
  "running aag u = aag\<lparr>pasSubject := u\<rparr>"

lemma running_simps [simp]:
  "pasObjectAbs (running aag u) = pasObjectAbs aag"
  "pasASIDAbs (running aag u) = pasASIDAbs aag"
  "pasIRQAbs (running aag u) = pasIRQAbs aag"
  "pasSubject (running aag u) = u"
  "pasMayActivate (running aag u) = pasMayActivate aag"
  "pasMayEditReadyQueues (running aag u) = pasMayEditReadyQueues aag"
  "pasMaySendIrqs (running aag u) = pasMaySendIrqs aag"
  "pasDomainAbs (running aag u) = pasDomainAbs aag"
  by (simp_all add: running_def)

lemma authority_running: "authority (running aag u) s = authority aag s"
proof -
  have "state_asids_to_policy (running aag u) s = state_asids_to_policy aag s"
    by (auto simp: AARCH64.state_asids_to_policy_arch_def AARCH64.state_asids_to_policy_aux.simps)
  moreover have "state_irqs_to_policy (running aag u) s = state_irqs_to_policy aag s"
    by (auto simp: state_irqs_to_policy_aux.simps)
  ultimately show ?thesis by (simp add: authority_def)
qed

definition may_run :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> det_state \<Rightarrow> bool" where
  "may_run aag untrusted s \<longleftrightarrow>
     einvs s \<and> valid_cur_hyp s \<and> schact_is_rct s \<and> (ct_running s \<or> ct_idle s)
   \<and> (\<forall>u \<in> untrusted. state_keeps_rules (running aag u) s)
   \<and> irq_map_wellformed aag s \<and> tcb_domain_map_wellformed aag s
   \<and> domain_sep_inv (pasMaySendIrqs aag) s s
   \<and> (\<forall>d. pasDomainAbs aag d = UNIV) \<and> pasMayActivate aag \<and> pasMayEditReadyQueues aag"

definition enters :: "'a PAS \<Rightarrow> 'a \<Rightarrow> event \<Rightarrow> det_state \<Rightarrow> bool" where
  "enters aag u ev s \<longleftrightarrow> (ct_running s \<longrightarrow> pasObjectAbs aag (cur_thread s) = u)
     \<and> (ev \<noteq> event.Interrupt \<longrightarrow> ct_running s)"

lemma running_or_idle_active: "ct_running s \<or> ct_idle s \<Longrightarrow> ct_active s \<longleftrightarrow> ct_running s"
  by (auto simp: ct_in_state_def pred_tcb_at_def obj_at_def)

lemma may_run_may_enter:
  assumes "may_run aag untrusted s" "u \<in> untrusted" "enters aag u ev s"
  shows "may_enter (running aag u) ev s"
proof -
  have run: "ct_running s \<or> ct_idle s" using assms(1) by (simp add: may_run_def)
  then show ?thesis
    using assms running_or_idle_active[OF run]
    unfolding may_enter_def may_run_def enters_def guarded_pas_domain_def
    by (auto simp: irq_map_wellformed_aux_def tcb_domain_map_wellformed_aux_def)
qed

lemma rules_carry_over:
  assumes before: "state_keeps_rules aag s" "state_keeps_rules (running aag u) s"
    and after: "authority aag s' \<subseteq> state_policy aag s"
  shows "state_keeps_rules (running aag u) s'"
proof -
  have little: "(x, a, y) \<in> authority aag s \<or> x = y \<and> (a = Types.Control \<or> x = pasSubject aag)"
    if "(x, a, y) \<in> authority aag s'" and "a \<in> {Types.Grant, Types.Control, Types.Receive, Types.Call}"
    for x a y
  proof -
    have "(x, copied a, y) \<in> policy (held_by_parties aag s) (range (pasIRQAbs aag)) (pasSubject aag)"
      using that(1) after by (auto simp: state_policy_def in_from_copy)
    from policy_adds_little[OF this] that(2)
    have "(x, copied a, y) \<in> held_by_parties aag s \<or> x = pasSubject aag \<and> y = pasSubject aag" by auto
    then show ?thesis by (auto simp: in_held_by_parties)
  qed
  note b = before[unfolded state_keeps_rules_iff authority_running running_simps]
  show ?thesis
    unfolding state_keeps_rules_iff authority_running running_simps
  proof (intro conjI allI impI)
    show "x = y" if "(x, Types.Grant, y) \<in> authority aag s'" for x y
      using little[OF that] b(1) by auto
    show "y = u" if "(u, Types.Control, y) \<in> authority aag s'" for y
      using little[OF that] b(2) by auto
    show "x = y \<or> y \<noteq> u \<and> (y, Types.Grant, y) \<notin> authority aag s'"
      if "(x, Types.Call, y) \<in> authority aag s' \<or> (x, Types.Receive, y) \<in> authority aag s'" for x y
    proof (cases "x = y")
      case False
      with that little[of x Types.Call y] little[of x Types.Receive y]
      have e: "(x, Types.Call, y) \<in> authority aag s \<or> (x, Types.Receive, y) \<in> authority aag s" by auto
      with False b(1) have "y \<noteq> pasSubject aag" "(y, Types.Grant, y) \<notin> authority aag s" by blast+
      moreover from e False b(2) have "y \<noteq> u" by blast
      ultimately show ?thesis using little[of y Types.Grant y] by auto
    qed simp
  qed
qed

lemma schedule_resumes: "\<lbrace>\<top>\<rbrace> Schedule_A.schedule \<lbrace>\<lambda>_ s :: det_state. scheduler_action s = resume_cur_thread\<rbrace>"
  by (simp add: Schedule_A.schedule_def schedule_choose_new_thread_def split del: if_split | wp | wpc)+

lemma activate_resumes: "\<lbrace>schact_is_rct\<rbrace> activate_thread \<lbrace>\<lambda>_ s :: det_state. schact_is_rct s\<rbrace>"
  unfolding activate_thread_def
  by (wpsimp wp: set_thread_state_schact_is_rct gts_wp hoare_drop_imps
              simp: schact_is_rct_def AARCH64_A.arch_activate_idle_thread_def)

lemma entry_ends_resumed: "\<lbrace>\<top>\<rbrace> call_kernel ev \<lbrace>\<lambda>_ s :: det_state. schact_is_rct s\<rbrace>"
  unfolding call_kernel_def
  by (wp activate_resumes schedule_resumes[folded schact_is_rct_def])

lemma entry_keeps_kernel_invariants:
  "\<lbrace>\<lambda>s. einvs s \<and> valid_cur_hyp s \<and> schact_is_rct s \<and> (ct_running s \<or> ct_idle s)
      \<and> (ev \<noteq> event.Interrupt \<longrightarrow> ct_running s)\<rbrace>
   call_kernel ev
   \<lbrace>\<lambda>_ s :: det_state. einvs s \<and> valid_cur_hyp s \<and> schact_is_rct s \<and> (ct_running s \<or> ct_idle s)\<rbrace>"
  unfolding AARCH64.valid_cur_hyp_def
  apply (rule hoare_weaken_pre)
   apply (rule hoare_strengthen_post)
    apply (rule hoare_vcg_conj_lift[OF akernel_invs_det_ext
             hoare_vcg_conj_lift[OF call_kernel_valid_list
             hoare_vcg_conj_lift[OF call_kernel_valid_sched
             hoare_vcg_conj_lift[OF AARCH64.call_kernel_valid_cur_vcpu entry_ends_resumed]]]])
   apply simp
  apply (auto simp: schact_is_rct_def active_from_running)
  done

lemma refined_may_run:
  assumes st: "may_run aag untrusted st" and u: "u \<in> untrusted"
    and refined: "pas_refined (for_state (running aag u) st) s"
    and kernel: "einvs s" "valid_cur_hyp s" "schact_is_rct s" "ct_running s \<or> ct_idle s"
    and sep: "domain_sep_inv (pasMaySendIrqs aag) s s"
  shows "may_run aag untrusted s"
proof -
  note st' = st[unfolded may_run_def]
  from refined have after: "authority aag s \<subseteq> state_policy (running aag u) st"
      "irq_map_wellformed aag s" "tcb_domain_map_wellformed aag s"
    unfolding pas_refined_def asids_for_state irqs_for_state
    using authority_running[of aag u s, unfolded authority_def]
    by (auto simp: authority_def irq_map_wellformed_aux_def tcb_domain_map_wellformed_aux_def)
  have rules: "state_keeps_rules (running aag v) s" if "v \<in> untrusted" for v
    using rules_carry_over[of "running aag u" st v s] st' u that after(1)
    by (simp add: running_def authority_running[unfolded running_def])
  show ?thesis using rules after kernel sep st' unfolding may_run_def by blast
qed

lemma may_run_refined:
  "may_run aag untrusted s \<Longrightarrow> u \<in> untrusted \<Longrightarrow> pas_refined (for_state (running aag u) s) s"
  unfolding may_run_def
  by (rule state_policy_refined) (auto simp: irq_map_wellformed_aux_def tcb_domain_map_wellformed_aux_def)

lemma entry_refined:
  assumes "u \<in> untrusted" "may_run aag untrusted st" "enters aag u ev st" "(r, s) \<in> fst (call_kernel ev st)"
  shows "pas_refined (for_state (running aag u) st) s"
  by (rule use_valid[OF assms(4) call_kernel_pas_refined[where st'=st]])
     (use may_run_may_enter[OF assms(2,1,3)] may_run_refined[OF assms(2,1)] assms(2)[unfolded may_run_def] in
       \<open>auto simp: may_enter_def guarded_pas_domain_def\<close>)

theorem kernel_entry_keeps_rules:
  assumes "u \<in> untrusted"
    and st: "may_run aag untrusted st" "enters aag u ev st" and step: "(r, s) \<in> fst (call_kernel ev st)"
  shows "may_run aag untrusted s"
proof -
  let ?a = "for_state (running aag u) st"
  note st' = st(1)[unfolded may_run_def]
  have "pas_refined ?a s"
    by (rule entry_refined[OF assms])
  moreover have "domain_sep_inv (pasMaySendIrqs aag) st s"
    by (rule use_valid[OF step call_kernel_domain_sep_inv])
       (use st' st(2) in \<open>auto simp: enters_def active_from_running\<close>)
  then have "domain_sep_inv (pasMaySendIrqs aag) s s"
    unfolding domain_sep_inv_def by blast
  moreover have "einvs s \<and> valid_cur_hyp s \<and> schact_is_rct s \<and> (ct_running s \<or> ct_idle s)"
    by (rule use_valid[OF step entry_keeps_kernel_invariants]) (use st' st(2) in \<open>auto simp: enters_def\<close>)
  ultimately show ?thesis using refined_may_run[OF st(1) assms(1)] by blast
qed

section \<open>A whole run between two turns of the monitor\<close>

text \<open>
  Between kernel entries a program computes. It changes its registers, and the memory that its
  page tables let it write. l4v has a machine that takes such steps, enters the kernel and idles
  (\<open>ADT_A\<close>), and the run below is a run of that machine. Its state holds the registers, the
  kernel's state, the mode, and the event with which a program enters the kernel.

  A step of \<open>untrusted_step\<close> may do anything that some program could do (\<open>uop\<close>), as long as an
  untrusted party runs or the machine idles. So a run ends at the latest when another party, such
  as the monitor, gets the processor. Interrupts can arrive at any step.
\<close>

definition untrusted_step :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "untrusted_step aag untrusted = {(((tc, s), m, e), g'). \<exists>uop. (((tc, s), m, e), g') \<in> Step (ADT_A uop) ()
     \<and> (\<exists>u \<in> untrusted. ct_running s \<longrightarrow> pasObjectAbs aag (cur_thread s) = u)}"

text \<open>\<open>may_go_on\<close> is \<open>may_run\<close> for a state of the machine: the mode and the event fit the thread
  that runs.\<close>

fun may_go_on :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> det_state global_state \<Rightarrow> bool" where
  "may_go_on aag untrusted ((tc, s), m, e) \<longleftrightarrow> may_run aag untrusted s \<and>
     (case m of UserMode \<Rightarrow> ct_running s \<and> e = None
              | IdleMode \<Rightarrow> ct_idle s \<and> e = None
              | KernelMode \<Rightarrow> \<exists>ev. e = Some ev \<and> (ev \<noteq> event.Interrupt \<longrightarrow> ct_running s))"

subsection \<open>Steps outside the kernel\<close>

abbreviation save_registers :: "user_context \<Rightarrow> obj_ref \<Rightarrow> (det_state, unit) nondet_monad" where
  "save_registers tc t \<equiv> thread_set (\<lambda>tcb. tcb\<lparr>tcb_arch := arch_tcb_context_set tc (tcb_arch tcb)\<rparr>) t"

definition only_machine :: "det_state \<Rightarrow> det_state \<Rightarrow> bool" where
  "only_machine st s \<longleftrightarrow> (\<exists>m. s = st\<lparr>machine_state := m\<rparr>)"

lemma only_machine_refl: "only_machine st st"
  unfolding only_machine_def by (rule exI[of _ "machine_state st"]) simp

lemma dmo_only_machine: "do_machine_op f \<lbrace>only_machine st\<rbrace>"
  unfolding do_machine_op_def only_machine_def by wpsimp auto

lemma program_only_machine: "do_user_op uop tc \<lbrace>only_machine st\<rbrace>"
  unfolding do_user_op_def by (wpsimp wp: dmo_only_machine)

lemma irq_only_machine: "check_active_irq \<lbrace>only_machine st\<rbrace>"
  unfolding check_active_irq_def by (wpsimp wp: dmo_only_machine)

lemma machine_may_run:
  assumes "may_run aag untrusted st" "only_machine st s" "invs s"
  shows "may_run aag untrusted s"
proof -
  obtain m where s: "s = st\<lparr>machine_state := m\<rparr>" using assms(2) unfolding only_machine_def by blast
  have auth: "authority (running aag u) s = authority (running aag u) st" for u
    by (simp add: s authority_def state_objs_to_policy_def)
  have "valid_list s \<and> valid_sched s \<and> valid_cur_hyp s \<and> (ct_running s \<or> ct_idle s)"
    using assms(1) unfolding may_run_def s
    by (simp add: AARCH64.valid_cur_hyp_def AARCH64.valid_cur_vcpu_def AARCH64.active_cur_vcpu_of_def
                  ct_in_state_def)
  moreover have "schact_is_rct s" using assms(1) by (simp add: may_run_def s schact_is_rct_def)
  moreover have "domain_sep_inv (pasMaySendIrqs aag) s s"
    using assms(1) by (simp add: may_run_def s domain_sep_inv_def)
  ultimately show ?thesis
    using assms(1,3) unfolding may_run_def state_keeps_rules_iff auth by (simp add: s)
qed

lemma program_may_run:
  assumes "may_run aag untrusted st" "ct_running st" "(r, s) \<in> fst (do_user_op uop tc st)"
  shows "may_run aag untrusted s \<and> ct_running s"
proof -
  have "only_machine st s"
    by (rule use_valid[OF assms(3) program_only_machine]) (rule only_machine_refl)
  moreover have "invs s \<and> ct_running s"
    using use_valid[OF assms(3) do_user_op_invs] assms(1,2) by (simp add: may_run_def)
  ultimately show ?thesis using machine_may_run[OF assms(1)] by blast
qed

lemma irq_may_run:
  assumes "may_run aag untrusted st" "(r, s) \<in> fst (check_active_irq st)"
  shows "may_run aag untrusted s \<and> (ct_running s = ct_running st) \<and> (ct_idle s = ct_idle st)
    \<and> underlying_memory (machine_state s) = underlying_memory (machine_state st)"
proof -
  have only: "only_machine st s"
    by (rule use_valid[OF assms(2) irq_only_machine]) (rule only_machine_refl)
  have "check_active_irq \<lbrace>invs :: det_state \<Rightarrow> bool\<rbrace>"
    unfolding check_active_irq_def by (wpsimp wp: getActiveIRQ_wp)
  from use_valid[OF assms(2) this] have "invs s" using assms(1) by (simp add: may_run_def)
  moreover have "check_active_irq \<lbrace>\<lambda>s :: det_state. underlying_memory (machine_state s) = m\<rbrace>" for m
    unfolding check_active_irq_def by (wpsimp wp: getActiveIRQ_wp simp: irq_state_independent_A_def)
  from use_valid[OF assms(2) this refl]
  have "underlying_memory (machine_state s) = underlying_memory (machine_state st)" .
  moreover have "ct_running s = ct_running st" "ct_idle s = ct_idle st"
    using only by (auto simp: only_machine_def ct_in_state_def)
  ultimately show ?thesis using machine_may_run[OF assms(1) only] by blast
qed

subsection \<open>Entering the kernel\<close>

lemma registers_saved:
  assumes "(r, s) \<in> fst (save_registers tc t st)"
  shows "\<exists>tcb. kheap st t = Some (TCB tcb)
    \<and> s = st\<lparr>kheap := (kheap st)(t \<mapsto> TCB (tcb\<lparr>tcb_arch := arch_tcb_context_set tc (tcb_arch tcb)\<rparr>))\<rparr>"
  using assms
  by (auto simp: thread_set_def set_object_def get_object_def in_monad gets_the_def get_tcb_def
           split: option.splits kernel_object.splits)

lemma save_registers_vcpu:
  "save_registers tc t \<lbrace>\<lambda>s. valid_cur_hyp s\<rbrace>"
  unfolding AARCH64.valid_cur_hyp_def
  by (rule AARCH64.valid_cur_vcpu_lift_weak)
     (wpsimp wp: thread_set_wp simp: pred_tcb_at_def obj_at_def in_cur_domain_def etcb_at_def etcbs_of'_def etcb_of_def get_tcb_def
        split: option.splits kernel_object.splits)+

lemma save_registers_hyp: "save_registers tc t \<lbrace>\<lambda>s. P (state_hyp_refs_of s)\<rbrace>"
proof (rule validI)
  fix st r s assume P: "P (state_hyp_refs_of st)" and step: "(r, s) \<in> fst (save_registers tc t st)"
  from registers_saved[OF step] have "state_hyp_refs_of s = state_hyp_refs_of st"
    by (auto intro!: ext split: if_splits simp: AARCH64.state_hyp_refs_of_def AARCH64.tcb_hyp_refs_def AARCH64_A.arch_tcb_context_set_def)
  with P show "P (state_hyp_refs_of s)" by simp
qed

lemma save_registers_refined: "save_registers tc t \<lbrace>pas_refined aag\<rbrace>"
proof -
  have caps: "save_registers tc t \<lbrace>\<lambda>s. P (caps_of_state s)\<rbrace>" for P
    by (rule thread_set_caps_of_state_trivial) (simp add: ran_tcb_cap_cases)
  have ts: "save_registers tc t \<lbrace>\<lambda>s. P (thread_st_auth s)\<rbrace>" for P
    by (rule thread_set_thread_st_auth_trivT) simp
  have ntfns: "save_registers tc t \<lbrace>\<lambda>s. P (thread_bound_ntfns s)\<rbrace>" for P
    by (rule thread_set_thread_bound_ntfns_trivT) simp
  show ?thesis
    unfolding pas_refined_def state_objs_to_policy_def
    by (wpsimp wp: tcb_domain_map_wellformed_lift_strong thread_set_edomains
        | wps caps ts ntfns thread_set_state_vrefs save_registers_hyp)+
qed

lemma saved_may_run:
  assumes "may_run aag untrusted st" "u \<in> untrusted" and step: "(r, s) \<in> fst (save_registers tc (cur_thread st) st)"
  shows "may_run aag untrusted s \<and> cur_thread s = cur_thread st \<and> ct_running s = ct_running st"
proof -
  note st' = assms(1)[unfolded may_run_def]
  obtain tcb where s: "kheap st (cur_thread st) = Some (TCB tcb)"
      "s = st\<lparr>kheap := (kheap st)(cur_thread st \<mapsto> TCB (tcb\<lparr>tcb_arch := arch_tcb_context_set tc (tcb_arch tcb)\<rparr>))\<rparr>"
    using registers_saved[OF step] by blast
  have ct: "ct_running s = ct_running st" "ct_idle s = ct_idle st"
    using s by (auto simp: ct_in_state_def pred_tcb_at_def obj_at_def)
  have "invs s"
    by (rule use_valid[OF step thread_set_invs_trivial]) (use st' in \<open>auto simp: ran_tcb_cap_cases\<close>)
  moreover have "valid_sched s"
    by (rule use_valid[OF step thread_set_not_state_valid_sched]) (use st' in auto)
  moreover have "valid_list s" "schact_is_rct s" using st' by (simp_all add: s(2) schact_is_rct_def)
  moreover have "valid_cur_hyp s" by (rule use_valid[OF step save_registers_vcpu]) (use st' in blast)
  moreover have "domain_sep_inv (pasMaySendIrqs aag) st s"
    by (rule use_valid[OF step thread_set_domain_sep_inv_triv]) (use st' in \<open>auto simp: ran_tcb_cap_cases\<close>)
  then have "domain_sep_inv (pasMaySendIrqs aag) s s" unfolding domain_sep_inv_def by blast
  moreover have "pas_refined (for_state (running aag u) st) s"
    by (rule use_valid[OF step save_registers_refined may_run_refined[OF assms(1,2)]])
  ultimately show ?thesis
    using refined_may_run[OF assms(1,2)] st' ct by (simp add: s(2))
qed

lemma entry_split:
  assumes "(tc', s') \<in> fst (kernel_entry ev tc s)"
  shows "\<exists>r s1 r1. (r1, s1) \<in> fst (save_registers tc (cur_thread s) s) \<and> (r, s') \<in> fst (call_kernel ev s1)"
  using assms by (fastforce simp: kernel_entry_def in_monad thread_get_def)

subsection \<open>One step\<close>

text \<open>Every step is one of three kinds. It saves the registers and enters the kernel, or a program
  computes, or the machine looks for an interrupt.\<close>

lemma step_cases [consumes 2, case_names enter compute interrupt]:
  assumes "(((tc, s), m, e), ((tc', s'), m', e')) \<in> untrusted_step aag untrusted"
    and "may_go_on aag untrusted ((tc, s), m, e)"
  obtains
    (enter) u ev s1 r r1 where "u \<in> untrusted" "(r1, s1) \<in> fst (save_registers tc (cur_thread s) s)"
      "(r, s') \<in> fst (call_kernel ev s1)" "may_run aag untrusted s1" "enters aag u ev s1" "e' = None"
      "m' = (if ct_running s' then UserMode else IdleMode)"
  | (compute) u uop r where "u \<in> untrusted" "pasObjectAbs aag (cur_thread s) = u" "ct_running s"
      "(r, s') \<in> fst (do_user_op uop tc s)" "m' = UserMode \<and> e' = None \<or> m' = KernelMode \<and> (\<exists>ev. e' = Some ev)"
  | (interrupt) r where "(r, s') \<in> fst (check_active_irq s)"
      "m' = IdleMode \<and> e' = None \<and> ct_idle s \<or> m' = KernelMode \<and> e' = Some event.Interrupt"
proof -
  obtain u uop where u: "u \<in> untrusted" "ct_running s \<longrightarrow> pasObjectAbs aag (cur_thread s) = u"
    and step: "(((tc, s), m, e), ((tc', s'), m', e')) \<in> Step (ADT_A uop) ()"
    using assms(1) by (auto simp: untrusted_step_def)
  have ok: "may_run aag untrusted s" using assms(2) by simp
  show ?thesis
  proof (cases m)
    case KernelMode
    then obtain ev where ev: "e = Some ev" "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s"
      using assms(2) by auto
    with KernelMode step have k: "(tc', s') \<in> fst (kernel_entry ev tc s)" "e' = None"
        "m' = (if ct_running s' then UserMode else IdleMode)"
      by (auto simp: ADT_A_def global_automaton_def kernel_call_A_def)
    from entry_split[OF k(1)] obtain r s1 r1 where s1: "(r1, s1) \<in> fst (save_registers tc (cur_thread s) s)"
        "(r, s') \<in> fst (call_kernel ev s1)" by blast
    have "may_run aag untrusted s1" "enters aag u ev s1"
      using saved_may_run[OF ok u(1) s1(1)] ev(2) u(2) by (simp_all add: enters_def)
    then show ?thesis using enter[OF u(1) s1] k(2,3) by blast
  next
    case UserMode
    then have run: "ct_running s" "e = None" using assms(2) by auto
    with UserMode step consider
        r where "(r, s') \<in> fst (do_user_op uop tc s)" "m' = UserMode \<and> e' = None \<or> m' = KernelMode \<and> (\<exists>ev. e' = Some ev)"
      | r where "(r, s') \<in> fst (check_active_irq s)" "m' = KernelMode \<and> e' = Some event.Interrupt"
      by (auto simp: ADT_A_def global_automaton_def do_user_op_A_def monad_to_transition_def
                     check_active_irq_A_def)
    then show ?thesis using compute[OF u(1)] interrupt u(2) run(1) by cases blast+
  next
    case IdleMode
    then have "ct_idle s" "e = None" using assms(2) by auto
    with IdleMode step show ?thesis
      by (auto simp: ADT_A_def global_automaton_def check_active_irq_A_def intro: interrupt)
  qed
qed

lemma step_goes_on:
  assumes "(g, g') \<in> untrusted_step aag untrusted" "may_go_on aag untrusted g"
  shows "may_go_on aag untrusted g'"
proof -
  obtain tc s m e tc' s' m' e' where g: "g = ((tc, s), m, e)" "g' = ((tc', s'), m', e')"
    by (metis prod.exhaust)
  have ok: "may_run aag untrusted s" using assms(2) g by simp
  from assms[unfolded g] show ?thesis
  proof (cases rule: step_cases)
    case (enter u ev s1 r r1)
    have "may_run aag untrusted s'" by (rule kernel_entry_keeps_rules[OF enter(1,4,5,3)])
    moreover from this have "ct_running s' \<or> ct_idle s'" by (simp add: may_run_def)
    ultimately show ?thesis using enter(6,7) by (auto simp: g)
  next
    case (compute u uop r)
    then show ?thesis using program_may_run[OF ok compute(3,4)] by (auto simp: g)
  next
    case (interrupt r)
    then show ?thesis using irq_may_run[OF ok interrupt(1)] by (auto simp: g)
  qed
qed

theorem run_keeps_rules:
  assumes "(g, g') \<in> (untrusted_step aag untrusted)\<^sup>*" "may_go_on aag untrusted g"
  shows "may_go_on aag untrusted g'"
  using assms by (induction rule: rtrancl_induct) (blast intro: step_goes_on)+

subsection \<open>Memory over a run\<close>

text \<open>Memory is out of reach if it belongs to someone else, no untrusted party has the right to
  write to it, and it is no thread's message buffer. The lemmas below are about any set \<open>W\<close> of
  parties that contains the untrusted ones, because \<open>Agentic_Monitor_Bounds.thy\<close> needs that.\<close>

definition out_of_reach :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> det_state \<Rightarrow> obj_ref \<Rightarrow> bool" where
  "out_of_reach aag untrusted s p \<longleftrightarrow> pasObjectAbs aag p \<notin> untrusted
     \<and> (\<forall>u \<in> untrusted. (u, Types.Write, pasObjectAbs aag p) \<notin> authority aag s)
     \<and> (\<forall>t. p \<notin> auth_ipc_buffers s t)"

lemma buffer_authority:
  assumes "p \<in> auth_ipc_buffers s t" "valid_objs s"
  shows "(pasObjectAbs aag t, Types.Write, pasObjectAbs aag p) \<in> authority aag s"
proof -
  obtain acap where cap: "caps_of_state s (t, tcb_cnode_index 4) = Some (ArchObjectCap acap)"
      "Types.Write \<in> arch_cap_auth_conferred acap" "p \<in> obj_refs_ac (ArchObjectCap acap)"
    using auth_ipc_buffers_member[OF assms] by auto
  have "(t, Types.Write, p) \<in> state_objs_to_policy s"
    unfolding state_objs_to_policy_def
    by (rule sbta_caps[where ptr="(t, tcb_cnode_index 4)" and cap="ArchObjectCap acap", unfolded fst_conv])
       (use cap in \<open>simp_all add: cap_auth_conferred_def\<close>)
  then show ?thesis unfolding authority_def auth_graph_map_def by blast
qed

lemma tcb_step:
  assumes "integrity_obj_atomic aag activate subjects l ko (Some (TCB tcb'))" "l \<notin> subjects"
  shows "\<exists>tcb. ko = Some (TCB tcb) \<and> tcb_ipcframe tcb = tcb_ipcframe tcb' \<and> tcb_ipc_buffer tcb = tcb_ipc_buffer tcb'"
  using assms by (cases rule: integrity_obj_atomic.cases) auto

lemma tcb_kept:
  assumes "integrity_obj aag activate subjects l ko ko'" "l \<notin> subjects" "ko' = Some (TCB tcb')"
  shows "\<exists>tcb. ko = Some (TCB tcb) \<and> tcb_ipcframe tcb = tcb_ipcframe tcb' \<and> tcb_ipc_buffer tcb = tcb_ipc_buffer tcb'"
  using assms(1)[unfolded integrity_obj_def] assms(3)
proof (induction arbitrary: tcb' rule: rtranclp_induct)
  case (step y z)
  from tcb_step[OF step(2)[unfolded step(4)] assms(2)] obtain tcb where
    "y = Some (TCB tcb)" "tcb_ipcframe tcb = tcb_ipcframe tcb'" "tcb_ipc_buffer tcb = tcb_ipc_buffer tcb'" by blast
  with step(3)[of tcb] show ?case by auto
qed simp

lemma same_buffers:
  assumes "kheap s t = Some (TCB tcb)" "kheap s' t = Some (TCB tcb')"
    and "tcb_ipcframe tcb = tcb_ipcframe tcb'" "tcb_ipc_buffer tcb = tcb_ipc_buffer tcb'"
  shows "auth_ipc_buffers s t = auth_ipc_buffers s' t"
  unfolding AARCH64.auth_ipc_buffers_def get_tcb_def assms(1,2) option.case kernel_object.case assms(3,4)
  by (rule refl)

lemma buffers_kept:
  assumes "integrity aag X st s" "\<not> is_subject aag t"
  shows "auth_ipc_buffers s t \<subseteq> auth_ipc_buffers st t"
proof
  fix p assume p: "p \<in> auth_ipc_buffers s t"
  then obtain tcb' where t: "kheap s t = Some (TCB tcb')"
    by (auto simp: AARCH64.auth_ipc_buffers_def get_tcb_def split: option.splits kernel_object.splits)
  have "integrity_obj aag (pasMayActivate aag) {pasSubject aag} (pasObjectAbs aag t) (kheap st t) (kheap s t)"
    using assms(1)[unfolded integrity_subjects_def] by blast
  from tcb_kept[OF this _ t] assms(2) obtain tcb where same: "kheap st t = Some (TCB tcb)"
      "tcb_ipcframe tcb = tcb_ipcframe tcb'" "tcb_ipc_buffer tcb = tcb_ipc_buffer tcb'" by auto
  from p show "p \<in> auth_ipc_buffers st t" using same_buffers[OF same(1) t same(2,3)] by simp
qed

lemma no_new_write:
  assumes "authority aag s \<subseteq> state_policy (running aag u) st"
    and "out_of_reach aag W st p" "v \<in> W"
  shows "(v, Types.Write, pasObjectAbs aag p) \<notin> authority aag s"
  using assms state_policy_adds_no_write[of v "pasObjectAbs aag p" "running aag u" st]
  by (auto simp: out_of_reach_def authority_running)

lemma refined_authority:
  "pas_refined (for_state (running aag u) st) s \<Longrightarrow> authority aag s \<subseteq> state_policy (running aag u) st"
  unfolding pas_refined_def asids_for_state irqs_for_state
  using authority_running[of aag u s, unfolded authority_def] by (auto simp: authority_def)

lemma entry_out_of_reach:
  assumes "u \<in> untrusted" "may_run aag untrusted st" "enters aag u ev st" "(r, s) \<in> fst (call_kernel ev st)"
    and p: "out_of_reach aag W st p" "u \<in> W"
  shows "out_of_reach aag W s p
    \<and> underlying_memory (machine_state s) p = underlying_memory (machine_state st) p"
proof -
  have enter: "may_enter (running aag u) ev st" using may_run_may_enter[OF assms(2,1,3)] .
  have int: "integrity (for_state (running aag u) st) {} st s"
    using use_valid[OF assms(4) kernel_entry_integrity] enter by blast
  note no_write = no_new_write[OF refined_authority[OF entry_refined[OF assms(1-4)]] p(1)]
  have objs: "valid_objs s"
    using kernel_entry_keeps_rules[OF assms(1-4)] by (simp add: may_run_def invs_def valid_state_def valid_pspace_def)
  have "p \<notin> auth_ipc_buffers s t" for t
  proof (cases "pasObjectAbs aag t \<in> W")
    case True
    then show ?thesis using buffer_authority[OF _ objs, of p t aag] no_write by blast
  next
    case False
    then show ?thesis using buffers_kept[OF int, of t] p by (auto simp: out_of_reach_def)
  qed
  moreover have "underlying_memory (machine_state s) p = underlying_memory (machine_state st) p"
    by (rule memory_unchanged[OF int]) (use p in \<open>auto simp: out_of_reach_def authority_running\<close>)
  ultimately show ?thesis using no_write p(1) unfolding out_of_reach_def by blast
qed

lemma saved_out_of_reach:
  assumes "may_run aag untrusted st" "u \<in> untrusted" "(r, s) \<in> fst (save_registers tc t st)"
    and p: "out_of_reach aag W st p"
  shows "out_of_reach aag W s p \<and> machine_state s = machine_state st"
proof -
  have "pas_refined (for_state (running aag u) st) s"
    by (rule use_valid[OF assms(3) save_registers_refined may_run_refined[OF assms(1,2)]])
  note no_write = no_new_write[OF refined_authority[OF this] p]
  obtain tcb where s: "kheap st t = Some (TCB tcb)"
      "s = st\<lparr>kheap := (kheap st)(t \<mapsto> TCB (tcb\<lparr>tcb_arch := arch_tcb_context_set tc (tcb_arch tcb)\<rparr>))\<rparr>"
    using registers_saved[OF assms(3)] by blast
  have "auth_ipc_buffers s x = auth_ipc_buffers st x" for x
  proof (cases "x = t")
    case True
    have "kheap s t = Some (TCB (tcb\<lparr>tcb_arch := arch_tcb_context_set tc (tcb_arch tcb)\<rparr>))"
      by (simp add: s(2))
    from same_buffers[OF this s(1)] show ?thesis using True by simp
  qed (simp add: s(2) AARCH64.auth_ipc_buffers_def get_tcb_def)
  then show ?thesis using no_write p s(2) by (simp add: out_of_reach_def)
qed

lemma machine_out_of_reach:
  assumes "only_machine st s" "out_of_reach aag W st p"
  shows "out_of_reach aag W s p"
proof -
  obtain m where s: "s = st\<lparr>machine_state := m\<rparr>" using assms(1) unfolding only_machine_def by blast
  have "authority aag s = authority aag st" by (simp add: s authority_def state_objs_to_policy_def)
  then show ?thesis using assms(2) by (simp add: out_of_reach_def s)
qed

theorem program_step_integrity:
  assumes "may_run aag untrusted st" "u \<in> untrusted" "pasObjectAbs aag (cur_thread st) = u"
    and "(r, s) \<in> fst (do_user_op uop tc st)"
  shows "integrity (for_state (running aag u) st) X st s"
  by (rule use_valid[OF assms(4) do_user_op_respects])
     (use assms(1,3) may_run_refined[OF assms(1,2)] in \<open>auto simp: may_run_def\<close>)

lemma step_out_of_reach:
  assumes "(g, g') \<in> untrusted_step aag untrusted" "may_go_on aag untrusted g"
    and p: "out_of_reach aag W (snd (fst g)) p" "untrusted \<subseteq> W"
  shows "out_of_reach aag W (snd (fst g')) p \<and>
    underlying_memory (machine_state (snd (fst g'))) p = underlying_memory (machine_state (snd (fst g))) p"
proof -
  obtain tc s m e tc' s' m' e' where g: "g = ((tc, s), m, e)" "g' = ((tc', s'), m', e')"
    by (metis prod.exhaust)
  have ok: "may_run aag untrusted s" and p': "out_of_reach aag W s p" using assms(2) p(1) g by simp_all
  from assms(1,2)[unfolded g] show ?thesis
  proof (cases rule: step_cases)
    case (enter u ev s1 r r1)
    note saved = saved_out_of_reach[OF ok enter(1,2) p']
    show ?thesis using entry_out_of_reach[OF enter(1,4,5,3) conjunct1[OF saved] subsetD[OF p(2) enter(1)]] saved by (simp add: g)
  next
    case (compute u uop r)
    have "only_machine s s'"
      by (rule use_valid[OF compute(4) program_only_machine]) (rule only_machine_refl)
    moreover have "underlying_memory (machine_state s') p = underlying_memory (machine_state s) p"
      by (rule memory_unchanged[OF program_step_integrity[OF ok compute(1,2,4)]])
         (use p' subsetD[OF p(2) compute(1)] in \<open>auto simp: out_of_reach_def authority_running\<close>)
    ultimately show ?thesis using machine_out_of_reach p' by (simp add: g)
  next
    case (interrupt r)
    have "only_machine s s'"
      by (rule use_valid[OF interrupt(1) irq_only_machine]) (rule only_machine_refl)
    then show ?thesis using machine_out_of_reach p' irq_may_run[OF ok interrupt(1)] by (simp add: g)
  qed
qed

theorem run_memory_unchanged:
  assumes "(((tc, s), m, e), ((tc', s'), m', e')) \<in> (untrusted_step aag untrusted)\<^sup>*"
    and "may_go_on aag untrusted ((tc, s), m, e)" "out_of_reach aag untrusted s p"
  shows "underlying_memory (machine_state s') p = underlying_memory (machine_state s) p"
proof -
  have "may_go_on aag untrusted g' \<and> out_of_reach aag untrusted (snd (fst g')) p \<and>
      underlying_memory (machine_state (snd (fst g'))) p = underlying_memory (machine_state s) p"
    if "(((tc, s), m, e), g') \<in> (untrusted_step aag untrusted)\<^sup>*" for g'
    using that
  proof (induction rule: rtrancl_induct)
    case (step y z)
    then show ?case using step_goes_on[OF step(2)] step_out_of_reach[OF step(2) _ _ order_refl] by simp
  qed (use assms(2,3) in simp)
  from this[OF assms(1)] show ?thesis by simp
qed

subsection \<open>Capabilities over a run\<close>

definition still_holds :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> cap \<Rightarrow> nat \<Rightarrow> cslot_ptr \<Rightarrow> det_state \<Rightarrow> bool" where
  "still_holds aag untrusted cap n slot s \<longleftrightarrow> (\<exists>c. kheap s (fst slot) = Some (CNode n c) \<and>
     (c (snd slot) = Some cap \<or> (\<exists>caller R. cap = ReplyCap caller False R
        \<and> pasObjectAbs aag caller \<in> untrusted \<and> c (snd slot) = Some NullCap)))"

lemma entry_still_holds:
  assumes "u \<in> untrusted" "integrity (for_state (running aag u) st) X st s"
    and "still_holds aag untrusted cap n slot st" "pasObjectAbs aag (fst slot) \<notin> untrusted"
  shows "still_holds aag untrusted cap n slot s"
proof -
  obtain c where c: "kheap st (fst slot) = Some (CNode n c)"
      "c (snd slot) = Some cap \<or> (\<exists>caller R. cap = ReplyCap caller False R
        \<and> pasObjectAbs aag caller \<in> untrusted \<and> c (snd slot) = Some NullCap)"
    using assms(3) unfolding still_holds_def by blast
  have other: "\<not> is_subject (running aag u) (fst slot)" using assms(1,4) by auto
  from c(2) show ?thesis
  proof
    assume "c (snd slot) = Some cap"
    from capabilities_unchanged[OF assms(2) c(1) other this] assms(1) show ?thesis
      unfolding still_holds_def by auto
  next
    assume "\<exists>caller R. cap = ReplyCap caller False R \<and> pasObjectAbs aag caller \<in> untrusted
      \<and> c (snd slot) = Some NullCap"
    then show ?thesis
      using capabilities_unchanged[OF assms(2) c(1) other, of "snd slot" NullCap]
      unfolding still_holds_def by auto
  qed
qed

lemma step_still_holds:
  assumes "(g, g') \<in> untrusted_step aag untrusted" "may_go_on aag untrusted g"
    and "still_holds aag untrusted cap n slot (snd (fst g))" "pasObjectAbs aag (fst slot) \<notin> untrusted"
  shows "still_holds aag untrusted cap n slot (snd (fst g'))"
proof -
  obtain tc s m e tc' s' m' e' where g: "g = ((tc, s), m, e)" "g' = ((tc', s'), m', e')"
    by (metis prod.exhaust)
  have holds: "still_holds aag untrusted cap n slot s" using assms(3) g by simp
  have machine: ?thesis if "only_machine s s'"
  proof -
    have "kheap s' = kheap s" using that by (auto simp: only_machine_def)
    then show ?thesis using holds by (simp add: g still_holds_def)
  qed
  from assms(1,2)[unfolded g] show ?thesis
  proof (cases rule: step_cases)
    case (enter u ev s1 r r1)
    from registers_saved[OF enter(2)] have "still_holds aag untrusted cap n slot s1"
      using holds by (auto simp: still_holds_def)
    moreover have "integrity (for_state (running aag u) s1) {} s1 s'"
      using use_valid[OF enter(3) kernel_entry_integrity] may_run_may_enter[OF enter(4,1,5)] by blast
    ultimately show ?thesis using entry_still_holds[OF enter(1)] assms(4) by (simp add: g)
  next
    case (compute u uop r)
    show ?thesis
      by (rule machine, rule use_valid[OF compute(4) program_only_machine]) (rule only_machine_refl)
  next
    case (interrupt r)
    show ?thesis
      by (rule machine, rule use_valid[OF interrupt(1) irq_only_machine]) (rule only_machine_refl)
  qed
qed

theorem run_capabilities_unchanged:
  assumes "(((tc, s), m, e), ((tc', s'), m', e')) \<in> (untrusted_step aag untrusted)\<^sup>*"
    and "may_go_on aag untrusted ((tc, s), m, e)"
    and "kheap s p = Some (CNode n c)" "pasObjectAbs aag p \<notin> untrusted" "c slot = Some cap"
  shows "\<exists>c'. kheap s' p = Some (CNode n c') \<and>
    (c' slot = Some cap
     \<or> (\<exists>caller R. cap = ReplyCap caller False R \<and> pasObjectAbs aag caller \<in> untrusted
          \<and> c' slot = Some NullCap))"
proof -
  have "may_go_on aag untrusted g' \<and> still_holds aag untrusted cap n (p, slot) (snd (fst g'))"
    if "(((tc, s), m, e), g') \<in> (untrusted_step aag untrusted)\<^sup>*" for g'
    using that
  proof (induction rule: rtrancl_induct)
    case base
    show ?case using assms(2,3,5) by (simp add: still_holds_def)
  next
    case (step y z)
    then show ?case using step_goes_on[OF step(2)] step_still_holds[OF step(2)] assms(4) by simp
  qed
  from this[OF assms(1)] show ?thesis by (simp add: still_holds_def)
qed

section \<open>The monitor's own kernel calls\<close>

text \<open>
  The monitor controls the other parties, so no policy of l4v's is about it. This section treats
  its kernel calls directly. It shows that they leave the three rules in force, for every untrusted
  party, if the monitor asks only for what \<open>may_do\<close> allows. Those are the calls in
  \<open>platform_sel4.c\<close> and \<open>serve.c\<close>. No proof connects the conditions to that C code.

  \<open>harmless untrusted channels\<close> is one fixed policy that says the same as the three rules. In it
  the grant right never reaches a channel, nobody controls an untrusted party except itself, and
  calls and receives go to channels only. Everything else is allowed. l4v accepts it for each
  untrusted party as the subject. l4v's lemmas about single operations then apply, even while the
  monitor runs, because most of them do not ask whose thread is running. This section proves the
  others again.
\<close>

subsection \<open>The rules as one policy\<close>

definition harmless :: "'a set \<Rightarrow> 'a set \<Rightarrow> 'a auth_graph" where
  "harmless untrusted channels = {(x, a, y).
     (a = Types.Grant \<longrightarrow> x = y \<and> x \<notin> channels)
   \<and> (a = Types.Control \<longrightarrow> x = y \<or> x \<notin> untrusted)
   \<and> (a = Types.Call \<or> a = Types.Receive \<longrightarrow> x = y \<or> y \<in> channels)}"

text \<open>
  \<open>V\<close> adds a limit on writing and sending: \<open>(x, Types.Write, y) \<in> V\<close> says that the party \<open>x\<close> must not get
  the right to write to what \<open>y\<close> owns, and \<open>(x, Types.SyncSend, y) \<in> V\<close> that it must not get the right to
  send there, with or without waiting for an answer. It is empty for the three rules.
  \<open>Agentic_Monitor_Bounds.thy\<close> uses it to show that no party gets a new right to write to protected
  memory, and \<open>Agentic_Domains.thy\<close> that only the supervisor can send to the monitor.
\<close>

abbreviation keeps_out :: "('a \<times> Types.auth \<times> 'a) set \<Rightarrow> 'a \<Rightarrow> Types.auth \<Rightarrow> 'a \<Rightarrow> bool" where
  "keeps_out V x a y \<equiv> (a = Types.Write \<longrightarrow> (x, Types.Write, y) \<notin> V)
     \<and> (a = Types.SyncSend \<or> a = Types.Call \<longrightarrow> (x, Types.SyncSend, y) \<notin> V)"

definition limits :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> 'a set \<Rightarrow> ('a \<times> Types.auth \<times> 'a) set \<Rightarrow> 'a \<Rightarrow> 'a PAS" where
  "limits aag untrusted channels V u = aag\<lparr>pasSubject := u,
     pasPolicy := {(x, a, y). (x, a, y) \<in> harmless untrusted channels \<and> keeps_out V x a y}\<rparr>"

lemma limits_simps [simp]:
  "pasObjectAbs (limits aag untrusted channels V u) = pasObjectAbs aag"
  "pasASIDAbs (limits aag untrusted channels V u) = pasASIDAbs aag"
  "pasIRQAbs (limits aag untrusted channels V u) = pasIRQAbs aag"
  "pasSubject (limits aag untrusted channels V u) = u"
  "pasMayActivate (limits aag untrusted channels V u) = pasMayActivate aag"
  "pasMayEditReadyQueues (limits aag untrusted channels V u) = pasMayEditReadyQueues aag"
  "pasMaySendIrqs (limits aag untrusted channels V u) = pasMaySendIrqs aag"
  "pasDomainAbs (limits aag untrusted channels V u) = pasDomainAbs aag"
  "pasPolicy (limits aag untrusted channels V u)
     = {(x, a, y). (x, a, y) \<in> harmless untrusted channels \<and> keeps_out V x a y}"
  by (simp_all add: limits_def)

lemma in_harmless [simp]:
  "(x, Types.Grant, y) \<in> harmless U C \<longleftrightarrow> x = y \<and> x \<notin> C"
  "(x, Types.Control, y) \<in> harmless U C \<longleftrightarrow> x = y \<or> x \<notin> U"
  "(x, Types.Call, y) \<in> harmless U C \<longleftrightarrow> x = y \<or> y \<in> C"
  "(x, Types.Receive, y) \<in> harmless U C \<longleftrightarrow> x = y \<or> y \<in> C"
  "(x, Types.SyncSend, y) \<in> harmless U C" "(x, Types.Notify, y) \<in> harmless U C"
  "(x, Types.Reset, y) \<in> harmless U C" "(x, Types.Reply, y) \<in> harmless U C"
  "(x, Types.Write, y) \<in> harmless U C" "(x, Types.Read, y) \<in> harmless U C"
  "(x, Types.DeleteDerived, y) \<in> harmless U C" "(x, AAuth b, y) \<in> harmless U C"
  by (auto simp: harmless_def)

lemma harmless_wellformed:
  assumes "u \<in> untrusted" "untrusted \<inter> channels = {}" "\<And>a. (u, a, u) \<notin> V"
  shows "Access.policy_wellformed
    {(x, a, y). (x, a, y) \<in> harmless untrusted channels \<and> keeps_out V x a y} maySendIrqs irqs u"
  using assms unfolding Access.policy_wellformed_def by (auto simp: harmless_def)

lemma authority_limits: "authority (limits aag U C V u) s = authority aag s"
proof -
  have "state_asids_to_policy (limits aag U C V u) s = state_asids_to_policy aag s"
    by (auto simp: AARCH64.state_asids_to_policy_arch_def AARCH64.state_asids_to_policy_aux.simps)
  moreover have "state_irqs_to_policy (limits aag U C V u) s = state_irqs_to_policy aag s"
    by (auto simp: state_irqs_to_policy_aux.simps)
  ultimately show ?thesis by (simp add: authority_def)
qed

lemma nothing_twice: "(u, a, u) \<notin> ({} :: ('a \<times> Types.auth \<times> 'a) set)" by simp

lemma limits_refined:
  assumes "u \<in> U" "U \<inter> C = {}" "\<And>a. (u, a, u) \<notin> V"
  shows "pas_refined (limits aag U C V u) s \<longleftrightarrow>
    authority aag s \<subseteq> {(x, a, y). (x, a, y) \<in> harmless U C \<and> keeps_out V x a y}
    \<and> irq_map_wellformed aag s \<and> tcb_domain_map_wellformed aag s"
proof -
  have "authority aag s = auth_graph_map (pasObjectAbs aag) (state_objs_to_policy s)
      \<union> state_asids_to_policy (limits aag U C V u) s \<union> state_irqs_to_policy (limits aag U C V u) s"
    using authority_limits[of aag U C V u s] by (simp add: authority_def)
  then show ?thesis
    unfolding pas_refined_def
    using harmless_wellformed[OF assms, where maySendIrqs="pasMaySendIrqs aag" and irqs="range (pasIRQAbs aag)"]
    by (simp add: irq_map_wellformed_aux_def tcb_domain_map_wellformed_aux_def conj_ac)
qed

text \<open>
  A channel is a party that is trusted and does not hold the grant right to itself, such as an
  endpoint. The rules in a state are this policy with the channels of that state.
\<close>

definition channels :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> det_state \<Rightarrow> 'a set" where
  "channels aag untrusted s = {c. c \<notin> untrusted \<and> (c, Types.Grant, c) \<notin> authority aag s}"

lemma rules_harmless:
  assumes "u \<in> untrusted" "\<forall>u \<in> untrusted. state_keeps_rules (running aag u) s"
  shows "authority aag s \<subseteq> harmless untrusted (channels aag untrusted s)"
proof clarify
  fix x a y assume e: "(x, a, y) \<in> authority aag s"
  note rules = assms(2)[unfolded state_keeps_rules_iff authority_running running_simps]
  show "(x, a, y) \<in> harmless untrusted (channels aag untrusted s)"
    unfolding harmless_def mem_Collect_eq prod.case channels_def
    using e rules assms(1) by blast
qed

lemma harmless_rules:
  assumes "authority aag s \<subseteq> harmless U C" "U \<inter> C = {}" "u \<in> U"
  shows "state_keeps_rules (running aag u) s"
proof -
  have "(x, a, y) \<in> harmless U C" if "(x, a, y) \<in> authority aag s" for x a y using that assms(1) by blast
  note e = this[of _ Types.Grant, unfolded in_harmless] this[of _ Types.Control, unfolded in_harmless]
    this[of _ Types.Call, unfolded in_harmless] this[of _ Types.Receive, unfolded in_harmless]
  show ?thesis
    unfolding state_keeps_rules_iff authority_running running_simps
    using e assms(2,3) by blast
qed

subsection \<open>Copying, minting, deleting and revoking\<close>

lemma cdt_control:
  assumes "cdt s x = Some y" "\<not> is_transferable (caps_of_state s x)" "pas_refined (limits aag U C V u) s"
  shows "pasObjectAbs aag (fst y) = pasObjectAbs aag (fst x) \<or> pasObjectAbs aag (fst y) \<notin> U"
  using aag_cdt_link_Control[OF assms] by simp

lemma insert_keeps_limits:
  "\<lbrace>pas_refined (limits aag U C V u) and valid_mdb and
    (\<lambda>s. is_transferable_in src s \<longrightarrow> is_transferable_cap cap) and
    K (pasObjectAbs aag (fst src) \<notin> U
       \<and> aag_cap_auth (limits aag U C V u) (pasObjectAbs aag (fst dest)) cap)\<rbrace>
   cap_insert cap src dest
   \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>"
  apply (rule hoare_gen_asm)
  apply (simp add: cap_insert_def)
  apply (rule hoare_pre)
  apply (wp set_cap_pas_refined set_cdt_pas_refined update_cdt_pas_refined hoare_vcg_imp_lift
            hoare_weak_lift_imp hoare_vcg_all_lift set_cap_caps_of_state2
            set_untyped_cap_as_full_cdt_is_original_cap get_cap_wp
            tcb_domain_map_wellformed_lift hoare_vcg_disj_lift
            set_untyped_cap_as_full_is_transferable'
         | simp split del: if_split del: split_paired_All fun_upd_apply
         | strengthen update_one_strg)+
  by (fastforce split: if_split_asm
                 simp: cte_wp_at_caps_of_state pas_refined_refl valid_mdb_def2 mdb_cte_at_def Option.is_none_def
             simp del: split_paired_All
                 dest: cdt_control cap_auth_caps_of_state)

lemma empty_keeps_limits:
  "\<lbrace>pas_refined (limits aag U C V u) and valid_mdb\<rbrace>
   empty_slot slot irqopt
   \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>"
  apply (simp add: empty_slot_def post_cap_deletion_def)
  apply (wpsimp wp: set_cap_pas_refined get_cap_wp set_cdt_pas_refined
                    tcb_domain_map_wellformed_lift hoare_drop_imps)
  by (fastforce simp: cte_wp_at_caps_of_state
                dest: all_childrenD is_transferable_all_children cdt_control)

text \<open>
  The monitor deletes and revokes only capabilities to endpoints and notifications. To delete one
  takes no further steps, unlike a CNode or a thread, which the kernel takes apart.
\<close>

fun channel_cap :: "cap \<Rightarrow> bool" where
  "channel_cap (EndpointCap _ _ _) = True"
| "channel_cap (NotificationCap _ _ _) = True"
| "channel_cap NullCap = True"
| "channel_cap _ = False"

lemma constant_result:
  "f \<lbrace>P\<rbrace> \<Longrightarrow> \<lbrace>P\<rbrace> liftM (\<lambda>_. v) (when b f) \<lbrace>\<lambda>rv s. rv = v \<and> P s\<rbrace>"
  unfolding liftM_def by wpsimp

text \<open>
  The lemmas below carry a second fact \<open>Q\<close> about the state of the processor. It is needed when an
  interrupt cuts a long revocation short.
\<close>

crunch cancel_all_ipc, cancel_all_signals, unbind_maybe_notification
  for its_arch_state[wp]: "\<lambda>s :: det_state. Q (arch_state s)"
  (wp: crunch_wps simp: crunch_simps)

lemma finalise_channel_cap:
  "channel_cap cap \<Longrightarrow> \<lbrace>pas_refined aag and valid_mdb and cte_wp_at channel_cap p and (\<lambda>s. Q (arch_state s))\<rbrace>
     finalise_cap cap final
   \<lbrace>\<lambda>rv s. rv = (NullCap, NullCap) \<and> pas_refined aag s \<and> valid_mdb s \<and> cte_wp_at channel_cap p s \<and> Q (arch_state s)\<rbrace>"
  apply (cases cap; simp)
    apply wpsimp
   apply (rule hoare_weaken_pre,
          rule constant_result[where P="\<lambda>s. pas_refined aag s \<and> valid_mdb s \<and> cte_wp_at channel_cap p s \<and> Q (arch_state s)"])
     apply wpsimp
    apply simp
   apply (rule hoare_weaken_pre,
          rule constant_result[where P="\<lambda>s. pas_refined aag s \<and> valid_mdb s \<and> cte_wp_at channel_cap p s \<and> Q (arch_state s)"])
     apply wpsimp
    apply simp
  done

lemma finalise_slot_channel:
  "\<lbrace>pas_refined aag and valid_mdb and cte_wp_at channel_cap slot and cte_wp_at channel_cap p and (\<lambda>s. Q (arch_state s))\<rbrace>
   rec_del (FinaliseSlotCall slot exposed)
   \<lbrace>\<lambda>rv s. rv = (True, NullCap) \<and> pas_refined aag s \<and> valid_mdb s \<and> cte_wp_at channel_cap p s \<and> Q (arch_state s)\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
  apply (subst rec_del.simps[abs_def])
  apply (rule bindE_wp_fwd[where Q'="\<lambda>cap s. channel_cap cap \<and> pas_refined aag s \<and> valid_mdb s \<and> cte_wp_at channel_cap p s \<and> Q (arch_state s)"])
   apply (wp without_preemption_wp get_cap_wp)
   apply (clarsimp simp: cte_wp_at_caps_of_state)
  apply (rename_tac cap)
  apply (case_tac "\<not> channel_cap cap", simp)
  apply (case_tac "cap = NullCap")
   apply (simp, wp, simp)
  apply (simp split del: if_split)
  apply (rule bindE_wp_fwd[where Q'="\<lambda>_ s. pas_refined aag s \<and> valid_mdb s \<and> cte_wp_at channel_cap p s \<and> Q (arch_state s)"])
   apply (wp without_preemption_wp)
  apply (rule bindE_wp_fwd[where Q'="\<lambda>rv s. rv = (NullCap, NullCap) \<and> pas_refined aag s \<and> valid_mdb s \<and> cte_wp_at channel_cap p s \<and> Q (arch_state s)"])
   apply (simp only: liftE_validE)
   apply (rule hoare_weaken_pre, rule finalise_channel_cap, assumption, simp)
  apply (case_tac "rv \<noteq> (NullCap, NullCap)", simp)
  apply (simp add: cap_removeable_def)
  apply (wp, simp)
  done

lemma empty_keeps_arch_state:
  "empty_slot slot NullCap \<lbrace>\<lambda>s :: det_state. Q (arch_state s)\<rbrace>"
  unfolding empty_slot_def post_cap_deletion_def
  by (wpsimp wp: dxo_wp_weak get_cap_wp simp: set_cdt_def set_original_def)

lemma delete_channel_keeps_limits:
  "\<lbrace>pas_refined (limits aag U C V u) and valid_mdb and cte_wp_at channel_cap slot and cte_wp_at channel_cap p
    and (\<lambda>s. Q (arch_state s))\<rbrace>
   cap_delete slot
   \<lbrace>\<lambda>_ s. pas_refined (limits aag U C V u) s \<and> cte_wp_at channel_cap p s \<and> Q (arch_state s)\<rbrace>"
  unfolding cap_delete_def
  apply (rule validE_valid)
  apply (subst rec_del.simps[abs_def])
  apply (rule bindE_wp[where Q'="\<lambda>_ s. pas_refined (limits aag U C V u) s \<and> cte_wp_at channel_cap p s
      \<and> Q (arch_state s)"])
   apply wpsimp
  apply (rule bindE_wp_fwd)
   apply (rule hoare_weaken_preE, rule hoare_strengthen_postE)
      apply (rule finalise_slot_channel[where p=p and Q=Q and aag="limits aag U C V u"])
     apply assumption
    apply simp
   apply simp
  apply (case_tac "rv \<noteq> (True, NullCap)", simp)
  apply (wpsimp wp: empty_keeps_limits empty_keeps_arch_state empty_slot_cte_wp_at)
  done

text \<open>
  Everything derived from such a capability is one too. So a revocation deletes nothing else.
\<close>

lemma two_in_untyped:
  assumes "is_aligned (p :: machine_word) n" "4 \<le> n" "n < 64"
  shows "\<not> {p .. p + 2 ^ n - 1} \<subseteq> {q}"
proof -
  have large: "(1::machine_word) < 2 ^ n" using assms(2,3) one_less_power[of "2::nat" n]
    by (simp add: word_less_nat_alt)
  have less: "1 \<le> x - 1" if "1 < x" for x :: machine_word using that by uint_arith
  have "(1::machine_word) \<le> 2 ^ n - 1" by (rule less[OF large])
  moreover have "p \<le> p + (2 ^ n - 1)" using is_aligned_no_overflow[OF assms(1)] by (simp add: add_diff_eq)
  ultimately have "p \<le> p + 2 ^ n - 1" "p \<le> p + 1" "p + 1 \<le> p + 2 ^ n - 1"
    using word_random[of p "2 ^ n - 1" 1] word_plus_mono_right[of 1 "2 ^ n - 1" p] by (simp_all add: add_diff_eq)
  then have both: "{p, p + 1} \<subseteq> {p .. p + 2 ^ n - 1}" by simp
  show ?thesis
  proof
    assume "{p .. p + 2 ^ n - 1} \<subseteq> {q}"
    from subset_trans[OF both this] show False by auto
  qed
qed

context Arch begin

lemma channel_cap_from:
  assumes "s \<turnstile> c'" "cap_class c' = PhysicalClass" "cap_range c' \<subseteq> {q}" "ep_at q s \<or> ntfn_at q s"
  shows "channel_cap c'"
proof (cases c')
  case (UntypedCap d p n f)
  then show ?thesis using assms(1,3) two_in_untyped[of p n q]
    by (auto simp: valid_cap_def cap_aligned_def cap_range_def untyped_min_bits_def word_bits_def)
next
  case (ArchObjectCap a)
  then show ?thesis using assms
    by (cases a) (auto simp: valid_cap_def cap_range_def obj_at_def is_ep is_ntfn valid_arch_cap_ref_def
        a_type_def split: if_splits)
qed (use assms in \<open>auto simp: valid_cap_def cap_range_def obj_at_def is_ep is_ntfn is_tcb is_cap_table split: option.splits\<close>)

end

lemma descendant_channel:
  assumes "invs s" "caps_of_state s slot = Some c" "channel_cap c"
    and "child \<in> descendants_of slot (cdt s)"
  shows "cte_wp_at channel_cap child s"
proof -
  have m: "valid_mdb s" using assms(1) by (simp add: invs_mdb)
  then have inc: "descendants_inc (cdt s) (caps_of_state s)"
    and at: "mdb_cte_at (\<lambda>p. \<exists>c. caps_of_state s p = Some c \<and> NullCap \<noteq> c) (cdt s)"
    by (simp_all add: valid_mdb_def swp_def cte_wp_at_caps_of_state)
  from assms(4) obtain q where "cdt s child = Some q"
    unfolding descendants_of_def by (auto dest: tranclD2 simp: cdt_parent_rel_def is_cdt_parent_def)
  with at obtain c' where c': "caps_of_state s child = Some c'"
    unfolding mdb_cte_at_def by (metis surj_pair)
  from assms(4) obtain q' where "cdt s q' = Some slot"
    unfolding descendants_of_def by (auto dest: tranclD simp: cdt_parent_rel_def is_cdt_parent_def)
  with at assms(2) have nonnull: "c \<noteq> NullCap" unfolding mdb_cte_at_def by fastforce
  have v: "s \<turnstile> c" "s \<turnstile> c'" using caps_of_state_valid assms(1,2) c' by blast+
  from inc assms(2,4) c' have "cap_class c' = cap_class c" "cap_range c' \<subseteq> cap_range c"
    unfolding descendants_inc_def by fastforce+
  moreover obtain q where "cap_class c = PhysicalClass" "cap_range c = {q}" "ep_at q s \<or> ntfn_at q s"
    using assms(3) nonnull v(1) by (cases c) (auto simp: cap_range_def valid_cap_def)
  ultimately have "channel_cap c'" using Arch.channel_cap_from[OF v(2)] by simp
  with c' show ?thesis by (simp add: cte_wp_at_caps_of_state)
qed

lemma channel_emptyable:
  "cte_wp_at channel_cap p s \<Longrightarrow> invs s \<Longrightarrow> emptyable p s"
  using emptyable_cte_wp_atD[of channel_cap p s]
  by (fastforce simp: cte_wp_at_caps_of_state is_cap_simps invs_valid_objs elim: channel_cap.elims)

definition revoking where
  "revoking aag Q slot s \<longleftrightarrow> pas_refined aag s \<and> einvs (s :: det_state) \<and> simple_sched_action s
     \<and> cte_wp_at channel_cap slot s \<and> Q (arch_state s)"

lemma delete_goes_on:
  "\<lbrace>revoking (limits aag U C V u) Q slot and cte_wp_at channel_cap p\<rbrace>
   cap_delete p
   \<lbrace>\<lambda>_. revoking (limits aag U C V u) Q slot\<rbrace>"
proof -
  have "\<lbrace>einvs and simple_sched_action and emptyable p\<rbrace> cap_delete p \<lbrace>\<lambda>_. einvs and simple_sched_action\<rbrace>"
    by (rule hoare_weaken_pre, wp, simp)
  from hoare_vcg_conj_lift[OF delete_channel_keeps_limits[where p=slot and Q=Q] this] show ?thesis
    by (rule hoare_strengthen_post[OF hoare_weaken_pre])
       (auto simp: revoking_def invs_mdb channel_emptyable)
qed

lemma preemption_goes_on:
  "\<lbrace>revoking aag Q slot\<rbrace> preemption_point \<lbrace>\<lambda>_. revoking aag Q slot\<rbrace>"
  unfolding revoking_def by (wp preemption_point_inv' | simp add: pas_refined_def)+

lemma revoke_channel_keeps_limits':
  "s \<turnstile> \<lbrace>revoking (limits aag U C V u) Q slot\<rbrace> cap_revoke slot
       \<lbrace>\<lambda>_. revoking (limits aag U C V u) Q slot\<rbrace>, \<lbrace>\<lambda>_. revoking (limits aag U C V u) Q slot\<rbrace>"
proof (induct rule: cap_revoke.induct[where ?a1.0=s])
  case (1 slot s)
  show ?case
    apply (subst cap_revoke.simps)
    apply (rule hoare_pre_spec_validE)
     apply (wp "1.hyps")
            apply (wp preemption_goes_on)[1]
           apply (wp select_ext_weak_wp delete_goes_on
                  | simp split del: if_split | wp (once) hoare_vcg_const_imp_lift hoare_drop_imps)+
    apply (simp add: revoking_def cte_wp_at_caps_of_state)
    apply (intro ballI, elim conjE exE)
    by (rule descendant_channel[unfolded cte_wp_at_caps_of_state])
qed

lemma revoke_channel_keeps_limits:
  "\<lbrace>pas_refined (limits aag U C V u) and einvs and simple_sched_action and cte_wp_at channel_cap slot
     and (\<lambda>s. Q (arch_state s))\<rbrace>
   cap_revoke slot
   \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>, \<lbrace>\<lambda>_ s. pas_refined (limits aag U C V u) s \<and> Q (arch_state s)\<rbrace>"
  by (rule hoare_weaken_preE[OF hoare_strengthen_postE[OF
        use_spec(2)[OF revoke_channel_keeps_limits'[where Q=Q and aag=aag and U=U and C=C and V=V and u=u]]]])
     (auto simp: revoking_def)

subsection \<open>Mapping and unmapping pages\<close>

text \<open>
  The monitor maps a page for a domain and keeps the capability to the page itself. A mapped page
  gives the right to read or write, which the rules do not limit. \<open>writes_within\<close> says that
  a new mapping gives no right to write that \<open>V\<close> rules out, and \<open>cap_within\<close> says the same of a
  capability that the party \<open>l\<close> gets.
\<close>

context Arch begin

definition entry_within :: "'a PAS \<Rightarrow> ('a \<times> Types.auth \<times> 'a) set \<Rightarrow> pte \<Rightarrow> vm_level \<Rightarrow> bool" where
  "entry_within aag V pte level \<longleftrightarrow> (\<forall>q sz A x z. pte_ref2 level pte = Some (q, sz, A) \<and> Types.Write \<in> A
     \<and> x \<in> ptr_range q sz \<longrightarrow> (z, Types.Write, pasObjectAbs aag x) \<notin> V)"

definition cap_within :: "'a PAS \<Rightarrow> ('a \<times> Types.auth \<times> 'a) set \<Rightarrow> 'a \<Rightarrow> cap \<Rightarrow> bool" where
  "cap_within aag V l cap \<longleftrightarrow> (\<forall>a \<in> {Types.Write, Types.SyncSend}. a \<in> cap_auth_conferred cap
     \<longrightarrow> (\<forall>x \<in> obj_refs_ac cap. (l, a, pasObjectAbs aag x) \<notin> V))"

fun writes_within :: "'a PAS \<Rightarrow> ('a \<times> Types.auth \<times> 'a) set \<Rightarrow> page_invocation \<Rightarrow> bool" where
  "writes_within aag V (PageMap cap slot (pte, _, level)) =
     (entry_within aag V pte level \<and> cap_within aag V (pasObjectAbs aag (fst slot)) (ArchObjectCap cap))"
| "writes_within aag V _ = True"

lemma nothing_ruled_out [simp]: "writes_within aag {} i"
  by (cases "(aag, {} :: ('a \<times> Types.auth \<times> 'a) set, i)" rule: writes_within.cases) (simp_all add: entry_within_def cap_within_def)

lemma unmapped_auth:
  "aag_cap_auth aag l (ArchObjectCap (FrameCap p R sz dev m))
    \<Longrightarrow> aag_cap_auth aag l (ArchObjectCap (update_map_data (FrameCap p R sz dev m) None))"
  by (simp add: aag_cap_auth_def update_map_data_def cap_auth_conferred_def arch_cap_auth_conferred_def
      cap_links_asid_slot_def label_owns_asid_slot_def cap_links_irq_def)

lemma page_unmap_keeps_limits:
  "\<lbrace>pas_refined (limits aag U C V u) and invs and valid_page_inv (PageUnmap cap ct_slot)
      and K (pasObjectAbs aag (fst ct_slot) \<notin> U)\<rbrace>
   perform_pg_inv_unmap cap ct_slot
   \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>"
  unfolding perform_pg_inv_unmap_def
  apply (strengthen invs_psp_aligned invs_vspace_objs invs_arch_state
         | wpsimp wp: unmap_page_pas_refined set_cap_pas_refined_not_transferable
                      unmap_page_invs get_cap_wp hoare_vcg_all_lift hoare_vcg_imp_lift)+
  apply (clarsimp simp: valid_page_inv_def valid_arch_cap_def cte_wp_at_caps_of_state wellformed_mapdata_def)
  apply (rule conjI)
   apply (clarsimp; drule(1) cap_auth_caps_of_state; simp add: unmapped_auth)
  apply (clarsimp; drule(1) cap_auth_caps_of_state; simp add: unmapped_auth)
  done

lemma harmless_page:
  assumes "\<not> is_PageTablePTE pte" "pte_ref2 level pte = Some (p, sz, A)" "a \<in> A" "y \<in> ptr_range p sz"
    "entry_within aag V pte level"
  shows "(x, a, pasObjectAbs aag y) \<in> {(x, a, y). (x, a, y) \<in> harmless U C \<and> keeps_out V x a y}"
proof -
  have "a = Types.Read \<or> a = Types.Write" using assms(1-3) by (cases pte; auto simp: pte_ref2_def dest!: page_auth)
  then show ?thesis using assms(2-5) unfolding entry_within_def by auto
qed

lemma frame_harmless:
  "x \<notin> U \<Longrightarrow> cap_within aag V x (ArchObjectCap (FrameCap p R sz dev m))
    \<Longrightarrow> aag_cap_auth (limits aag U C V u) x (ArchObjectCap (FrameCap p R sz dev m))"
  by (auto simp: aag_cap_auth_def cap_within_def cap_auth_conferred_def arch_cap_auth_conferred_def
      cap_links_asid_slot_def cap_links_irq_def label_owns_asid_slot_def in_harmless dest: page_auth)

lemma held_within:
  assumes "pas_refined (limits aag U C V u) s" "caps_of_state s slot = Some cap"
  shows "cap_within aag V (pasObjectAbs aag (fst slot)) cap"
  using cap_auth_caps_of_state[OF assms(2,1)] by (auto simp: aag_cap_auth_def cap_within_def)

lemma page_map_keeps_limits':
  assumes g: "g = limits aag U C V u"
    and within: "writes_within aag V (PageMap cap ct_slot (pte, slot, level))"
  shows   "\<lbrace>pas_refined g and invs and valid_page_inv (PageMap cap ct_slot (pte,slot,level))
      and K (pasObjectAbs aag (fst ct_slot) \<notin> U)\<rbrace>
   perform_pg_inv_map cap ct_slot pte slot level
   \<lbrace>\<lambda>_. pas_refined g\<rbrace>"
  unfolding perform_pg_inv_map_def invalidate_tlb_by_asid_va_def cleanCacheRange_PoU_def cleanByVA_PoU_def
  apply wp
        apply wpsimp
       apply wp
      apply (wpsimp wp: hoare_vcg_if_lift hoare_vcg_imp_lift)
     apply (rule_tac Q'="\<lambda>_. pas_refined g" in hoare_strengthen_post)
      apply (simp add: pas_refined_def state_objs_to_policy_def)
      apply wp
      apply wps
      apply (rule state_vrefs_store_NonPageTablePTE_wp)
     apply (clarsimp simp: pas_refined_def)
    apply (rule_tac Q'="\<lambda>_. invs and pas_refined g and K (\<not> is_PageTablePTE pte)
                                 and same_ref (pte,slot,level) (ArchObjectCap cap)"
                 in hoare_strengthen_post[rotated])
     apply (clarsimp simp: pas_refined_def)
     apply (rule conjI)
      apply clarsimp
      apply (intro exI, rule conjI, assumption)
      apply clarsimp
      apply (rule conjI)
       prefer 2
       apply clarsimp
       apply (erule_tac A="state_asids_to_policy_aux _ _ _ _" in subsetD)
       apply (erule state_asids_to_policy_aux.cases)
         apply (fastforce dest: sata_asid)
        apply (clarsimp simp: cte_wp_at_caps_of_state)
        apply (clarsimp simp only: split: if_splits)
         apply (clarsimp simp: vs_refs_aux_def split: pt.splits)
        apply (erule sata_asid_lookup)
        apply assumption
       apply (fastforce dest: sata_asidpool)
      apply (clarsimp simp: auth_graph_map_def)
      apply (erule state_bits_to_policy.cases)
             apply (fastforce dest: sbta_caps simp: state_objs_to_policy_def)
            apply (fastforce dest: sbta_untyped simp: state_objs_to_policy_def)
           apply (fastforce dest: sbta_ts simp: state_objs_to_policy_def)
          apply (fastforce dest: sbta_bounds simp: state_objs_to_policy_def)
         apply (fastforce dest: sbta_cdt simp: state_objs_to_policy_def)
        apply (fastforce dest: sbta_cdt_transferable simp: state_objs_to_policy_def)
       apply (clarsimp split: if_split_asm)
        apply (clarsimp simp: vs_refs_aux_def)
        apply (case_tac "levela = asid_pool_level")
         apply (fastforce dest!: vs_lookup_slot_no_asid
                           simp: ptes_of_Some pts_of_Some aobjs_of_Some obj_at_def)
        apply (clarsimp simp: pt_upd_def split: pt.splits)
         apply (clarsimp simp: graph_of_def split: if_split_asm)
          apply (clarsimp simp: same_ref_def)
          apply (drule (1) vs_lookup_slot_unique_level; clarsimp)
          apply (subst g, simp only: limits_simps, erule (3) harmless_page)
          using within apply (simp add: g entry_within_def)
         apply (clarsimp simp: same_ref_def)
         apply (drule (1) vs_lookup_slot_unique_level; clarsimp)
         apply (subst (asm) vs_lookup_slot_table_unfold; clarsimp)
         apply (erule subsetD)
         apply (clarsimp simp: state_objs_to_policy_def)
         apply (rule exI, rule conjI, rule refl)+
         apply (rule sbta_vref)
         apply (erule state_vrefsD)
           apply (fastforce simp: ptes_of_Some pts_of_Some vspace_objs_of_Some obj_at_def)
          apply fastforce
         apply (fastforce simp: vs_refs_aux_def graph_of_def)
        apply (clarsimp simp: graph_of_def split: if_split_asm)
         apply (clarsimp simp: same_ref_def)
         apply (drule (1) vs_lookup_slot_unique_level; clarsimp)
         apply (subst g, simp only: limits_simps, erule (3) harmless_page)
         using within apply (simp add: g entry_within_def)
        apply (clarsimp simp: same_ref_def)
        apply (drule (1) vs_lookup_slot_unique_level; clarsimp)
        apply (subst (asm) vs_lookup_slot_table_unfold; clarsimp)
        apply (erule subsetD)
        apply (clarsimp simp: state_objs_to_policy_def level_type_def)
        apply (rule exI, rule conjI, rule refl)+
        apply (rule sbta_vref)
        apply (erule state_vrefsD)
          apply (fastforce simp: ptes_of_Some pts_of_Some vspace_objs_of_Some obj_at_def)
         apply fastforce
        apply (fastforce simp: vs_refs_aux_def graph_of_def)
       apply (fastforce dest: sbta_vref simp: state_objs_to_policy_def)
      apply (fastforce simp: sbta_href state_objs_to_policy_def)
     apply (clarsimp simp: same_ref_def)
    apply (wpsimp wp: arch_update_cap_invs_map set_cap_pas_refined_not_transferable)
   apply wp
  apply (clarsimp simp: valid_page_inv_def cte_wp_at_caps_of_state
                        is_frame_cap_def is_arch_update_def cap_master_cap_def
                 split: arch_cap.splits)
  apply (rule conjI)
   apply (fastforce dest: vs_lookup_slot_unique_level simp: same_ref_def parent_for_refs_def)
  apply (unfold g)
  apply (rule conjI)
   apply (fastforce dest: caps_of_state_valid simp: valid_arch_cap_def valid_cap_def cap_aligned_def)
  using within apply (fastforce simp: frame_harmless)
  done

lemma page_map_keeps_limits:
  "\<lbrace>pas_refined (limits aag U C V u) and invs and valid_page_inv (PageMap cap ct_slot (pte, slot, level))
      and K (pasObjectAbs aag (fst ct_slot) \<notin> U \<and> writes_within aag V (PageMap cap ct_slot (pte, slot, level)))\<rbrace>
   perform_pg_inv_map cap ct_slot pte slot level
   \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>"
proof (cases "writes_within aag V (PageMap cap ct_slot (pte, slot, level))")
  case True
  show ?thesis by (rule hoare_weaken_pre[OF page_map_keeps_limits'[OF refl True]]) auto
next
  case False
  show ?thesis by (rule validI) (simp add: False del: writes_within.simps)
qed

fun frame_slot :: "page_invocation \<Rightarrow> cslot_ptr option" where
  "frame_slot (PageMap _ slot _) = Some slot"
| "frame_slot (PageUnmap _ slot) = Some slot"
| "frame_slot _ = None"

lemma page_keeps_limits:
  "\<lbrace>pas_refined (limits aag U C V u) and invs and valid_page_inv i
      and K ((\<forall>slot. frame_slot i = Some slot \<longrightarrow> pasObjectAbs aag (fst slot) \<notin> U) \<and> writes_within aag V i)\<rbrace>
   perform_page_invocation i
   \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>"
  unfolding perform_page_invocation_def perform_flush_def
  apply (wpsimp wp: page_map_keeps_limits page_unmap_keeps_limits)
  apply auto
  done

end

subsection \<open>One call\<close>

text \<open>
  \<open>may_ask\<close> lists the calls that the monitor may make, as the kernel sees them after it has looked
  up the capabilities. It may copy or mint a capability that no untrusted party holds, if it leads
  to a channel and has no grant right. It may delete and revoke capabilities to endpoints and
  notifications, suspend and resume untrusted threads, read the registers of a thread without
  suspending it, set a priority, signal, and map and unmap a page with a capability that no
  untrusted party holds.
\<close>

fun may_give :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> cap \<Rightarrow> bool" where
  "may_give aag chans NullCap = True"
| "may_give aag chans (EndpointCap ep _ R) = (AllowGrant \<notin> R \<and> pasObjectAbs aag ep \<in> chans)"
| "may_give aag chans (NotificationCap n _ _) = (pasObjectAbs aag n \<in> chans)"
| "may_give aag chans _ = False"

definition may_ask :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> 'a set \<Rightarrow> invocation \<Rightarrow> det_state \<Rightarrow> bool" where
  "may_ask aag untrusted chans i s = (case i of
     InvokeCNode (InsertCall cap src dest) \<Rightarrow>
       pasObjectAbs aag (fst src) \<notin> untrusted \<and> may_give aag chans cap
   | InvokeCNode (DeleteCall slot) \<Rightarrow> cte_wp_at channel_cap slot s
   | InvokeCNode (RevokeCall slot) \<Rightarrow> cte_wp_at channel_cap slot s
   | InvokeTCB (tcb_invocation.Suspend t) \<Rightarrow> pasObjectAbs aag t \<in> untrusted
   | InvokeTCB (tcb_invocation.Resume t) \<Rightarrow> pasObjectAbs aag t \<in> untrusted
   | InvokeTCB (tcb_invocation.ThreadControl t slot None None prio None None None) \<Rightarrow> True
   | InvokeTCB (tcb_invocation.ReadRegisters t sus n arch) \<Rightarrow> \<not> sus
   | InvokeNotification ntfn badge \<Rightarrow> True
   | InvokeArchObject (AARCH64_A.InvokePage p) \<Rightarrow>
       (\<forall>slot. Arch.frame_slot p = Some slot \<longrightarrow> pasObjectAbs aag (fst slot) \<notin> untrusted)
   | _ \<Rightarrow> False)"

lemma given_auth:
  "may_give aag C cap \<Longrightarrow> Arch.cap_within aag V l cap \<Longrightarrow> aag_cap_auth (limits aag U C V u) l cap"
  by (cases cap) (auto simp: aag_cap_auth_def Arch.cap_within_def cap_auth_conferred_def cap_rights_to_auth_def
      cap_links_irq_def cap_links_asid_slot_def split: if_splits)

lemma same_limits:
  assumes "u \<in> U" "v \<in> U" "U \<inter> C = {}" "\<And>v a. (v, a, v) \<notin> V"
  shows "pas_refined (limits aag U C V u) s = pas_refined (limits aag U C V v) s"
  using assms by (simp add: limits_refined)

lemma assume_first:
  assumes "P \<Longrightarrow> \<lbrace>R\<rbrace> f \<lbrace>Q\<rbrace>, \<lbrace>E\<rbrace>" "\<And>s. R' s \<Longrightarrow> P \<and> R s"
  shows "\<lbrace>R'\<rbrace> f \<lbrace>Q\<rbrace>, \<lbrace>E\<rbrace>"
  using assms unfolding validE_def valid_def by blast

lemma refused: "(\<And>s. \<not> R s) \<Longrightarrow> \<lbrace>R\<rbrace> f \<lbrace>Q\<rbrace>, \<lbrace>E\<rbrace>"
  unfolding validE_def valid_def by blast

lemma thread_keeps_limits:
  assumes "u \<in> U" "U \<inter> C = {}" "\<And>v a. (v, a, v) \<notin> V" "pasObjectAbs aag t \<in> U"
  shows "\<lbrace>pas_refined (limits aag U C V u) and invs and tcb_at t\<rbrace> suspend t \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>"
    and "\<lbrace>pas_refined (limits aag U C V u) and invs and tcb_at t\<rbrace> restart t \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>"
  unfolding same_limits[OF assms(1,4,2,3)]
  by (wpsimp wp: suspend_pas_refined restart_pas_refined)+

context Arch begin

lemma arch_keeps_limits:
  "\<lbrace>pas_refined (limits aag U C V u) and einvs and simple_sched_action and valid_invocation (InvokeArchObject i)
      and may_ask aag U C (InvokeArchObject i) and (\<lambda>s. Q (arch_state s))
      and K (\<forall>p. i = InvokePage p \<longrightarrow> writes_within aag V p)\<rbrace>
    perform_invocation blocking calling (InvokeArchObject i)
    \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>, \<lbrace>\<lambda>_ s. pas_refined (limits aag U C V u) s \<and> Q (arch_state s)\<rbrace>"
proof (cases i)
  case (InvokePage p)
  show ?thesis unfolding InvokePage
    apply (wpsimp wp: page_keeps_limits simp: arch_perform_invocation_def)
    apply (auto simp: may_ask_def valid_arch_inv_def)
    done
qed (rule refused, simp add: may_ask_def)+

end

definition request_within :: "'a PAS \<Rightarrow> ('a \<times> Types.auth \<times> 'a) set \<Rightarrow> invocation \<Rightarrow> bool" where
  "request_within aag V i \<longleftrightarrow> (\<forall>p. i = InvokeArchObject (AARCH64_A.InvokePage p) \<longrightarrow> Arch.writes_within aag V p)
     \<and> (\<forall>cap src dest. i = InvokeCNode (InsertCall cap src dest) \<longrightarrow> Arch.cap_within aag V (pasObjectAbs aag (fst dest)) cap)"

lemma nothing_requested [simp]: "request_within aag {} i"
  by (simp add: request_within_def Arch.nothing_ruled_out Arch.cap_within_def)

lemma perform_keeps_limits:
  assumes "u \<in> U" "U \<inter> C = {}" "\<And>v a. (v, a, v) \<notin> V" "request_within aag V i"
  shows "\<lbrace>pas_refined (limits aag U C V u) and einvs and simple_sched_action and valid_invocation i
      and may_ask aag U C i and (\<lambda>s. Q (arch_state s))\<rbrace>
    perform_invocation blocking calling i
    \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>, \<lbrace>\<lambda>_ s. pas_refined (limits aag U C V u) s \<and> Q (arch_state s)\<rbrace>"
proof (cases i)
  case (InvokeNotification n b)
  then show ?thesis by (wpsimp wp: send_signal_pas_refined)
next
  case (InvokeTCB j)
  show ?thesis
  proof (cases j)
    case (Suspend t)
    show ?thesis unfolding InvokeTCB Suspend may_ask_def
      by (rule assume_first[where P="pasObjectAbs aag t \<in> U" and
              R="pas_refined (limits aag U C V u) and invs and tcb_at t"];
            wpsimp wp: thread_keeps_limits[OF assms(1-3)])+
  next
    case (Resume t)
    show ?thesis unfolding InvokeTCB Resume may_ask_def
      by (rule assume_first[where P="pasObjectAbs aag t \<in> U" and
              R="pas_refined (limits aag U C V u) and invs and tcb_at t"];
            wpsimp wp: thread_keeps_limits[OF assms(1-3)])+
  next
    case (ThreadControl t slot ep mcp prio cr vr buf)
    then show ?thesis unfolding InvokeTCB may_ask_def
      by (cases ep; cases mcp; cases cr; cases vr; cases buf)
         (wpsimp simp: option_update_thread_def)+
  next
    case (ReadRegisters t susp n arch)
    show ?thesis unfolding InvokeTCB ReadRegisters may_ask_def
      by (cases susp) (rule refused, simp, wpsimp)
  qed (rule refused, simp add: InvokeTCB may_ask_def)+
next
  case (InvokeCNode j)
  show ?thesis
  proof (cases j)
    case (InsertCall cap src dest)
    have "Arch.cap_within aag V (pasObjectAbs aag (fst dest)) cap"
      using assms(4) unfolding request_within_def InvokeCNode InsertCall by blast
    then show ?thesis unfolding InvokeCNode InsertCall
      apply -
      apply (wpsimp wp: insert_keeps_limits simp: invoke_cnode_def)
      apply (auto simp: may_ask_def given_auth invs_mdb cte_wp_at_caps_of_state is_derived_is_transferable)
      done
  next
    case (DeleteCall slot)
    show ?thesis unfolding InvokeCNode DeleteCall
      apply (simp add: invoke_cnode_def)
      apply (rule bindE_wp_fwd)
       apply (rule hoare_weaken_preE, rule hoare_strengthen_postE,
              rule valid_validE[OF delete_channel_keeps_limits[where p=slot and Q=Q and aag=aag and U=U and C=C and V=V and u=u]])
         apply assumption
        apply clarsimp
       apply (auto simp: may_ask_def invs_mdb)[1]
      apply wpsimp
      done
  next
    case (RevokeCall slot)
    show ?thesis unfolding InvokeCNode RevokeCall
      apply (wpsimp wp: revoke_channel_keeps_limits simp: invoke_cnode_def)
      apply (auto simp: may_ask_def)
      done
  qed (rule refused, simp add: InvokeCNode may_ask_def)+
next
  case (InvokeArchObject j)
  show ?thesis
    unfolding InvokeArchObject
    by (rule hoare_weaken_preE, rule Arch.arch_keeps_limits)
       (use assms(4) in \<open>auto simp: request_within_def InvokeArchObject\<close>)
qed (rule refused, simp add: may_ask_def)+

subsection \<open>What the monitor asks for\<close>

text \<open>
  The monitor names a capability by its address, and puts the request in its registers and message
  buffer. \<open>look_up\<close> and \<open>decode\<close> are the parts of the kernel's \<open>handle_invocation\<close> that turn this
  into a capability and a request. \<open>finds_capabilities\<close> says that the addresses lead to
  capabilities, so that the kernel raises no fault, and \<open>asks s i\<close> that the request is \<open>i\<close>.
\<close>

definition look_up :: "obj_ref \<Rightarrow> message_info \<Rightarrow> cap_ref
    \<Rightarrow> (det_state, fault + cslot_ptr \<times> cap \<times> (cap \<times> cslot_ptr) list \<times> obj_ref option) nondet_monad" where
  "look_up thread info ptr = doE
     (cap, slot) \<leftarrow> cap_fault_on_failure (of_bl ptr) False $ lookup_cap_and_slot thread ptr;
     buffer \<leftarrow> liftE $ lookup_ipc_buffer False thread;
     extracaps \<leftarrow> lookup_extra_caps thread buffer info;
     returnOk (slot, cap, extracaps, buffer)
   odE"

definition decode where
  "decode thread info ptr = (\<lambda>(slot, cap, extracaps, buffer). doE
     args \<leftarrow> liftE $ get_mrs thread buffer info;
     decode_invocation (mi_label info) args ptr slot cap extracaps
   odE)"

definition message :: "message_info \<Rightarrow> cap_ref \<Rightarrow> det_state \<Rightarrow> bool" where
  "message info ptr s \<longleftrightarrow> (info, s) \<in> fst (get_message_info (cur_thread s) s)
     \<and> (ptr, s) \<in> fst ((liftM data_to_cptr $ as_user (cur_thread s) $ getRegister cap_register) s)"

definition finds_capabilities :: "det_state \<Rightarrow> bool" where
  "finds_capabilities s \<longleftrightarrow> (\<forall>info ptr f. message info ptr s \<longrightarrow> (Inl f, s) \<notin> fst (look_up (cur_thread s) info ptr s))"

definition asks :: "det_state \<Rightarrow> invocation \<Rightarrow> bool" where
  "asks s i \<longleftrightarrow> (\<exists>info ptr found. message info ptr s \<and> (Inr found, s) \<in> fst (look_up (cur_thread s) info ptr s)
     \<and> (Inr i, s) \<in> fst (decode (cur_thread s) info ptr found s))"

lemma remember:
  assumes "\<And>P. f \<lbrace>P\<rbrace>"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> f \<lbrace>\<lambda>r s. s = st \<and> (r, st) \<in> fst (f st)\<rbrace>"
  using use_valid[OF _ assms[of "\<lambda>s. s = st"]] by (auto simp: valid_def)

lemma remember_both:
  assumes "\<And>P. f \<lbrace>P\<rbrace>" "\<lbrace>R\<rbrace> f \<lbrace>Q\<rbrace>, -"
  shows "\<lbrace>\<lambda>s. s = st \<and> R st\<rbrace> f \<lbrace>\<lambda>r s. s = st \<and> (Inr r, st) \<in> fst (f st) \<and> Q r st\<rbrace>,
    \<lbrace>\<lambda>e s. s = st \<and> (Inl e, st) \<in> fst (f st)\<rbrace>"
  using use_valid[OF _ assms(1)[of "\<lambda>s. s = st"]] assms(2)
  unfolding validE_def validE_R_def valid_def by (fastforce split: sum.splits)

lemma look_up_inv: "look_up t info ptr \<lbrace>P\<rbrace>"
  unfolding look_up_def by (wpsimp | wp (once) hoare_drop_imps)+

lemma decode_inv: "decode t info ptr found \<lbrace>P\<rbrace>"
  unfolding decode_def by (cases found) wpsimp

fun decodable :: "cslot_ptr \<times> cap \<times> (cap \<times> cslot_ptr) list \<times> obj_ref option \<Rightarrow> det_state \<Rightarrow> bool" where
  "decodable (slot, cap, excaps, _) s \<longleftrightarrow> (valid_cap cap and invs and cte_wp_at ((=) cap) slot
           and real_cte_at slot
           and ex_cte_cap_to slot
           and (\<lambda>s. \<forall>r\<in>zobj_refs cap. ex_nonz_cap_to r s)
           and (\<lambda>s. \<forall>r\<in>cte_refs cap (interrupt_irq_node s). ex_cte_cap_to r s)
           and (\<lambda>s. \<forall>cap \<in> set excaps. \<forall>r\<in>cte_refs (fst cap) (interrupt_irq_node s). ex_cte_cap_to r s)
           and (\<lambda>s. \<forall>x \<in> set excaps. s \<turnstile> (fst x))
           and (\<lambda>s. \<forall>x \<in> set excaps. \<forall>r\<in>zobj_refs (fst x). ex_nonz_cap_to r s)
           and (\<lambda>s. \<forall>x \<in> set excaps. cte_wp_at ((=) (fst x)) (snd x) s)
           and (\<lambda>s. \<forall>x \<in> set excaps. real_cte_at (snd x) s)
           and (\<lambda>s. \<forall>x \<in> set excaps. ex_cte_cap_wp_to is_cnode_cap (snd x) s)
           and (\<lambda>s. \<forall>x \<in> set excaps. cte_wp_at (interrupt_derived (fst x)) (snd x) s)) s"

lemma look_up_decodable: "\<lbrace>invs\<rbrace> look_up t info ptr \<lbrace>decodable\<rbrace>, -"
  unfolding look_up_def
  apply (wp | simp add: split_def)+
  apply (auto simp: invs_valid_objs)
  done

lemma decode_valid: "\<lbrace>decodable found\<rbrace> decode t info ptr found \<lbrace>valid_invocation\<rbrace>, -"
  unfolding decode_def by (cases found) wpsimp

lemma handle_invocation_alt:
  "handle_invocation calling blocking = (doE
    thread \<leftarrow> liftE $ gets cur_thread;
    info \<leftarrow> without_preemption $ get_message_info thread;
    ptr \<leftarrow> without_preemption $ liftM data_to_cptr $ as_user thread $ getRegister cap_register;
    syscall (look_up thread info ptr)
      (\<lambda>fault. when blocking $ handle_fault thread fault)
      (decode thread info ptr)
      (\<lambda>err. when calling $ reply_from_kernel thread $ msg_from_syscall_error err)
      (\<lambda>oper. doE
            without_preemption $ set_thread_state thread Restart;
            reply \<leftarrow> perform_invocation blocking calling oper;
            without_preemption $ do
                state \<leftarrow> get_thread_state thread;
                case state of
                      Restart \<Rightarrow> do
                          when calling $ reply_from_kernel thread (0, reply);
                          set_thread_state thread Running
                      od
                    | _ \<Rightarrow> return ()
            od
       odE)
  odE)"
  unfolding handle_invocation_def look_up_def decode_def by (rule refl)

lemma may_ask_restart:
  "set_thread_state t st \<lbrace>may_ask aag U C i\<rbrace>"
proof (cases i)
  case (InvokeCNode j)
  then show ?thesis unfolding may_ask_def[abs_def] by (cases j) (simp, (wp hoare_vcg_prop)?)+
qed (simp add: may_ask_def[abs_def], (wp hoare_vcg_prop)?)+

lemma handle_invocation_keeps_limits:
  assumes "u \<in> U" "U \<inter> C = {}" "\<And>v a. (v, a, v) \<notin> V"
    and st: "pas_refined (limits aag U C V u) st" "einvs st" "ct_active st" "schact_is_rct st" "Q (arch_state st)"
    and may: "finds_capabilities st" "\<And>i. asks st i \<Longrightarrow> may_ask aag U C i st"
      "\<And>i. asks st i \<Longrightarrow> request_within aag V i"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking
    \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>, \<lbrace>\<lambda>_ s. pas_refined (limits aag U C V u) s \<and> Q (arch_state s)\<rbrace>"
proof -
  let ?L = "limits aag U C V u" and ?t = "cur_thread st"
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
       odE \<lbrace>\<lambda>_. pas_refined ?L\<rbrace>, \<lbrace>\<lambda>_ s. pas_refined ?L s \<and> Q (arch_state s)\<rbrace>" for i
    apply (rule assume_first[where P="asks st i" and R="\<lambda>s. s = st \<and> valid_invocation i st \<and> asks st i"])
     apply (wpsimp wp: set_thread_state_pas_refined hoare_drop_imps)
        apply (rule perform_keeps_limits[OF assms(1-3) may(3)], assumption)
       apply (wpsimp wp: set_thread_state_pas_refined sts_invs_minor2 set_thread_state_runnable_valid_sched
           may_ask_restart)+
    using st may(2)
    apply (auto simp: ct_in_state_def schact_is_rct_def simple_sched_action_def elim!: pred_tcb_weakenE st_tcb_ex_cap
              dest: st_tcb_at_idle_thread simp: st_tcb_at_tcb_at runnable_eq_active)
    done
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
       odE) \<lbrace>\<lambda>_. pas_refined ?L\<rbrace>, \<lbrace>\<lambda>_ s. pas_refined ?L s \<and> Q (arch_state s)\<rbrace>"
    if m: "message info ptr st" for info ptr
  proof (rule syscall_valid[where P_flt="\<lambda>_ _. False" and P_err="\<lambda>_ s. s = st"
          and P_no_err="\<lambda>i s. s = st \<and> valid_invocation i st \<and> asks st i"
          and P_no_flt="\<lambda>found s. s = st \<and> (Inr found, st) \<in> fst (look_up ?t info ptr st) \<and> decodable found st"])
    show "\<lbrace>\<lambda>s. s = st\<rbrace> when calling $ reply_from_kernel ?t $ msg_from_syscall_error err \<lbrace>\<lambda>_. pas_refined ?L\<rbrace>" for err
      using st(1) by wpsimp
    show "\<lbrace>\<lambda>s. s = st \<and> (Inr found, st) \<in> fst (look_up ?t info ptr st) \<and> decodable found st\<rbrace>
        decode ?t info ptr found \<lbrace>\<lambda>i s. s = st \<and> valid_invocation i st \<and> asks st i\<rbrace>, \<lbrace>\<lambda>_ s. s = st\<rbrace>" for found
    proof (rule assume_first[OF hoare_strengthen_postE[OF remember_both[OF decode_inv decode_valid]]])
      show "s = st \<and> (Inr found, st) \<in> fst (look_up ?t info ptr st) \<and> decodable found st
        \<Longrightarrow> (Inr found, st) \<in> fst (look_up ?t info ptr st) \<and> s = st \<and> decodable found st" for s by simp
    qed (use m in \<open>unfold asks_def, blast+\<close>)
    show "\<lbrace>\<lambda>s. s = st\<rbrace> look_up ?t info ptr
        \<lbrace>\<lambda>found s. s = st \<and> (Inr found, st) \<in> fst (look_up ?t info ptr st) \<and> decodable found st\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
      by (rule hoare_weaken_preE[OF hoare_strengthen_postE[OF remember_both[OF look_up_inv look_up_decodable]]])
         (use m may(1) st(2) in \<open>auto simp: finds_capabilities_def\<close>)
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

subsection \<open>Answering and waiting\<close>

lemma delete_one_keeps_limits:
  "\<lbrace>pas_refined (limits aag U C V u) and valid_mdb\<rbrace> cap_delete_one slot \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>"
  unfolding cap_delete_one_def
  by (wpsimp wp: empty_keeps_limits hoare_drop_imps get_cap_wp)

lemma reply_keeps_limits:
  "\<lbrace>pas_refined (limits aag U C V u) and invs\<rbrace>
   do_reply_transfer sender receiver slot False
   \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>"
  apply (simp add: do_reply_transfer_def)
  apply (rule hoare_pre)
  apply (wp set_thread_state_pas_refined do_ipc_transfer_pas_refined do_ipc_transfer_valid_arch
            thread_set_pas_refined K_valid thread_set_valid_arch_state delete_one_keeps_limits
         | wpc | simp add: thread_get_def tcb_cap_cases_def split del: if_split)+
  apply (rule hoare_strengthen_post, rule gts_inv)
   apply (rule impI)
   apply assumption
  apply auto
  done

text \<open>
  The capability to reply to a caller must not have the grant right.
\<close>

definition may_answer :: "det_state \<Rightarrow> bool" where
  "may_answer s \<longleftrightarrow> (\<forall>caller R. caps_of_state s (cur_thread s, tcb_cnode_index 3) = Some (ReplyCap caller False R)
     \<longrightarrow> AllowGrant \<notin> R)"

lemma handle_reply_keeps_limits:
  "\<lbrace>pas_refined (limits aag U C V u) and invs and may_answer\<rbrace>
   handle_reply
   \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>"
  unfolding handle_reply_def
  apply (rule bind_wp[OF _ gets_sp])
  apply (rule bind_wp[OF _ get_cap_sp])
  apply (case_tac caller_cap; simp; (solves wpsimp)?)
  apply (rename_tac caller master R)
  apply (case_tac master; simp)
  apply (rule_tac S="AllowGrant \<notin> R" in hoare_gen_asm_spec)
   apply (auto simp: may_answer_def cte_wp_at_caps_of_state)[1]
  apply (simp, rule hoare_weaken_pre, rule reply_keeps_limits, simp)
  done

text \<open>
  On a channel, no waiting message has the grant right either. The third rule would forbid it.
\<close>

lemma channel_no_grant:
  assumes "invs s" "pas_refined (limits aag U C V u) s" "ko_at (kernel_object.Endpoint (SendEP q)) ep s" "t \<in> set q"
    and "st_tcb_at ((=) (BlockedOnSend r data)) t s" "pasObjectAbs aag ep \<in> C"
  shows "\<not> sender_can_grant data"
proof
  assume g: "sender_can_grant data"
  from sym_ref_endpoint_sendD[OF invs_sym_refs[OF assms(1)] assms(3,4)] assms(5)
  have st: "st_tcb_at ((=) (BlockedOnSend ep data)) t s" by (auto simp: pred_tcb_at_def obj_at_def) (metis thread_state.inject)
  then have "(ep, Types.Grant) \<in> thread_st_auth s t"
    using g by (auto simp: thread_st_auth_def tcb_states_of_state_def get_tcb_def pred_tcb_at_def obj_at_def)
       (drule sym, simp)
  from pas_refined_mem[OF sta_ts[OF this] assms(2)] assms(6) show False by auto
qed

lemma waiting_rest_valid:
  assumes "invs s" "ko_at (kernel_object.Endpoint (SendEP q)) ep s"
  shows "valid_ep (case tl q of [] \<Rightarrow> IdleEP | _ \<Rightarrow> SendEP (tl q)) s"
proof -
  have "valid_ep (SendEP q) s"
    using valid_objsE[OF invs_valid_objs[OF assms(1)]] assms(2) by (fastforce simp: obj_at_def valid_obj_def)
  then show ?thesis by (cases q) (auto simp: valid_ep_def split: list.split)
qed

lemma first_no_grant:
  assumes "invs s" "pas_refined (limits aag U C V u) s" "ko_at (kernel_object.Endpoint (SendEP q)) ep s" "q \<noteq> []"
    and "st_tcb_at \<top> (hd q) s" "tcb_state (the (get_tcb (hd q) s)) = BlockedOnSend r data" "pasObjectAbs aag ep \<in> C"
  shows "\<not> sender_can_grant data"
proof (rule channel_no_grant[OF assms(1-3) hd_in_set[OF assms(4)] _ assms(7)])
  show "st_tcb_at ((=) (BlockedOnSend r data)) (hd q) s"
    using assms(5,6) by (auto simp: pred_tcb_at_def obj_at_def get_tcb_def)
qed

match_abbreviation (input) receive_ipc_base2
  in concl receive_ipc_def
  select "case_endpoint X Y Z A" (for X Y Z A)

lemma receive_base_keeps_limits:
  "\<lbrace>pas_refined (limits aag U C V u) and invs and ko_at (kernel_object.Endpoint e) ep
      and K (AllowGrant \<notin> R \<and> pasObjectAbs aag ep \<in> C)\<rbrace>
   receive_ipc_base2 thread blocking ep R e
   \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>"
  apply (rule hoare_gen_asm)
  apply (clarsimp simp: thread_get_def cong: endpoint.case_cong)
  apply (rule hoare_pre)
   apply (wp set_thread_state_pas_refined get_simple_ko_wp setup_caller_cap_pas_refined
          | wpc | simp add: thread_get_def do_nbrecv_failed_transfer_def split del: if_split)+
        apply (rule_tac Q'="\<lambda>rv s. pas_refined (limits aag U C V u) s \<and> valid_mdb s" in hoare_strengthen_post[rotated])
         apply fastforce
        apply (wp hoare_weak_lift_imp do_ipc_transfer_pas_refined set_simple_ko_pas_refined
                  set_thread_state_pas_refined get_simple_ko_wp hoare_vcg_all_lift
                  hoare_vcg_imp_lift [OF set_simple_ko_get_tcb, unfolded disj_not1]
                  do_ipc_transfer_valid_arch
               | wpc
               | simp add: thread_get_def get_thread_state_def do_nbrecv_failed_transfer_def)+
  apply (clarsimp simp: tcb_at_def [symmetric] tcb_at_st_tcb_at)
  apply (intro conjI impI allI; clarsimp?)
     apply (simp add: waiting_rest_valid)
    apply (fastforce dest: first_no_grant)
   apply (fastforce dest: first_no_grant)
  apply (simp add: waiting_rest_valid)
  done

lemma receive_keeps_limits:
  "\<lbrace>pas_refined (limits aag U C V u) and invs and K (AllowGrant \<notin> R \<and> pasObjectAbs aag ep \<in> C)\<rbrace>
   receive_ipc thread (EndpointCap ep b R) blocking
   \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>"
  apply (rule hoare_gen_asm)
  apply (simp add: receive_ipc_def thread_get_def)
  apply (rule bind_wp[OF _ get_simple_ko_sp])
  apply (rule bind_wp[OF _ gbn_sp])
  apply (case_tac ntfnptr, simp_all)
   apply (rule hoare_pre)
    apply (wp receive_base_keeps_limits)[1]
   apply fastforce
  apply clarsimp
  apply (rule bind_wp[OF _ get_simple_ko_sp])
  apply (case_tac "isActive ntfn", simp_all)
   apply (wp complete_signal_pas_refined, clarsimp)
  apply (rule hoare_pre, wp receive_base_keeps_limits)
  apply fastforce
  done

text \<open>
  With an active virtual processor, an interrupt can be a fault of the current thread. The sandbox
  has no virtual processors.
\<close>

definition no_vcpu_active :: "arch_state \<Rightarrow> bool" where
  "no_vcpu_active a \<longleftrightarrow> (\<forall>v. AARCH64_A.arm_current_vcpu a \<noteq> Some (v, True))"

text \<open>
  The monitor waits only on a channel, with a capability that has no grant right.
\<close>

definition may_wait :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> det_state \<Rightarrow> bool" where
  "may_wait aag chans s \<longleftrightarrow>
     (\<forall>ptr r. (ptr, s) \<in> fst ((liftM data_to_cptr $ as_user (cur_thread s) $ getRegister cap_register) s)
        \<and> (r, s) \<in> fst (lookup_cap (cur_thread s) ptr s)
      \<longrightarrow> (\<exists>ep b R. r = Inr (EndpointCap ep b R) \<and> AllowRead \<in> R \<and> AllowGrant \<notin> R \<and> pasObjectAbs aag ep \<in> chans))"

lemma forget_caller_keeps_limits:
  "\<lbrace>\<lambda>s. pas_refined (limits aag U C V u) s \<and> invs s \<and> tcb_at t s\<rbrace> delete_caller_cap t
   \<lbrace>\<lambda>_ s. pas_refined (limits aag U C V u) s \<and> invs s\<rbrace>"
proof -
  have "\<lbrace>invs and tcb_at t\<rbrace> delete_caller_cap t \<lbrace>\<lambda>_. invs\<rbrace>" by (rule hoare_weaken_pre, wp, simp)
  from hoare_vcg_conj_lift[OF delete_one_keeps_limits[where slot="(t, tcb_cnode_index 3)"]
    this[unfolded delete_caller_cap_def]]
  show ?thesis unfolding delete_caller_cap_def by (rule hoare_weaken_pre) (simp add: invs_mdb)
qed

lemma handle_recv_keeps_limits:
  "\<lbrace>pas_refined (limits aag U C V u) and invs and may_wait aag C\<rbrace>
   handle_recv blocking
   \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>"
proof (rule validI)
  fix st r s
  assume st: "(pas_refined (limits aag U C V u) and invs and may_wait aag C) st"
    and step: "(r, s) \<in> fst (handle_recv blocking st)"
  let ?L = "limits aag U C V u"
  let ?t = "cur_thread st"
  have finds: "\<exists>ep b R. r = Inr (EndpointCap ep b R) \<and> AllowRead \<in> R \<and> AllowGrant \<notin> R \<and> pasObjectAbs aag ep \<in> C"
    if "(ptr, st) \<in> fst ((liftM data_to_cptr $ as_user ?t $ getRegister cap_register) st)"
      "(r, st) \<in> fst (lookup_cap ?t ptr st)" for ptr r
    using st that unfolding may_wait_def by simp
  have look: "\<lbrace>\<lambda>s. s = st\<rbrace> lookup_cap ?t ptr
      \<lbrace>\<lambda>c s. s = st \<and> (\<exists>ep b R. c = EndpointCap ep b R \<and> AllowRead \<in> R \<and> AllowGrant \<notin> R
         \<and> pasObjectAbs aag ep \<in> C)\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    if "(ptr, st) \<in> fst ((liftM data_to_cptr $ as_user ?t $ getRegister cap_register) st)" for ptr
    apply (rule hoare_weaken_preE[OF hoare_strengthen_postE[OF remember_both[where R=\<top> and Q="\<top>\<top>"]]])
        apply wpsimp
       apply wpsimp
    by (auto dest: finds[OF that])
  have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_recv blocking \<lbrace>\<lambda>_. pas_refined ?L\<rbrace>"
    unfolding handle_recv_def Let_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>t s. s = st \<and> t = ?t"], wpsimp)
    apply (rename_tac t, case_tac "t \<noteq> ?t", simp, simp only: not_not simp_thms)
    apply (rule bind_wp_fwd[where Q'="\<lambda>ptr s. s = st
        \<and> (ptr, st) \<in> fst ((liftM data_to_cptr $ as_user ?t $ getRegister cap_register) st)"])
     apply (rule hoare_weaken_pre, rule remember, wpsimp wp: user_getreg_inv, simp)
    apply (rename_tac ptr, case_tac "(ptr, st) \<notin> fst ((liftM data_to_cptr $ as_user ?t $ getRegister cap_register) st)", simp)
    apply (simp only: not_not simp_thms)
    apply (rule catch_wp[where E="\<lambda>_ _. False"], simp)
    apply (subst fun_app_def, unfold cap_fault_on_failure_def)
    apply (rule handleE'_wp[where F="\<lambda>_ _. False"], simp)
    apply (rule bindE_wp_fwd, erule look)
    apply (rename_tac c)
    apply (rule_tac P="\<exists>ep b R. c = EndpointCap ep b R \<and> AllowRead \<in> R \<and> AllowGrant \<notin> R
         \<and> pasObjectAbs aag ep \<in> C" and R="\<lambda>s. s = st" in assume_first)
     apply (elim exE conjE)
     apply (simp add: liftE_validE)
     apply (rule hoare_weaken_pre)
      apply (rule bind_wp_fwd, rule forget_caller_keeps_limits)
      apply (rule hoare_weaken_pre, rule receive_keeps_limits, simp)
     using st apply (simp add: tcb_at_invs)
    apply simp
    done
  from use_valid[OF step this] show "pas_refined ?L s" by simp
qed

context Arch begin

lemma no_vcpu_no_change:
  "\<lbrace>\<lambda>s. P s \<and> no_vcpu_active (arch_state s)\<rbrace> vgic_maintenance \<lbrace>\<lambda>_ s. P s \<and> no_vcpu_active (arch_state s)\<rbrace>"
  "\<lbrace>\<lambda>s. P s \<and> no_vcpu_active (arch_state s)\<rbrace> vppi_event irq \<lbrace>\<lambda>_ s. P s \<and> no_vcpu_active (arch_state s)\<rbrace>"
  unfolding vgic_maintenance_def vppi_event_def
  by (rule bind_wp[OF _ gets_sp], rename_tac cur, case_tac "\<exists>v. cur = Some (v, True)",
      rule hoare_weaken_pre, rule hoare_pre_cont, force simp: no_vcpu_active_def,
      case_tac cur; clarsimp; wp; simp)+

lemma reserved_no_change:
  "\<lbrace>\<lambda>s. P s \<and> no_vcpu_active (arch_state s)\<rbrace> handle_reserved_irq irq \<lbrace>\<lambda>_ s. P s\<rbrace>"
  unfolding handle_reserved_irq_def
  by (rule hoare_strengthen_post[where Q'="\<lambda>_ s. P s \<and> no_vcpu_active (arch_state s)"])
     (wpsimp wp: no_vcpu_no_change[where P=P])+

end

lemma handle_interrupt_keeps_limits:
  "\<lbrace>pas_refined (limits aag U C V u) and (\<lambda>s. no_vcpu_active (arch_state s))\<rbrace>
   handle_interrupt irq
   \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>"
proof -
  note reserved = Arch.reserved_no_change[where P="pas_refined (limits aag U C V u)"]
  show ?thesis
    unfolding handle_interrupt_def
    by (wpsimp wp: send_signal_pas_refined get_cap_wp reserved
        simp: get_irq_slot_def get_irq_state_def)
qed

lemma interrupt_keeps_limits:
  "\<lbrace>pas_refined (limits aag U C V u) and (\<lambda>s. no_vcpu_active (arch_state s))\<rbrace>
   maybe_handle_interrupt
   \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>"
  unfolding maybe_handle_interrupt_def AARCH64_A.handle_spurious_irq_def
  by (wpsimp wp: handle_interrupt_keeps_limits hoare_drop_imps getActiveIRQ_inv dmo_wp)

subsection \<open>One kernel entry\<close>

text \<open>
  \<open>may_do\<close> says what the monitor may enter the kernel for. A fault is not included. Interrupts
  are, at any time.
\<close>

fun may_do :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> 'a set \<Rightarrow> event \<Rightarrow> det_state \<Rightarrow> bool" where
  "may_do aag untrusted chans event.Interrupt s = True"
| "may_do aag untrusted chans (SyscallEvent call) s = (case call of
       SysYield \<Rightarrow> True
     | SysRecv \<Rightarrow> may_wait aag chans s
     | SysNBRecv \<Rightarrow> may_wait aag chans s
     | SysReply \<Rightarrow> may_answer s
     | SysReplyRecv \<Rightarrow> may_answer s \<and> (\<forall>r s'. (r, s') \<in> fst (handle_reply s) \<longrightarrow> may_wait aag chans s')
     | _ \<Rightarrow> finds_capabilities s \<and> (\<forall>i. asks s i \<longrightarrow> may_ask aag untrusted chans i s))"
| "may_do aag untrusted chans _ s = False"

lemma reply_recv_keeps_limits:
  assumes "pas_refined (limits aag U C V u) st" "invs st" "ct_active st" "may_answer st"
    and "\<And>r s'. (r, s') \<in> fst (handle_reply st) \<Longrightarrow> may_wait aag C s'"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> do handle_reply; handle_recv True od \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>"
proof (rule bind_wp_fwd[where Q'="\<lambda>_. pas_refined (limits aag U C V u) and invs and may_wait aag C"])
  show "\<lbrace>\<lambda>s. s = st\<rbrace> handle_reply \<lbrace>\<lambda>_. pas_refined (limits aag U C V u) and invs and may_wait aag C\<rbrace>"
  proof (rule validI)
    fix s r s' assume s: "s = st" and step: "(r, s') \<in> fst (handle_reply s)"
    have "pas_refined (limits aag U C V u) s'"
      by (rule use_valid[OF step handle_reply_keeps_limits]) (use assms s in simp)
    moreover have "invs s'" by (rule use_valid[OF step hr_invs]) (use assms s in simp)
    ultimately show "(pas_refined (limits aag U C V u) and invs and may_wait aag C) s'"
      using assms(5) step s by simp
  qed
qed (simp, rule handle_recv_keeps_limits)

lemma event_keeps_limits:
  assumes "u \<in> U" "U \<inter> C = {}" "\<And>v a. (v, a, v) \<notin> V"
    and st: "pas_refined (limits aag U C V u) st" "einvs st" "ev \<noteq> event.Interrupt \<longrightarrow> ct_active st" "schact_is_rct st"
      "no_vcpu_active (arch_state st)" "may_do aag U C ev st" "\<And>i. ev \<in> SyscallEvent ` {SysSend, SysNBSend, SysCall} \<Longrightarrow> asks st i \<Longrightarrow> request_within aag V i"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev
    \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>,
    \<lbrace>\<lambda>_ s. pas_refined (limits aag U C V u) s \<and> no_vcpu_active (arch_state s)\<rbrace>"
proof (cases ev)
  case Interrupt
  then show ?thesis using st by (wpsimp wp: interrupt_keeps_limits)
next
  case (SyscallEvent call)
  have active: "ct_active st" using st(3) SyscallEvent by simp
  have asks: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_invocation calling blocking \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>,
      \<lbrace>\<lambda>_ s. pas_refined (limits aag U C V u) s \<and> no_vcpu_active (arch_state s)\<rbrace>"
    if "call \<in> {SysSend, SysNBSend, SysCall}" "finds_capabilities st" "\<forall>i. asks st i \<longrightarrow> may_ask aag U C i st" for calling blocking
    by (rule handle_invocation_keeps_limits[where Q=no_vcpu_active, OF assms(1-3) st(1,2) active st(4,5)]) (use that st(7) SyscallEvent in auto)
  have recv: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_recv b \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>" if "may_wait aag C st" for b
    by (rule hoare_weaken_pre[OF handle_recv_keeps_limits]) (use that st in auto)
  have answer: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_reply \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>" if "may_answer st"
    by (rule hoare_weaken_pre[OF handle_reply_keeps_limits]) (use that st in auto)
  have both: "\<lbrace>\<lambda>s. s = st\<rbrace> do handle_reply; handle_recv True od \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>"
    if "may_answer st" "\<forall>r s'. (r, s') \<in> fst (handle_reply st) \<longrightarrow> may_wait aag C s'"
    by (rule reply_recv_keeps_limits) (use that st active in auto)
  have yield: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_yield \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>"
    using st(1) by wpsimp
  show ?thesis
    using st(6) unfolding SyscallEvent
    by (cases call; simp add: handle_send_def handle_call_def asks)
       ((rule recv answer yield both[unfolded K_bind_def]; simp)+)
qed (use st(6) in simp_all)

lemma entry_keeps_limits:
  assumes "u \<in> U" "U \<inter> C = {}" "\<And>v a. (v, a, v) \<notin> V"
    and st: "pas_refined (limits aag U C V u) st" "einvs st" "ev \<noteq> event.Interrupt \<longrightarrow> ct_active st" "schact_is_rct st"
      "no_vcpu_active (arch_state st)" "may_do aag U C ev st" "\<And>i. ev \<in> SyscallEvent ` {SysSend, SysNBSend, SysCall} \<Longrightarrow> asks st i \<Longrightarrow> request_within aag V i"
    and step: "(r, s) \<in> fst (call_kernel ev st)"
  shows "pas_refined (limits aag U C V u) s"
proof -
  have "\<lbrace>\<lambda>s. s = st\<rbrace> call_kernel ev \<lbrace>\<lambda>_. pas_refined (limits aag U C V u)\<rbrace>"
    unfolding call_kernel_def
    apply (wp activate_thread_pas_refined schedule_pas_refined)
      apply (rule interrupt_keeps_limits)
     apply (rule hoare_strengthen_postE[OF event_keeps_limits[OF assms(1-10)]]; simp)
    apply simp
    done
  from use_valid[OF step this] show ?thesis by simp
qed

text \<open>
  The main result. The rules hold after the entry, for every untrusted party, and so do the
  kernel's invariants. The next entry may be the monitor's or an untrusted party's.
\<close>

theorem monitor_entry_keeps_rules:
  assumes "untrusted \<noteq> {}"
    and st: "may_run aag untrusted st" "ev \<noteq> event.Interrupt \<longrightarrow> ct_running st"
    and may: "no_vcpu_active (arch_state st)" "may_do aag untrusted (channels aag untrusted st) ev st"
    and step: "(r, s) \<in> fst (call_kernel ev st)"
  shows "may_run aag untrusted s"
proof -
  let ?C = "channels aag untrusted st"
  note st' = st(1)[unfolded may_run_def]
  obtain u where u: "u \<in> untrusted" using assms(1) by blast
  have apart: "untrusted \<inter> ?C = {}" by (auto simp: channels_def)
  have "pas_refined (limits aag untrusted ?C {} u) st"
    using rules_harmless[OF u] st' unfolding limits_refined[OF u apart nothing_twice] by simp
  from entry_keeps_limits[OF u apart nothing_twice this _ _ _ may nothing_requested step] st' st(2)
  have "pas_refined (limits aag untrusted ?C {} u) s" by (auto simp: active_from_running)
  then have after: "authority aag s \<subseteq> harmless untrusted ?C" "irq_map_wellformed aag s" "tcb_domain_map_wellformed aag s"
    by (simp_all add: limits_refined[OF u apart nothing_twice])
  have rules: "state_keeps_rules (running aag v) s" if "v \<in> untrusted" for v
    by (rule harmless_rules[OF after(1) apart that])
  have "domain_sep_inv (pasMaySendIrqs aag) st s"
    by (rule use_valid[OF step call_kernel_domain_sep_inv]) (use st' st(2) in \<open>auto simp: active_from_running\<close>)
  then have "domain_sep_inv (pasMaySendIrqs aag) s s" unfolding domain_sep_inv_def by blast
  moreover have "einvs s \<and> valid_cur_hyp s \<and> schact_is_rct s \<and> (ct_running s \<or> ct_idle s)"
    by (rule use_valid[OF step entry_keeps_kernel_invariants]) (use st' st(2) in auto)
  ultimately show ?thesis using rules after(2,3) st' unfolding may_run_def by blast
qed

subsection \<open>Runs in which the monitor takes turns\<close>

text \<open>
  A step of the monitor is any step of l4v's machine, except that an entry into the kernel must
  meet the conditions above. The kernel sees the request after it has saved the registers.
\<close>

definition monitor_step :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "monitor_step aag untrusted = {(((tc, s), m, e), g'). (\<exists>uop. (((tc, s), m, e), g') \<in> Step (ADT_A uop) ())
     \<and> (\<forall>ev r s1. m = KernelMode \<and> e = Some ev \<and> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)
          \<longrightarrow> no_vcpu_active (arch_state s1) \<and> may_do aag untrusted (channels aag untrusted s1) ev s1)}"

lemma monitor_step_goes_on:
  assumes "(g, g') \<in> monitor_step aag untrusted" "may_go_on aag untrusted g" "untrusted \<noteq> {}"
  shows "may_go_on aag untrusted g'"
proof -
  obtain tc s m e tc' s' m' e' where g: "g = ((tc, s), m, e)" "g' = ((tc', s'), m', e')"
    by (metis prod.exhaust)
  obtain u where u: "u \<in> untrusted" using assms(3) by blast
  have ok: "may_run aag untrusted s" using assms(2) g by simp
  obtain uop where step: "(((tc, s), m, e), ((tc', s'), m', e')) \<in> Step (ADT_A uop) ()"
    and may: "\<And>ev r s1. m = KernelMode \<Longrightarrow> e = Some ev \<Longrightarrow> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)
        \<Longrightarrow> no_vcpu_active (arch_state s1) \<and> may_do aag untrusted (channels aag untrusted s1) ev s1"
    using assms(1) unfolding monitor_step_def g by auto
  show ?thesis
  proof (cases m)
    case KernelMode
    then obtain ev where ev: "e = Some ev" "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s"
      using assms(2) g by auto
    with KernelMode step have k: "(tc', s') \<in> fst (kernel_entry ev tc s)" "e' = None"
        "m' = (if ct_running s' then UserMode else IdleMode)"
      by (auto simp: ADT_A_def global_automaton_def kernel_call_A_def)
    from entry_split[OF k(1)] obtain r s1 r1 where s1: "(r1, s1) \<in> fst (save_registers tc (cur_thread s) s)"
        "(r, s') \<in> fst (call_kernel ev s1)" by blast
    note saved = saved_may_run[OF ok u s1(1)]
    have "may_run aag untrusted s'"
      by (rule monitor_entry_keeps_rules[OF assms(3) _ _ _ _ s1(2)])
         (use saved ev(2) may[OF KernelMode ev(1) s1(1)] in simp_all)
    moreover from this have "ct_running s' \<or> ct_idle s'" by (simp add: may_run_def)
    ultimately show ?thesis using k(2,3) by (auto simp: g)
  next
    case UserMode
    then have run: "ct_running s" "e = None" using assms(2) g by auto
    with UserMode step consider
        r where "(r, s') \<in> fst (do_user_op uop tc s)" "m' = UserMode \<and> e' = None \<or> m' = KernelMode \<and> (\<exists>ev. e' = Some ev)"
      | r where "(r, s') \<in> fst (check_active_irq s)" "m' = KernelMode \<and> e' = Some event.Interrupt"
      by (auto simp: ADT_A_def global_automaton_def do_user_op_A_def monad_to_transition_def
                     check_active_irq_A_def)
    then show ?thesis
    proof cases
      case 1
      then show ?thesis using program_may_run[OF ok run(1) 1(1)] by (auto simp: g)
    next
      case 2
      then show ?thesis using irq_may_run[OF ok 2(1)] by (auto simp: g)
    qed
  next
    case IdleMode
    then have "ct_idle s" "e = None" using assms(2) g by auto
    with IdleMode step obtain r where "(r, s') \<in> fst (check_active_irq s)"
        "m' = IdleMode \<and> e' = None \<or> m' = KernelMode \<and> e' = Some event.Interrupt"
      by (auto simp: ADT_A_def global_automaton_def check_active_irq_A_def)
    then show ?thesis using irq_may_run[OF ok] \<open>ct_idle s\<close> by (auto simp: g)
  qed
qed

text \<open>
  Steps of untrusted parties and of the monitor may follow each other in any order. The rules hold
  throughout.
\<close>

theorem system_run_keeps_rules:
  assumes "(g, g') \<in> (untrusted_step aag untrusted \<union> monitor_step aag untrusted)\<^sup>*"
    and "may_go_on aag untrusted g" "untrusted \<noteq> {}"
  shows "may_go_on aag untrusted g'"
  using assms(1,2)
  by (induction rule: rtrancl_induct) (blast intro: step_goes_on monitor_step_goes_on[OF _ _ assms(3)])+

section \<open>The conditions can hold\<close>

text \<open>
  The theorems above would say nothing about our system if no state with an agent met their
  conditions. This section builds such a state and proves that it meets all of them, the kernel's
  own invariants included. In it an agent runs, with a page of memory of its own, and can call a
  monitor that waits for requests and controls the agent's thread.

  A third CNode, \<open>start_cnode\<close>, stands for what start-up leaves behind. It holds the capabilities
  that the kernel's invariants ask for and that neither the agent nor the monitor needs, such as
  those to the agent's page tables. Everything else is as in \<open>init_A_st\<close>, the state in which l4v
  starts the kernel, which has only the idle thread. The state is made by hand. No proof connects
  it to the one that start-up leaves in the sandbox.
\<close>

context Arch begin

subsection \<open>A state with an agent and a monitor\<close>

definition agent_thread :: obj_ref where "agent_thread = pptr_base + 0x800"
definition monitor_thread :: obj_ref where "monitor_thread = pptr_base + 0x1000"
definition endpoint :: obj_ref where "endpoint = pptr_base + 0x20"
definition agent_cnode :: obj_ref where "agent_cnode = pptr_base + 0x80"
definition monitor_cnode :: obj_ref where "monitor_cnode = pptr_base + 0x400"
definition start_cnode :: obj_ref where "start_cnode = pptr_base + 0x200"
definition agent_table :: obj_ref where "agent_table = pptr_base + 0x4000"
definition agent_root :: obj_ref where "agent_root = pptr_base + 0x6000"
definition agent_page :: obj_ref where "agent_page = pptr_base + 0x40000000"
definition pool :: obj_ref where "pool = pptr_base + 0xA000"
definition tool_endpoint :: obj_ref where "tool_endpoint = pptr_base + 0x40"
definition tool_notification :: obj_ref where "tool_notification = pptr_base + 0x60"
definition monitor_buffer :: obj_ref where "monitor_buffer = pptr_base + 0xB000"
definition tool_page :: obj_ref where "tool_page = pptr_base + 0xC000"

lemmas places = agent_thread_def monitor_thread_def endpoint_def agent_cnode_def monitor_cnode_def
  start_cnode_def agent_table_def agent_root_def agent_page_def pool_def
  tool_endpoint_def tool_notification_def monitor_buffer_def tool_page_def pptr_base_num

text \<open>The agent's address space has number 1. Its page is 1 GB, so that two page tables are enough.\<close>

definition root_cap :: cap where
  "root_cap = ArchObjectCap (PageTableCap agent_root VSRootPT_T (Some (1, 0)))"
definition table_cap :: cap where
  "table_cap = ArchObjectCap (PageTableCap agent_table NormalPT_T (Some (1, 0)))"
definition page_cap :: cap where
  "page_cap = ArchObjectCap (FrameCap agent_page vm_read_write ARMHugePage False (Some (1, 0)))"
definition pool_cap :: cap where
  "pool_cap = ArchObjectCap (ASIDPoolCap pool 0)"

text \<open>The monitor's message buffer, and a page of a tool that is not mapped anywhere.\<close>

definition buffer_cap :: cap where
  "buffer_cap = ArchObjectCap (FrameCap monitor_buffer vm_read_write ARMSmallPage False None)"
definition tool_page_cap :: cap where
  "tool_page_cap = ArchObjectCap (FrameCap tool_page vm_read_only ARMSmallPage False None)"

definition agent_caps :: cnode_contents where
  "agent_caps = (empty_cnode 2)([False, False] \<mapsto> EndpointCap endpoint 7
    {AllowWrite, AllowGrantReply})"
definition monitor_table :: cap where
  "monitor_table = CNodeCap monitor_cnode 4 (replicate 60 False)"
definition monitor_caps :: cnode_contents where
  "monitor_caps = (empty_cnode 4)(
     [False, False, False, False] \<mapsto> EndpointCap endpoint 0 {AllowRead},
     [False, False, False, True] \<mapsto> ThreadCap monitor_thread,
     [False, False, True, False] \<mapsto> monitor_table,
     [False, False, True, True] \<mapsto> ThreadCap agent_thread,
     [False, True, False, False] \<mapsto> CNodeCap agent_cnode 2 [],
     [False, True, True, False] \<mapsto> EndpointCap tool_endpoint 0 {AllowWrite, AllowGrantReply},
     [False, True, True, True] \<mapsto> NotificationCap tool_notification 0 {AllowWrite},
     [True, False, False, False] \<mapsto> tool_page_cap, [True, False, False, True] \<mapsto> root_cap)"
definition start_caps :: cnode_contents where
  "start_caps = (empty_cnode 3)(
     [False, False, False] \<mapsto> CNodeCap start_cnode 3 [], [False, False, True] \<mapsto> ThreadCap
         monitor_thread,
     [False, True, False] \<mapsto> root_cap, [False, True, True] \<mapsto> table_cap,
     [True, False, False] \<mapsto> page_cap, [True, False, True] \<mapsto> pool_cap)"

definition agent_tcb :: tcb where
  "agent_tcb = default_tcb 0\<lparr>tcb_ctable := CNodeCap agent_cnode 2 [], tcb_vtable := root_cap,
     tcb_reply := ReplyCap agent_thread True {AllowGrant, AllowWrite}, tcb_state := Running\<rparr>"
definition monitor_tcb :: tcb where
  "monitor_tcb = default_tcb 0\<lparr>tcb_ctable := monitor_table,
     tcb_reply := ReplyCap monitor_thread True {AllowGrant, AllowWrite}, tcb_ipcframe := buffer_cap,
     tcb_state := BlockedOnReceive endpoint \<lparr>receiver_can_grant = False\<rparr>\<rparr>"

definition root_table :: pt where
  "root_table = VSRootPT ((\<lambda>_. InvalidPTE)(0 := PageTablePTE (ppn_from_pptr agent_table)))"
definition second_table :: pt where
  "second_table = NormalPT ((\<lambda>_. InvalidPTE)(0 := PagePTE (addrFromPPtr agent_page) False {}
    vm_read_write))"
definition pool_entries :: asid_pool where
  "pool_entries = [1 \<mapsto> ASIDPoolVSpace agent_root]"

definition objects :: kheap where
  "objects = [agent_thread \<mapsto> TCB agent_tcb, monitor_thread \<mapsto> TCB monitor_tcb,
     endpoint \<mapsto> kernel_object.Endpoint (RecvEP [monitor_thread]),
     agent_cnode \<mapsto> CNode 2 agent_caps, monitor_cnode \<mapsto> CNode 4 monitor_caps,
     start_cnode \<mapsto> CNode 3 start_caps,
     agent_root \<mapsto> ArchObj (PageTable root_table), agent_table \<mapsto> ArchObj (PageTable second_table),
     agent_page \<mapsto> ArchObj (DataPage False ARMHugePage), pool \<mapsto> ArchObj (ASIDPool pool_entries),
     tool_endpoint \<mapsto> kernel_object.Endpoint IdleEP,
     tool_notification \<mapsto> kernel_object.Notification default_notification,
     monitor_buffer \<mapsto> ArchObj (DataPage False ARMSmallPage),
     tool_page \<mapsto> ArchObj (DataPage False ARMSmallPage)]"

definition agent_at_work :: det_state where
  "agent_at_work = init_A_st\<lparr>kheap := init_kheap ++ objects, cur_thread := agent_thread,
     is_original_cap := (\<lambda>slot. slot = (agent_thread, tcb_cnode_index 2) \<or> slot
         = (monitor_thread, tcb_cnode_index 2)),
     arch_state := init_arch_state\<lparr>arm_asid_table := [0 \<mapsto> pool]\<rparr>\<rparr>"

subsection \<open>Its objects and capabilities\<close>

lemma cnode_caps:
  assumes "kheap s p = Some (CNode n c)" "well_formed_cnode_n n c"
  shows "caps_of_state s (p, i) = c i"
  using assms by (cases "c i") (auto simp: caps_of_state_cte_wp_at cte_wp_at_cases)

lemma thread_caps:
  assumes "kheap s p = Some (TCB t)"
  shows "caps_of_state s (p, i) = tcb_cnode_map t i"
  using assms by (cases "tcb_cnode_map t i") (auto simp: caps_of_state_cte_wp_at cte_wp_at_cases2)

lemma other_caps:
  assumes "kheap s p = Some ko" "\<And>n c. ko \<noteq> CNode n c" "\<And>t. ko \<noteq> TCB t"
  shows "caps_of_state s (p, i) = None"
  using assms by (auto simp: caps_of_state_cte_wp_at cte_wp_at_cases)

lemma places_differ:
  "distinct [agent_thread, monitor_thread, endpoint, agent_cnode, monitor_cnode, start_cnode,
     agent_root, agent_table, agent_page, pool, tool_endpoint, tool_notification, monitor_buffer,
     tool_page]"
  by (simp add: places)

lemma places_differ_rev:
  "distinct [tool_page, monitor_buffer, tool_notification, tool_endpoint, pool, agent_page, agent_table, agent_root, start_cnode, monitor_cnode, agent_cnode,
     endpoint, monitor_thread, agent_thread]"
  by (simp add: places)

lemmas places_neq [simp] = places_differ[simplified] places_differ_rev[simplified]

lemma objects_cases:
  assumes "objects p = Some ko"
  obtains "p = agent_thread" "ko = TCB agent_tcb"
  | "p = monitor_thread" "ko = TCB monitor_tcb"
  | "p = endpoint" "ko = kernel_object.Endpoint (RecvEP [monitor_thread])"
  | "p = agent_cnode" "ko = CNode 2 agent_caps"
  | "p = monitor_cnode" "ko = CNode 4 monitor_caps"
  | "p = start_cnode" "ko = CNode 3 start_caps"
  | "p = agent_root" "ko = ArchObj (PageTable root_table)"
  | "p = agent_table" "ko = ArchObj (PageTable second_table)"
  | "p = agent_page" "ko = ArchObj (DataPage False ARMHugePage)"
  | "p = pool" "ko = ArchObj (ASIDPool pool_entries)"
  | "p = tool_endpoint" "ko = kernel_object.Endpoint IdleEP"
  | "p = tool_notification" "ko = kernel_object.Notification default_notification"
  | "p = monitor_buffer" "ko = ArchObj (DataPage False ARMSmallPage)"
  | "p = tool_page" "ko = ArchObj (DataPage False ARMSmallPage)"
  using assms unfolding objects_def by (simp split: if_split_asm)

lemma sizes:
  "obj_bits (TCB t) = 11" "obj_bits (kernel_object.Endpoint e) = 4"
  "obj_bits (ArchObj (PageTable root_table)) = 12"
    "obj_bits (ArchObj (PageTable second_table)) = 12"
  "obj_bits (ArchObj (DataPage False ARMHugePage)) = 30" "obj_bits (ArchObj (ASIDPool p)) = 12"
  "obj_bits (CNode 2 agent_caps) = 7" "obj_bits (CNode 4 monitor_caps) = 9"
    "obj_bits (CNode 3 start_caps) = 8"
  "obj_bits (kernel_object.Notification n) = 5" "obj_bits (ArchObj (DataPage False ARMSmallPage)) = 12"
  by (simp_all add: bit_simps cte_level_bits_def root_table_def second_table_def
        well_formed_cnode_n_def agent_caps_def monitor_caps_def start_caps_def
            Kernel_Config.config_ARM_PA_SIZE_BITS_40_def)

lemma well_formed_caps:
  "well_formed_cnode_n 2 agent_caps" "well_formed_cnode_n 4 monitor_caps"
    "well_formed_cnode_n 3 start_caps"
  by (auto simp: well_formed_cnode_n_def agent_caps_def monitor_caps_def start_caps_def split:
    if_split_asm)

lemma objects_place:
  assumes "objects p = Some ko"
  shows "is_aligned p (obj_bits ko)" "{p .. p + 2 ^ obj_bits ko - 1} \<subseteq> kernel_window_range"
proof -
  show "is_aligned p (obj_bits ko)"
    using assms by (cases rule: objects_cases; simp only: sizes; simp add: places is_aligned_def)
  show "{p .. p + 2 ^ obj_bits ko - 1} \<subseteq> kernel_window_range"
    using assms
    by (cases rule: objects_cases; simp only: sizes; simp add: places kernel_window_range_def
      pptrTop_def
          atLeastAtMost_subseteq_atLeastLessThan_iff)
qed

lemma init_place:
  assumes "init_kheap p = Some ko"
  shows "p \<notin> kernel_window_range" "{p .. p + 2 ^ obj_bits ko - 1} \<subseteq> kernel_elf_window_range"
proof -
  show r: "{p .. p + 2 ^ obj_bits ko - 1} \<subseteq> kernel_elf_window_range"
    using init_kheap_obj_addrs_kernel_elf_window[OF assms] by (simp add: kernel_elf_window_init_st)
  have "p \<in> {p .. p + 2 ^ obj_bits ko - 1}"
    using init_kheap_aligned[OF assms] by (simp add: is_aligned_no_overflow)
  then show "p \<notin> kernel_window_range" using r kernel_window_range_elf_window_range_disjoint by blast
qed

lemma place_in_window: "objects p = Some ko \<Longrightarrow> p \<in> kernel_window_range"
  using objects_place[of p ko] is_aligned_no_overflow[of p "obj_bits ko"] by auto

lemma init_objects_None: "init_kheap p = Some ko \<Longrightarrow> objects p = None"
  using init_place(1) place_in_window by (cases "objects p") auto

lemma heap_cases:
  assumes "kheap agent_at_work p = Some ko"
  obtains (old) "init_kheap p = Some ko" "objects p = None" | (new) "objects p = Some ko"
  using assms by (auto simp: agent_at_work_def map_add_def split: option.splits)

lemma old_object: "init_kheap p = Some ko \<Longrightarrow> kheap agent_at_work p = Some ko"
  by (simp add: agent_at_work_def map_add_def init_objects_None)

lemma new_objects [simp]:
  "kheap agent_at_work agent_thread = Some (TCB agent_tcb)"
  "kheap agent_at_work monitor_thread = Some (TCB monitor_tcb)"
  "kheap agent_at_work endpoint = Some (kernel_object.Endpoint (RecvEP [monitor_thread]))"
  "kheap agent_at_work agent_cnode = Some (CNode 2 agent_caps)"
  "kheap agent_at_work monitor_cnode = Some (CNode 4 monitor_caps)"
  "kheap agent_at_work start_cnode = Some (CNode 3 start_caps)"
  "kheap agent_at_work agent_root = Some (ArchObj (PageTable root_table))"
  "kheap agent_at_work agent_table = Some (ArchObj (PageTable second_table))"
  "kheap agent_at_work agent_page = Some (ArchObj (DataPage False ARMHugePage))"
  "kheap agent_at_work pool = Some (ArchObj (ASIDPool pool_entries))"
  "kheap agent_at_work tool_endpoint = Some (kernel_object.Endpoint IdleEP)"
  "kheap agent_at_work tool_notification = Some (kernel_object.Notification default_notification)"
  "kheap agent_at_work monitor_buffer = Some (ArchObj (DataPage False ARMSmallPage))"
  "kheap agent_at_work tool_page = Some (ArchObj (DataPage False ARMSmallPage))"
  by (simp_all add: agent_at_work_def objects_def map_add_def)

lemma state_simps [simp]:
  "cdt agent_at_work = Map.empty" "cur_thread agent_at_work = agent_thread"
  "idle_thread agent_at_work = idle_thread_ptr" "scheduler_action agent_at_work = resume_cur_thread"
  "machine_state agent_at_work = init_machine_state"
    "interrupt_states agent_at_work = (\<lambda>_. irq_state.IRQInactive)"
  "interrupt_irq_node agent_at_work = interrupt_irq_node (init_A_st :: det_state)"
  "arch_state agent_at_work = init_arch_state\<lparr>arm_asid_table := [0 \<mapsto> pool]\<rparr>"
  "cdt_list agent_at_work = (\<lambda>_. [])" "ready_queues agent_at_work = (\<lambda>_ _. [])"
  "cur_domain agent_at_work = 0"
  "is_original_cap agent_at_work slot \<longleftrightarrow>
     slot = (agent_thread, tcb_cnode_index 2) \<or> slot = (monitor_thread, tcb_cnode_index 2)"
  by (simp_all add: agent_at_work_def init_A_st_simps init_cdt_def const_def)

lemma old_caps:
  assumes "init_kheap p = Some ko" "caps_of_state agent_at_work (p, i) = Some cap"
  shows "cap = NullCap"
proof -
  have k: "kheap agent_at_work p = kheap (init_A_st :: det_state) p"
    using old_object[OF assms(1)] assms(1) by (simp add: kheap_init_A_st)
  have "caps_of_state (init_A_st :: det_state) (p, i) = Some cap"
    using assms(2) by (simp add: caps_of_state_cte_wp_at cte_wp_at_cases k)
  then show ?thesis by (simp add: caps_of_state_init_A_st_Null split: if_split_asm)
qed

text \<open>These are all the capabilities in the state.\<close>

lemma every_cap:
  assumes "caps_of_state agent_at_work slot = Some cap"
  shows "cap = NullCap \<or> (fst slot, snd slot, cap) \<in> {
    (agent_thread, tcb_cnode_index 0, CNodeCap agent_cnode 2 []),
      (agent_thread, tcb_cnode_index 1, root_cap),
    (agent_thread, tcb_cnode_index 2, ReplyCap agent_thread True {AllowGrant, AllowWrite}),
    (monitor_thread, tcb_cnode_index 0, monitor_table),
    (monitor_thread, tcb_cnode_index 2, ReplyCap monitor_thread True {AllowGrant, AllowWrite}),
    (agent_cnode, [False, False], EndpointCap endpoint 7 {AllowWrite, AllowGrantReply}),
    (monitor_thread, tcb_cnode_index 4, buffer_cap),
    (monitor_cnode, [False, False, False, False], EndpointCap endpoint 0 {AllowRead}),
    (monitor_cnode, [False, False, False, True], ThreadCap monitor_thread),
    (monitor_cnode, [False, False, True, False], monitor_table),
    (monitor_cnode, [False, False, True, True], ThreadCap agent_thread),
    (monitor_cnode, [False, True, False, False], CNodeCap agent_cnode 2 []),
    (monitor_cnode, [False, True, True, False], EndpointCap tool_endpoint 0 {AllowWrite, AllowGrantReply}),
    (monitor_cnode, [False, True, True, True], NotificationCap tool_notification 0 {AllowWrite}),
    (monitor_cnode, [True, False, False, False], tool_page_cap),
    (monitor_cnode, [True, False, False, True], root_cap),
    (start_cnode, [False, False, False], CNodeCap start_cnode 3 []),
    (start_cnode, [False, False, True], ThreadCap monitor_thread),
    (start_cnode, [False, True, False], root_cap), (start_cnode, [False, True, True], table_cap),
    (start_cnode, [True, False, False], page_cap), (start_cnode, [True, False, True], pool_cap)}"
proof (cases slot)
  case (Pair p i)
  with assms have cap: "caps_of_state agent_at_work (p, i) = Some cap" by simp
  then obtain ko where ko: "kheap agent_at_work p = Some ko"
    by (auto simp: caps_of_state_cte_wp_at cte_wp_at_cases split: if_split_asm)
  then show ?thesis
  proof (cases rule: heap_cases)
    case old
    then show ?thesis using old_caps[OF old(1) cap] by simp
  next
    case new
    then show ?thesis
      using cap Pair
      by (cases rule: objects_cases)
         (auto simp: cnode_caps[OF _ well_formed_caps(1)] cnode_caps[OF _ well_formed_caps(2)]
                     cnode_caps[OF _ well_formed_caps(3)] thread_caps other_caps
                     agent_tcb_def monitor_tcb_def default_tcb_def tcb_cnode_map_def
                     agent_caps_def monitor_caps_def start_caps_def empty_cnode_def split:
                         if_split_asm)
  qed
qed

lemmas tables_of_caps =
  cnode_caps[OF new_objects(4) well_formed_caps(1)]
      cnode_caps[OF new_objects(5) well_formed_caps(2)]
  cnode_caps[OF new_objects(6) well_formed_caps(3)] thread_caps[OF new_objects(1)]
      thread_caps[OF new_objects(2)]

lemma has_caps:
  "caps_of_state agent_at_work (agent_thread, tcb_cnode_index 0) = Some (CNodeCap agent_cnode 2 [])"
  "caps_of_state agent_at_work (agent_thread, tcb_cnode_index 2) = Some
    (ReplyCap agent_thread True {AllowGrant, AllowWrite})"
  "caps_of_state agent_at_work (monitor_thread, tcb_cnode_index 0) = Some monitor_table"
  "caps_of_state agent_at_work (monitor_thread, tcb_cnode_index 2) = Some
    (ReplyCap monitor_thread True {AllowGrant, AllowWrite})"
  "caps_of_state agent_at_work (agent_cnode, [False, False]) = Some
    (EndpointCap endpoint 7 {AllowWrite, AllowGrantReply})"
  "caps_of_state agent_at_work (monitor_cnode, [False, False, True, True]) = Some (ThreadCap agent_thread)"
  "caps_of_state agent_at_work (start_cnode, [False, False, False]) = Some
    (CNodeCap start_cnode 3 [])"
  "caps_of_state agent_at_work (start_cnode, [False, False, True]) = Some
    (ThreadCap monitor_thread)"
  "caps_of_state agent_at_work (start_cnode, [False, True, False]) = Some root_cap"
  "caps_of_state agent_at_work (start_cnode, [False, True, True]) = Some table_cap"
  "caps_of_state agent_at_work (start_cnode, [True, False, False]) = Some page_cap"
  "caps_of_state agent_at_work (start_cnode, [True, False, True]) = Some pool_cap"
  "caps_of_state agent_at_work (monitor_thread, tcb_cnode_index 4) = Some buffer_cap"
  by (simp_all add: tables_of_caps agent_tcb_def monitor_tcb_def tcb_cnode_map_def
        agent_caps_def monitor_caps_def start_caps_def)

lemmas cap_defs = root_cap_def table_cap_def page_cap_def pool_cap_def monitor_table_def
  buffer_cap_def tool_page_cap_def

subsection \<open>Address translation\<close>

lemma tables:
  "pts_of agent_at_work agent_root = Some root_table"
    "pts_of agent_at_work agent_table = Some second_table"
  "asid_pools_of agent_at_work pool = Some pool_entries"
  by (simp_all add: opt_map_def)

lemma table_places:
  "is_aligned agent_root (pt_bits VSRootPT_T)" "is_aligned agent_table (pt_bits NormalPT_T)"
  "ptrFromPAddr (paddr_from_ppn (ppn_from_pptr agent_table)) = agent_table"
  "ptrFromPAddr (addrFromPPtr agent_page) = agent_page"
proof -
  show root: "is_aligned agent_root (pt_bits VSRootPT_T)" and table:
      "is_aligned agent_table (pt_bits NormalPT_T)"
    by (simp_all add: places is_aligned_def bit_simps Kernel_Config.config_ARM_PA_SIZE_BITS_40_def)
  show "ptrFromPAddr (paddr_from_ppn (ppn_from_pptr agent_table)) = agent_table"
    by (rule ptrFromPAddr_addr_from_ppn) (simp_all add: places is_aligned_def bit_simps pptrTop_def)
qed simp

lemma asid_one: "asid_high_bits_of asid = 0 \<Longrightarrow> asid_low_bits_of asid = 1 \<Longrightarrow> asid = 1"
  unfolding asid_high_bits_of_def asid_low_bits_of_def asid_low_bits_def by word_bitwise simp

lemma levels: "max_pt_level = 3" "max_page_level = 2" "(3 :: vm_level) - 1 = 2"
  by (simp_all add: max_pt_level_def2 max_page_level_def
    Kernel_Config.config_ARM_PA_SIZE_BITS_40_def)

lemma below_top: "max_pt_level - 1 = (2 :: vm_level)"
  by (simp add: levels)

lemma root_entry:
  "ptes_of agent_at_work VSRootPT_T (pt_slot_offset max_pt_level agent_root vref) =
     Some (if ucast (pt_index max_pt_level vref) = (0 :: vs_index) then PageTablePTE
         (ppn_from_pptr agent_table) else InvalidPTE)"
  using table_places(1) table_base_pt_slot_offset[of agent_root max_pt_level vref]
    pt_slot_offset_offset[of agent_root max_pt_level vref]
  by (simp add: ptes_of_Some tables is_aligned_pt_slot_offset_pte root_table_def)

lemma second_entry:
  "ptes_of agent_at_work NormalPT_T (pt_slot_offset 2 agent_table vref) =
     Some (if ucast (pt_index 2 vref) = (0 :: pt_index) then PagePTE (addrFromPPtr agent_page) False
         {} vm_read_write
           else InvalidPTE)"
  using table_places(2) table_base_pt_slot_offset[of agent_table 2 vref]
    pt_slot_offset_offset[of agent_table 2 vref]
  by (simp add: ptes_of_Some tables is_aligned_pt_slot_offset_pte second_table_def level_type_def
    levels)

lemma second_walk:
  "pt_walk 2 lowest agent_table vref (ptes_of agent_at_work) = Some (2, agent_table)"
  using second_entry[of vref] by (subst pt_walk.simps) (simp add: in_omonad level_type_def levels)

text \<open>Only the agent's address space exists, and it has two page tables.\<close>

lemma every_lookup:
  assumes "vs_lookup_table lowest asid vref agent_at_work = Some (level, p)"
  shows "asid_high_bits_of asid = 0 \<and> level = asid_pool_level \<and> p = pool
     \<or> asid = 1 \<and> level = max_pt_level \<and> p = agent_root
     \<or> asid = 1 \<and> level = 2 \<and> p = agent_table \<and> ucast (pt_index max_pt_level vref)
         = (0 :: vs_index)"
proof -
  have pool_at: "pool_for_asid asid agent_at_work
      = (if asid_high_bits_of asid = 0 then Some pool else None)"
    by (simp add: pool_for_asid_def)
  have root_at: "vspace_for_pool pool asid (asid_pools_of agent_at_work)
      = (if asid_low_bits_of asid = 1 then Some agent_root else None)"
    by (simp add: vspace_for_pool_def entry_for_pool_def tables pool_entries_def obind_def)
  have walk: "pt_walk max_pt_level lowest agent_root vref (ptes_of agent_at_work) =
      (if lowest < max_pt_level \<and> ucast (pt_index max_pt_level vref) = (0 :: vs_index)
       then Some (2, agent_table) else Some (max_pt_level, agent_root))"
    using root_entry[of vref]
    by (subst pt_walk.simps) (simp add: in_omonad obind_def pptr_from_pte_def pte_base_addr_def
      table_places second_walk below_top)
  from assms show ?thesis
    by (auto simp: vs_lookup_table_def in_omonad pool_at root_at walk asid_one split: if_split_asm)
qed

lemma index_zero:
  "ucast (x && mask 9 :: obj_ref) = (0 :: vs_index) \<Longrightarrow> x && mask 9 = 0"
  "ucast (x && mask 9 :: obj_ref) = (0 :: pt_index) \<Longrightarrow> x && mask 9 = 0"
proof -
  have len: "LENGTH(vs_index_len) = 9"
    by (simp add: vs_index_bits_def Kernel_Config.config_ARM_PA_SIZE_BITS_40_def)
  have "\<not> (x && mask 9) !! n" if "ucast (x && mask 9 :: obj_ref) = (0 :: vs_index)" for n
    using arg_cong[OF that, of "\<lambda>w. w !! n"] len by (auto simp: nth_ucast word_size)
  then show "ucast (x && mask 9 :: obj_ref) = (0 :: vs_index) \<Longrightarrow> x && mask 9 = 0"
      by (simp add: word_eq_iff)
  have "\<not> (x && mask 9) !! n" if "ucast (x && mask 9 :: obj_ref) = (0 :: pt_index)" for n
    using arg_cong[OF that, of "\<lambda>w. w !! n"] by (auto simp: nth_ucast word_size)
  then show "ucast (x && mask 9 :: obj_ref) = (0 :: pt_index) \<Longrightarrow> x && mask 9 = 0"
      by (simp add: word_eq_iff)
qed

lemma low_addresses:
  assumes "vref \<in> user_region" "ucast (pt_index max_pt_level vref) = (0 :: vs_index)"
  shows "vref_for_level vref max_pt_level = 0"
    and "ucast (pt_index 2 vref) = (0 :: pt_index) \<Longrightarrow> vref_for_level vref 2 = 0"
proof -
  have bits: "pt_bits_left max_pt_level = 39" "pt_bits_left 2 = 30"
      "ptTranslationBits VSRootPT_T = 9"
      "ptTranslationBits NormalPT_T = 9" "level_type 2 = NormalPT_T" "ipa_size = 44"
    by (simp_all add: pt_bits_left_def bit_simps levels asid_pool_level_def level_type_def
      ipa_size_def
          Kernel_Config.config_ARM_PA_SIZE_BITS_40_def)
  have top: "vref \<le> mask 44" using assms(1) by (simp add: user_region_def canonical_user_def bits)
  have i: "(vref >> 39) && mask 9 = 0" using assms(2) by (intro index_zero(1))
      (simp add: pt_index_def bits)
  show "vref_for_level vref max_pt_level = 0"
    using top i unfolding vref_for_level_def bits by (simp add: mask_def) (word_bitwise, simp)
  assume "ucast (pt_index 2 vref) = (0 :: pt_index)"
  then have "(vref >> 30) && mask 9 = 0" by (intro index_zero(2)) (simp add: pt_index_def bits)
  then show "vref_for_level vref 2 = 0"
    using top i unfolding vref_for_level_def bits by (simp add: mask_def) (word_bitwise, simp)
qed

subsection \<open>The kernel's invariants hold in it\<close>

lemma kinds:
  "tcb_at agent_thread agent_at_work" "tcb_at monitor_thread agent_at_work"
    "ep_at endpoint agent_at_work"
  "cap_table_at 2 agent_cnode agent_at_work" "cap_table_at 4 monitor_cnode agent_at_work"
  "cap_table_at 3 start_cnode agent_at_work"
  "vspace_pt_at agent_root agent_at_work" "normal_pt_at agent_table agent_at_work"
  "typ_at (AArch (AUserData ARMHugePage)) agent_page agent_at_work"
    "asid_pool_at pool agent_at_work"
  "ep_at tool_endpoint agent_at_work" "ntfn_at tool_notification agent_at_work"
  "typ_at (AArch (AUserData ARMSmallPage)) monitor_buffer agent_at_work"
  "typ_at (AArch (AUserData ARMSmallPage)) tool_page agent_at_work"
  by (simp_all add: obj_at_def is_tcb is_ep is_ntfn is_cap_table well_formed_caps root_table_def
    second_table_def)

lemma aligned_places:
  "is_aligned agent_thread 11" "is_aligned monitor_thread 11" "is_aligned endpoint 4"
    "is_aligned agent_cnode 7"
  "is_aligned monitor_cnode 9" "is_aligned start_cnode 8" "is_aligned agent_root 12"
    "is_aligned agent_table 12"
  "is_aligned agent_page 30" "is_aligned pool 12" "is_aligned tool_endpoint 4"
  "is_aligned tool_notification 5" "is_aligned monitor_buffer 12" "is_aligned tool_page 12"
  by (simp_all add: places is_aligned_def)

lemma every_cap_valid:
  assumes "caps_of_state agent_at_work slot = Some cap"
  shows "agent_at_work \<turnstile> cap"
  using every_cap[OF assms]
  by (auto simp: valid_cap_def cap_aligned_def aligned_places kinds cap_defs word_bits_def
    cte_level_bits_def
          bit_simps valid_arch_cap_def wellformed_mapdata_def user_region_def valid_vm_rights_def
              vm_read_write_def vm_read_only_def
          vmsz_aligned_def Kernel_Config.config_ARM_PA_SIZE_BITS_40_def)

lemma threads_valid:
  "valid_tcb agent_thread agent_tcb agent_at_work"
    "valid_tcb monitor_thread monitor_tcb agent_at_work"
proof -
  note caps = every_cap_valid[OF has_caps(1)] every_cap_valid[OF has_caps(2)]
      every_cap_valid[OF has_caps(3)]
    every_cap_valid[OF has_caps(4)] every_cap_valid[OF has_caps(9)] every_cap_valid[OF has_caps(13)]
  have "is_valid_vtable_root root_cap" by (simp add: is_valid_vtable_root_def root_cap_def)
  with caps show "valid_tcb agent_thread agent_tcb agent_at_work"
      "valid_tcb monitor_thread monitor_tcb agent_at_work"
    by (simp_all add: valid_tcb_def ran_tcb_cap_cases agent_tcb_def monitor_tcb_def default_tcb_def
      valid_tcb_state_def
          valid_ipc_buffer_cap_def valid_bound_ntfn_def valid_arch_tcb_def default_arch_tcb_def
              kinds word_bits_def
          is_master_reply_cap_def buffer_cap_def)
qed

lemma valid_objs: "valid_objs agent_at_work"
  unfolding valid_objs_def
proof (intro ballI, clarsimp)
  fix p ko assume h: "kheap agent_at_work p = Some ko"
  then show "valid_obj p ko agent_at_work"
  proof (cases rule: heap_cases)
    case old
    then show ?thesis
      by (auto simp: init_kheap_defs global_pt_obj_def valid_obj_def valid_cs_def valid_cs_size_def
        wf_empty_bits
            word_bits_def cte_level_bits_def valid_tcb_def ran_tcb_cap_cases valid_tcb_state_def
                valid_arch_tcb_def
            valid_ipc_buffer_cap_def wellformed_pte_def valid_pt_range_def valid_bound_ntfn_def
                split: if_split_asm)
  next
    case new
    have cs: "valid_cs n c agent_at_work" if "kheap agent_at_work p = Some (CNode n c)"
        "well_formed_cnode_n n c" "n < 10" for n c
      using that every_cap_valid[of "(p, _)"] cnode_caps[OF that(1,2)]
      by (auto simp: valid_cs_def valid_cs_size_def ran_def word_bits_def cte_level_bits_def)
    from new show ?thesis
    proof (cases rule: objects_cases)
      case 7
      then show ?thesis
        by (auto simp: valid_obj_def root_table_def wellformed_pte_def valid_pt_range_def
          invalid_mapping_slots_def)
    next
      case 8
      then show ?thesis
        by (auto simp: valid_obj_def second_table_def wellformed_pte_def valid_pt_range_def
          valid_vm_rights_def vm_read_write_def)
    qed (use h threads_valid well_formed_caps in \<open>simp_all add: valid_obj_def cs valid_ep_def
        valid_ntfn_def default_notification_def valid_bound_tcb_def default_ntfn_def kinds\<close>)
  qed
qed

lemma sorted_wrt_either: "sorted_wrt R xs \<Longrightarrow> x \<in> set xs \<Longrightarrow> y \<in> set xs \<Longrightarrow> x = y \<or> R x y \<or> R y x"
  by (induction xs) auto

lemma in_order:
  "sorted_wrt (\<lambda>(p, n) (q, m). p + 2 ^ n - 1 < q)
     [(endpoint, 4), (tool_endpoint, 4), (tool_notification, 5), (agent_cnode, 7), (start_cnode, 8),
      (monitor_cnode, 9), (agent_thread, 11), (monitor_thread, 11), (agent_table, 12), (agent_root, 12),
      (pool, 12), (monitor_buffer, 12), (tool_page, 12), (agent_page, 30 :: nat)]"
  by (simp add: places)

lemma object_in_order:
  assumes "objects p = Some ko"
  shows "(p, obj_bits ko) \<in> set
     [(endpoint, 4), (tool_endpoint, 4), (tool_notification, 5), (agent_cnode, 7), (start_cnode, 8),
      (monitor_cnode, 9), (agent_thread, 11), (monitor_thread, 11), (agent_table, 12), (agent_root, 12),
      (pool, 12), (monitor_buffer, 12), (tool_page, 12), (agent_page, 30 :: nat)]"
  using assms by (cases rule: objects_cases; simp only: sizes; simp)

lemma apart: "pspace_aligned agent_at_work" "pspace_distinct agent_at_work"
proof -
  show "pspace_aligned agent_at_work"
    unfolding pspace_aligned_def
  proof
    fix p assume "p \<in> dom (kheap agent_at_work)"
    then obtain ko where ko: "kheap agent_at_work p = Some ko" by blast
    then have "is_aligned p (obj_bits ko)"
      by (cases rule: heap_cases) (auto dest: init_kheap_aligned objects_place)
    then show "is_aligned p (obj_bits (the (kheap agent_at_work p)))" by (simp add: ko)
  qed
  have new_new: "{p .. p + 2 ^ obj_bits ko - 1} \<inter> {q .. q + 2 ^ obj_bits ko' - 1} = {}"
    if "objects p = Some ko" "objects q = Some ko'" "p \<noteq> q" for p q ko ko'
  proof -
    have order: "p + 2 ^ obj_bits ko - 1 < q \<or> q + 2 ^ obj_bits ko' - 1 < p"
      using sorted_wrt_either[OF in_order object_in_order[OF that(1)] object_in_order[OF that(2)]]
          that(3) by simp
    then show ?thesis by (auto dest: order_trans)
  qed
  have old_new: "{p .. p + 2 ^ obj_bits ko - 1} \<inter> {q .. q + 2 ^ obj_bits ko' - 1} = {}"
    if "init_kheap p = Some ko" "objects q = Some ko'" for p q ko ko'
    using init_place(2)[OF that(1)] objects_place(2)[OF that(2)]
        kernel_window_range_elf_window_range_disjoint by blast
  have old_old: "{p .. p + 2 ^ obj_bits ko - 1} \<inter> {q .. q + 2 ^ obj_bits ko' - 1} = {}"
    if "init_kheap p = Some ko" "init_kheap q = Some ko'" "p \<noteq> q" for p q ko ko'
    using pspace_distinct_init_A that unfolding pspace_distinct_def
        by (simp add: kheap_init_A_st add_diff_eq)
  have new_old: "{q .. q + 2 ^ obj_bits ko' - 1} \<inter> {p .. p + 2 ^ obj_bits ko - 1} = {}"
    if "init_kheap p = Some ko" "objects q = Some ko'" for p q ko ko'
    using old_new[OF that] by blast
  show "pspace_distinct agent_at_work"
    unfolding pspace_distinct_def
  proof (intro allI impI, elim conjE)
    fix p q ko ko' assume "kheap agent_at_work p = Some ko" "kheap agent_at_work q = Some ko'"
        "p \<noteq> q"
    then show "{p .. p + (2 ^ obj_bits ko - 1)} \<inter> {q .. q + (2 ^ obj_bits ko' - 1)} = {}"
      by (elim heap_cases) (simp_all only: add_diff_eq new_new old_new new_old old_old
        not_False_eq_True)
  qed
qed

lemma reached:
  assumes "caps_of_state agent_at_work slot = Some cap" "cap \<noteq> NullCap" "p \<in> zobj_refs cap"
  shows "ex_nonz_cap_to p agent_at_work"
  using assms unfolding ex_nonz_cap_to_def by (cases slot) (auto simp: cte_wp_at_caps_of_state)

lemma live_have_caps: "if_live_then_nonz_cap agent_at_work"
proof -
  have "ex_nonz_cap_to agent_thread agent_at_work" "ex_nonz_cap_to monitor_thread agent_at_work"
    "ex_nonz_cap_to endpoint agent_at_work"
    using reached[OF has_caps(6)] reached[OF has_caps(8)] reached[OF has_caps(5)] by simp_all
  then show ?thesis
    unfolding if_live_then_nonz_cap_def obj_at_def
    by (auto elim!: heap_cases objects_cases)
       (auto simp: init_kheap_defs global_pt_obj_def live_def hyp_live_def arch_live_def
         arch_tcb_live_def default_notification_def default_ntfn_def split: if_split_asm)
qed

lemma refs:
  "sym_refs (state_refs_of agent_at_work)" "sym_refs (state_hyp_refs_of agent_at_work)"
proof -
  have "state_refs_of agent_at_work = (\<lambda>_. {})(endpoint := {(monitor_thread, EPRecv)},
      monitor_thread := {(endpoint, TCBBlockedRecv)})"
    by (rule ext)
       (auto simp: state_refs_of_def init_kheap_defs global_pt_obj_def agent_tcb_def monitor_tcb_def
         default_tcb_def default_notification_def default_ntfn_def
         elim!: heap_cases objects_cases split: option.split if_split_asm)
  then show "sym_refs (state_refs_of agent_at_work)" by (auto simp: sym_refs_def)
  have "state_hyp_refs_of agent_at_work = (\<lambda>_. {})"
    by (rule ext)
       (auto simp: state_hyp_refs_of_def init_kheap_defs global_pt_obj_def agent_tcb_def
         monitor_tcb_def default_tcb_def
         default_arch_tcb_def elim!: heap_cases objects_cases split: option.split if_split_asm)
  then show "sym_refs (state_hyp_refs_of agent_at_work)" by (simp add: sym_refs_def)
qed

lemma pspace: "valid_pspace agent_at_work"
  using valid_objs apart live_have_caps refs
  by (auto simp: valid_pspace_def zombies_final_def cte_wp_at_caps_of_state is_zombie_def cap_defs
    dest!: every_cap)

lemma plain_caps:
  assumes "caps_of_state agent_at_work slot = Some cap"
  shows "\<not> is_untyped_cap cap" "cap \<noteq> IRQControlCap" "cap \<noteq> DomainCap" "cap_irqs cap = {}"
    "untyped_range cap = {}" "cap \<noteq> ArchObjectCap (PageTableCap r t None)"
    "is_pt_cap cap \<Longrightarrow> vs_cap_ref cap \<noteq> None"
  using every_cap[OF assms] by (cases slot; auto simp: cap_defs cap_irqs_def cap_irq_opt_def)+

lemma every_reply:
  assumes "caps_of_state agent_at_work slot = Some (ReplyCap u m R)"
  shows "m \<and> slot = (u, tcb_cnode_index 2) \<and> u \<in> {agent_thread, monitor_thread}"
  using every_cap[OF assms] by (cases slot; auto simp: cap_defs)

lemma derivations: "valid_mdb agent_at_work"
proof -
  have "untyped_mdb Map.empty (caps_of_state agent_at_work)"
      "untyped_inc Map.empty (caps_of_state agent_at_work)"
    "ut_revocable (is_original_cap agent_at_work) (caps_of_state agent_at_work)"
    "irq_revocable (is_original_cap agent_at_work) (caps_of_state agent_at_work)"
    unfolding untyped_mdb_def untyped_inc_def ut_revocable_def irq_revocable_def
        using plain_caps(1,2) by blast+
  moreover have "reply_master_revocable (is_original_cap agent_at_work)
      (caps_of_state agent_at_work)"
    unfolding reply_master_revocable_def is_master_reply_cap_def
        by (auto split: cap.splits dest!: every_reply)
  moreover have "reply_mdb Map.empty (caps_of_state agent_at_work)"
    unfolding reply_mdb_def reply_caps_mdb_def reply_masters_mdb_def by (auto dest!: every_reply)
  ultimately show ?thesis
    by (simp add: valid_mdb_def mdb_cte_at_def no_mloop_def descendants_inc_def valid_arch_mdb_def)
qed

lemma originals: "valid_ioc agent_at_work"
  by (auto simp: valid_ioc_def cte_wp_at_caps_of_state has_caps)

lemma idle: "valid_idle agent_at_work" "only_idle agent_at_work"
proof -
  have i: "init_kheap idle_thread_ptr = Some (TCB init_idle_tcb)"
    by (simp add: init_kheap_defs ptr_defs kernel_elf_base_num)
  show "valid_idle agent_at_work"
    by (simp add: valid_idle_def pred_tcb_at_def obj_at_def old_object[OF i] init_idle_tcb_def
      valid_arch_idle_def)
  show "only_idle agent_at_work"
    by (auto simp: only_idle_def pred_tcb_at_def obj_at_def agent_tcb_def monitor_tcb_def
      init_kheap_defs global_pt_obj_def
          elim!: heap_cases objects_cases split: if_split_asm)
qed

lemma slots_reached: "if_unsafe_then_cap agent_at_work"
proof -
  have "ex_cte_cap_wp_to (appropriate_cte_cap cap) (p, i) agent_at_work"
    if "caps_of_state agent_at_work (r, j) = Some c" "appropriate_cte_cap cap c"
      "(p, i) \<in> cte_refs c (interrupt_irq_node agent_at_work)" for r j c p i cap
    using that unfolding ex_cte_cap_wp_to_def by (auto simp: cte_wp_at_caps_of_state)
  note by_cap = this[OF has_caps(1)] this[OF has_caps(3)] this[OF has_caps(6)] this[OF has_caps(7)]
      this[OF has_caps(8)]
  show ?thesis
    unfolding if_unsafe_then_cap_def
    by (auto dest!: every_cap intro: by_cap simp: tcb_cap_cases_def appropriate_cte_cap_def
      cap_defs)
qed

lemma replies: "valid_reply_caps agent_at_work" "valid_reply_masters agent_at_work"
  by (auto simp: valid_reply_caps_def unique_reply_caps_def has_reply_cap_def is_reply_cap_to_def
    cte_wp_at_caps_of_state
        valid_reply_masters_def is_master_reply_cap_to_def cap_defs dest!: every_cap)

lemma cap_range_window:
  assumes "caps_of_state agent_at_work slot = Some cap"
  shows "cap_range cap \<subseteq> kernel_window_range"
  using every_cap[OF assms] place_in_window[of agent_thread] place_in_window[of monitor_thread]
    place_in_window[of endpoint] place_in_window[of agent_cnode] place_in_window[of monitor_cnode]
    place_in_window[of start_cnode] place_in_window[of agent_root] place_in_window[of agent_table]
    place_in_window[of agent_page] place_in_window[of pool] place_in_window[of tool_endpoint]
    place_in_window[of tool_notification] place_in_window[of monitor_buffer] place_in_window[of tool_page]
  by (auto simp: cap_defs cap_range_def objects_def)

lemma global_refs_same: "global_refs agent_at_work = global_refs (init_A_st :: det_state)"
  by (simp add: global_refs_def init_A_st_simps)

lemma globals: "valid_global_refs agent_at_work"
proof -
  have "global_refs agent_at_work \<inter> kernel_window_range = {}"
    unfolding global_refs_same global_refs_init_A_st using init_place(1) by blast
  then show ?thesis using cap_range_window unfolding valid_global_refs_def valid_refs_def
      cte_wp_at_caps_of_state by blast
qed

lemma arch: "valid_arch_state agent_at_work"
proof -
  have g: "kheap agent_at_work arm_global_pt_ptr = Some (ArchObj global_pt_obj)"
    by (rule old_object[OF init_kheap_global_pt])
  show ?thesis
    using valid_uses_init_A_st
    by (auto simp: valid_arch_state_def valid_asid_table_def init_arch_state_def tables
      asid_entry_def pool_entries_def
          asid_low_bits_of_def in_omonad obind_def vmid_inv_def is_inv_def valid_vmid_table_def
              cur_vcpu_def valid_global_arch_objs_def
          valid_global_tables_def obj_at_def g global_pt_obj_def empty_pt_def valid_numlistregs_def
              word_bits_def opt_map_def)
qed

lemma fpu: "valid_cur_fpu agent_at_work"
  by (auto simp: valid_cur_fpu_def is_tcb_cur_fpu_def obj_at_def init_arch_state_def agent_tcb_def
    monitor_tcb_def
        default_tcb_def default_arch_tcb_def init_kheap_defs global_pt_obj_def
        elim!: heap_cases objects_cases split: if_split_asm)

lemma irqs: "valid_irq_node agent_at_work" "valid_irq_handlers agent_at_work"
    "valid_irq_states agent_at_work"
proof -
  have "invs (init_A_st :: det_state)" by (rule invs_A)
  then have "valid_irq_node (init_A_st :: det_state)" by (simp add: invs_def valid_state_def)
  then show "valid_irq_node agent_at_work"
    unfolding valid_irq_node_def obj_at_def by (auto simp: kheap_init_A_st dest: old_object)
  show "valid_irq_handlers agent_at_work"
    by (auto simp: valid_irq_handlers_def ran_def cap_irqs_def cap_irq_opt_def cap_defs dest!:
      every_cap)
  show "valid_irq_states agent_at_work"
    by (simp add: valid_irq_states_def init_machine_state_def valid_irq_masks_def
      init_irq_masks_def)
qed

lemma machine: "valid_machine_state agent_at_work"
  by (simp add: valid_machine_state_def init_machine_state_def init_underlying_memory_def)

lemma vspace: "valid_vspace_objs agent_at_work"
proof -
  have "valid_vspace_obj level ao agent_at_work"
    if "vs_lookup_table lowest asid vref agent_at_work = Some (level, p)"
        "vspace_objs_of agent_at_work p = Some ao"
    for lowest asid vref level p ao
    using every_lookup[OF that(1)] that(2)
    by (auto simp: in_omonad vspace_obj_of_def pool_entries_def kinds root_table_def
      second_table_def table_places
          levels data_at_def vmsize_of_level_def level_type_def)
  then show ?thesis unfolding valid_vspace_objs_def by blast
qed

lemma lookups_have_caps: "valid_vs_lookup agent_at_work"
  unfolding valid_vs_lookup_def
proof (intro allI impI)
  fix lowest level asid vref p
  assume l: "vs_lookup_target lowest asid vref agent_at_work = Some (level, p)" and u:
      "vref \<in> user_region"
  from l obtain a q where "vs_lookup_table lowest asid vref agent_at_work = Some (a, q)"
    by (auto simp: vs_lookup_target_def vs_lookup_slot_def in_omonad)
  with l have q: "vs_lookup_table lowest asid vref agent_at_work = Some (level, q)"
      and t: "if level = asid_pool_level then vspace_for_pool q asid (asid_pools_of agent_at_work)
          = Some p
        else pte_refs_of (level_type level) (pt_slot_offset level q vref) agent_at_work = Some p"
    by (cases "a = asid_pool_level"; auto simp: vs_lookup_target_def vs_lookup_slot_def in_omonad)+
  have two: "(2 :: vm_level) \<noteq> asid_pool_level" "level_type (2 :: vm_level) = NormalPT_T"
    by (simp_all add: asid_pool_level_def levels level_type_def)
  from every_lookup[OF q] show "asid \<noteq> 0 \<and> (\<exists>p' cap. caps_of_state agent_at_work p' = Some cap
      \<and> obj_refs cap = {p} \<and> vs_cap_ref cap = Some (asid, vref_for_level vref level))"
  proof (elim disjE conjE)
    assume a: "asid_high_bits_of asid = 0" "level = asid_pool_level" "q = pool"
    then have "asid = 1" "p = agent_root" using t
      by (auto simp: vspace_for_pool_def entry_for_pool_def in_omonad tables pool_entries_def
        asid_one split: if_split_asm)
    then show ?thesis using has_caps(9) u a(2)
        by (fastforce simp: root_cap_def vref_for_level_asid_pool user_region_def)
  next
    assume a: "asid = 1" "level = max_pt_level" "q = agent_root"
    then have "p = agent_table" "ucast (pt_index max_pt_level vref) = (0 :: vs_index)" using t
        root_entry[of vref]
      by (auto simp: in_omonad pptr_from_pte_def pte_base_addr_def table_places split: if_split_asm)
    then show ?thesis using has_caps(10) low_addresses(1)[OF u] a by (fastforce simp: table_cap_def)
  next
    assume a: "asid = 1" "level = 2" "q = agent_table"
        "ucast (pt_index max_pt_level vref) = (0 :: vs_index)"
    then have "p = agent_page" "ucast (pt_index 2 vref) = (0 :: pt_index)" using t
        second_entry[of vref] two
      by (auto simp: in_omonad pptr_from_pte_def pte_base_addr_def table_places split: if_split_asm)
    then show ?thesis using has_caps(11) low_addresses(2)[OF u a(4)] a
        by (fastforce simp: page_cap_def)
  qed
qed

lemma arch_caps: "valid_arch_caps agent_at_work"
proof -
  have "valid_asid_pool_caps agent_at_work"
    using has_caps(12) by (fastforce simp: valid_asid_pool_caps_def pool_cap_def split:
        if_split_asm)
  moreover have "valid_table_caps agent_at_work" "unique_table_caps agent_at_work"
    unfolding valid_table_caps_def unique_table_caps_def using plain_caps(6,7) by blast+
  moreover have "unique_table_refs agent_at_work"
  proof -
    have "table_cap_ref cap = (if obj_refs cap = {agent_root} \<or> obj_refs cap = {agent_table}
        then Some (1, 0)
        else if obj_refs cap = {pool} then Some (0, 0) else None)"
      if "caps_of_state agent_at_work slot = Some cap" for slot cap
      using every_cap[OF that]
      by (simp only: insert_iff empty_iff prod.inject; elim disjE conjE; simp add: cap_defs
        table_cap_ref_def)
    then show ?thesis unfolding unique_table_refs_def by metis
  qed
  ultimately show ?thesis using lookups_have_caps by (simp add: valid_arch_caps_def)
qed

lemma windows: "pspace_in_kernel_window agent_at_work" "cap_refs_in_kernel_window agent_at_work"
proof -
  have w: "kernel_window agent_at_work = kernel_window_range"
      "kernel_elf_window agent_at_work = kernel_elf_window_range"
    using kernel_window_init_st kernel_elf_window_init_st by (simp_all add: init_A_st_simps)
  show "pspace_in_kernel_window agent_at_work"
    unfolding pspace_in_kernel_window_def w global_refs_same global_refs_init_A_st
  proof (intro conjI allI impI)
    show "{p .. p + 2 ^ obj_bits ko - 1} \<subseteq> kernel_window_range
        \<or> {p .. p + 2 ^ obj_bits ko - 1} \<subseteq> kernel_elf_window_range"
      if "kheap agent_at_work p = Some ko" for p ko
      using that init_place(2) objects_place(2) by (cases rule: heap_cases) blast+
    show "dom init_kheap \<subseteq> kernel_elf_window_range"
      using dom_init_kheap_kernel_elf_window by (simp add: kernel_elf_window_init_st)
    show "dom (kheap agent_at_work) \<inter> kernel_elf_window_range \<subseteq> dom init_kheap"
    proof
      fix p assume p: "p \<in> dom (kheap agent_at_work) \<inter> kernel_elf_window_range"
      then obtain ko where "kheap agent_at_work p = Some ko" by blast
      then show "p \<in> dom init_kheap"
      proof (cases rule: heap_cases)
        case new
        then show ?thesis using place_in_window p kernel_window_range_elf_window_range_disjoint
            by blast
      qed blast
    qed
  qed
  show "cap_refs_in_kernel_window agent_at_work"
    using cap_range_window w(1)
    unfolding cap_refs_in_kernel_window_def valid_refs_def cte_wp_at_caps_of_state
        not_kernel_window_def by blast
qed

lemma devices: "pspace_respects_device_region agent_at_work"
    "cap_refs_respects_device_region agent_at_work"
proof -
  have none: "device_mem agent_at_work = Map.empty"
    by (rule ext)
       (auto simp: device_mem_def in_device_frame_def obj_at_def a_type_def init_kheap_defs
         global_pt_obj_def
         root_table_def second_table_def elim!: heap_cases objects_cases split: if_split_asm)
  show "pspace_respects_device_region agent_at_work"
    by (simp add: pspace_respects_device_region_def none init_machine_state_def)
  show "cap_refs_respects_device_region agent_at_work"
    by (auto simp: cap_refs_respects_device_region_def cte_wp_at_caps_of_state
      cap_range_respects_device_region_def
          init_machine_state_def cap_defs dest!: every_cap)
qed

theorem agent_at_work_invs: "invs agent_at_work"
  using pspace derivations originals idle slots_reached replies globals arch fpu irqs machine vspace
      arch_caps
    windows devices kinds(1)
  by (simp add: invs_def valid_state_def cur_tcb_def valid_global_objs_def valid_kernel_mappings_def
        equal_kernel_mappings_def valid_asid_map_def valid_global_vspace_mappings_def
            init_arch_state_def)

lemma agent_at_work_sched: "valid_list agent_at_work" "valid_sched agent_at_work"
proof -
  show "valid_list agent_at_work" by (simp add: valid_list_2_def)
  have i: "kheap agent_at_work idle_thread_ptr = Some (TCB init_idle_tcb)"
    by (rule old_object) (simp add: init_kheap_defs ptr_defs kernel_elf_base_num)
  show "valid_sched agent_at_work"
    by (auto simp: valid_sched_def valid_queues_2_def ct_not_in_q_def valid_sched_action_def
      weak_valid_sched_action_def
          ct_in_cur_domain_2_def not_queued_def is_activatable_def valid_blocked_def
              valid_idle_etcb_def etcb_at'_def
          etcbs_of'_def pred_tcb_at_def obj_at_def st_tcb_at_kh_def obj_at_kh_def i
              init_idle_tcb_def etcb_of_def
          agent_tcb_def monitor_tcb_def default_tcb_def default_domain_def in_cur_domain_def
          dest!: init_kheap_TCB elim!: heap_cases objects_cases split: option.splits
              kernel_object.splits)
qed

subsection \<open>The integrity conditions hold in it\<close>

text \<open>
  The agent is untrusted. Its thread, its CNode, its page tables and every byte of its page belong
  to it, and so does its address space. The endpoint for requests to the monitor has a party of its own.
\<close>

datatype example_party = Agent | Monitor | Requests | Channel | Nobody

definition belongs_to :: "obj_ref \<Rightarrow> example_party" where
  "belongs_to p =
    (if p \<in> {agent_thread, agent_cnode, agent_root, agent_table} \<union> ptr_range agent_page 30
      then Agent
     else if p \<in> {monitor_thread, monitor_cnode} \<union> ptr_range monitor_buffer 12 then Monitor
     else if p = endpoint then Requests
     else if p \<in> {tool_endpoint, tool_notification} then Channel else Nobody)"

definition example :: "example_party PAS" where
  "example = \<lparr>pasObjectAbs = belongs_to, pasASIDAbs = \<lambda>asid. if asid = 1 then Agent else Nobody,
     pasIRQAbs = \<lambda>_. Nobody, pasPolicy = {}, pasSubject = Agent, pasMayActivate = True,
     pasMayEditReadyQueues = True, pasMaySendIrqs = True, pasDomainAbs = \<lambda>_. UNIV\<rparr>"

lemma example_simps [simp]:
  "pasObjectAbs example = belongs_to" "pasASIDAbs example asid
    = (if asid = 1 then Agent else Nobody)"
  "pasIRQAbs example irq = Nobody" "pasSubject example = Agent" "pasMayActivate example"
  "pasMayEditReadyQueues example" "pasMaySendIrqs example" "pasDomainAbs example d = UNIV"
  "running example Agent = example"
  by (simp_all add: example_def running_def)

lemma who [simp]:
  "belongs_to agent_thread = Agent" "belongs_to agent_cnode = Agent" "belongs_to agent_root = Agent"
  "belongs_to agent_table = Agent" "belongs_to agent_page = Agent"
    "belongs_to monitor_thread = Monitor"
  "belongs_to monitor_cnode = Monitor" "belongs_to endpoint = Requests"
    "belongs_to start_cnode = Nobody"
  "belongs_to pool = Nobody" "belongs_to tool_endpoint = Channel"
  "belongs_to tool_notification = Channel" "belongs_to monitor_buffer = Monitor"
  "belongs_to tool_page = Nobody"
  by (simp_all add: belongs_to_def ptr_range_def places)

lemma old_belongs: "init_kheap p = Some ko \<Longrightarrow> belongs_to p = Nobody"
proof -
  assume o: "init_kheap p = Some ko"
  have "ptr_range agent_page 30 \<subseteq> kernel_window_range"
    using objects_place(2)[of agent_page "ArchObj (DataPage False ARMHugePage)", unfolded sizes]
    by (simp add: objects_def ptr_range_def)
  moreover have "ptr_range monitor_buffer 12 \<subseteq> kernel_window_range"
    using objects_place(2)[of monitor_buffer "ArchObj (DataPage False ARMSmallPage)", unfolded sizes]
    by (simp add: objects_def ptr_range_def)
  moreover have "{agent_thread, agent_cnode, agent_root, agent_table, monitor_thread, monitor_cnode,
      endpoint, tool_endpoint, tool_notification}
      \<subseteq> kernel_window_range"
    by (simp add: place_in_window objects_def)
  ultimately show "belongs_to p = Nobody" using init_place(1)[OF o] unfolding belongs_to_def by auto
qed

theorem agent_at_work_set_apart: "set_apart example agent_at_work"
proof -
  have "no_grant agent_at_work"
    unfolding no_grant_def
    by (auto dest!: every_cap simp: cap_defs)
       (auto simp: agent_tcb_def monitor_tcb_def init_idle_tcb_def dest!: init_kheap_TCB elim!:
         heap_cases objects_cases)
  moreover have "channels_apart example agent_at_work"
  proof -
    have "p \<in> {endpoint, tool_endpoint, tool_notification}" if "ep_at p agent_at_work \<or> ntfn_at p agent_at_work" for p
      using that by (auto simp: obj_at_def is_ep_def is_ntfn_def init_kheap_defs global_pt_obj_def
        elim!: heap_cases objects_cases split: if_split_asm)
    moreover have "belongs_to t \<notin> {Requests, Channel}" if "kheap agent_at_work t = Some (TCB tcb)" for t tcb
      using that by (auto dest: old_belongs elim!: heap_cases objects_cases)
    ultimately show ?thesis unfolding channels_apart_def by fastforce
  qed
  moreover have "own_caps example agent_at_work"
    unfolding own_caps_def by (auto dest!: every_cap simp: cap_defs)
  moreover have "own_derived example agent_at_work" by (simp add: own_derived_def)
  moreover have "own_tables example agent_at_work"
    unfolding own_tables_def
    by (auto dest: old_belongs elim!: heap_cases objects_cases simp: root_table_def second_table_def
      table_places
          agent_tcb_def default_tcb_def default_arch_tcb_def pool_entries_def split: if_split_asm)
  ultimately show ?thesis by (simp add: set_apart_def)
qed

lemma agent_running: "ct_running agent_at_work"
  by (simp add: ct_in_state_def pred_tcb_at_def obj_at_def agent_tcb_def)

text \<open>So the agent may enter the kernel with any event, and a run can start there.\<close>

theorem may_run_witness: "may_run example {Agent} agent_at_work"
proof -
  have "state_keeps_rules example agent_at_work"
    by (rule set_apart_keeps_rules[OF agent_at_work_invs agent_at_work_set_apart])
  moreover have "irq_map_wellformed example agent_at_work"
  proof -
    have "global_refs (init_A_st :: det_state) = dom init_kheap" by (rule global_refs_init_A_st)
    then have "interrupt_irq_node (init_A_st :: det_state) irq \<in> dom init_kheap" for irq
      unfolding global_refs_def by blast
    then show ?thesis by (simp add: irq_map_wellformed_aux_def) (metis domD old_belongs)
  qed
  moreover have "valid_cur_hyp agent_at_work"
    by (simp add: valid_cur_hyp_def valid_cur_vcpu_def active_cur_vcpu_of_def init_arch_state_def
          pred_tcb_at_def obj_at_def agent_tcb_def default_tcb_def default_arch_tcb_def)
  moreover have "domain_sep_inv True agent_at_work agent_at_work"
    by (auto simp: domain_sep_inv_def cte_wp_at_caps_of_state cap_defs dest!: every_cap)
  ultimately show ?thesis
    using agent_at_work_invs agent_at_work_sched agent_running
    by (simp add: may_run_def schact_is_rct_def tcb_domain_map_wellformed_aux_def)
qed

theorem may_enter_witness: "may_enter example ev agent_at_work"
  using may_run_may_enter[OF may_run_witness, of Agent ev] agent_running by (simp add: enters_def)

theorem may_go_on_witness: "may_go_on example {Agent} ((tc, agent_at_work), UserMode, None)"
  using may_run_witness agent_running by simp

text \<open>
  The conditions of \<open>monitor_entry_keeps_rules\<close> can hold as well, for an interrupt, a yield and a
  reply. \<open>Agentic_Monitor_At_Work.thy\<close> has a state in which the monitor runs, for every kind of call.
\<close>

theorem monitor_entry_witness:
  assumes "ev \<in> {event.Interrupt, SyscallEvent SysYield, SyscallEvent SysReply}"
  shows "no_vcpu_active (arch_state agent_at_work)"
    and "may_do example {Agent} (channels example {Agent} agent_at_work) ev agent_at_work"
proof -
  show "no_vcpu_active (arch_state agent_at_work)"
    by (simp add: no_vcpu_active_def init_arch_state_def)
  have "may_answer agent_at_work"
    by (auto simp: may_answer_def dest: every_reply)
  then show "may_do example {Agent} (channels example {Agent} agent_at_work) ev agent_at_work"
    using assms by auto
qed

text \<open>The agent really can reach the monitor there.\<close>

lemma agent_can_call: "(Agent, Types.Call, Requests) \<in> authority example agent_at_work"
proof -
  have "(agent_cnode, Types.Call, endpoint) \<in> state_objs_to_policy agent_at_work"
    using has_caps(5) unfolding state_objs_to_policy_def
    by (rule sbta_caps[where ptr="(agent_cnode, [False, False])", simplified])
       (auto simp: cap_auth_conferred_def cap_rights_to_auth_def)
  then have "(belongs_to agent_cnode, Types.Call, belongs_to endpoint) \<in> authority example
      agent_at_work"
    unfolding authority_def auth_graph_map_def by force
  then show ?thesis by simp
qed

end

end
