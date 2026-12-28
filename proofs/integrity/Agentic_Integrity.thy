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
  write to it, and it is no thread's message buffer.\<close>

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
  assumes "authority aag s \<subseteq> state_policy (running aag u) st" "u \<in> untrusted"
    and "out_of_reach aag untrusted st p" "v \<in> untrusted"
  shows "(v, Types.Write, pasObjectAbs aag p) \<notin> authority aag s"
  using assms state_policy_adds_no_write[of v "pasObjectAbs aag p" "running aag u" st]
  by (auto simp: out_of_reach_def authority_running)

lemma refined_authority:
  "pas_refined (for_state (running aag u) st) s \<Longrightarrow> authority aag s \<subseteq> state_policy (running aag u) st"
  unfolding pas_refined_def asids_for_state irqs_for_state
  using authority_running[of aag u s, unfolded authority_def] by (auto simp: authority_def)

lemma entry_out_of_reach:
  assumes "u \<in> untrusted" "may_run aag untrusted st" "enters aag u ev st" "(r, s) \<in> fst (call_kernel ev st)"
    and p: "out_of_reach aag untrusted st p"
  shows "out_of_reach aag untrusted s p
    \<and> underlying_memory (machine_state s) p = underlying_memory (machine_state st) p"
proof -
  have enter: "may_enter (running aag u) ev st" using may_run_may_enter[OF assms(2,1,3)] .
  have int: "integrity (for_state (running aag u) st) {} st s"
    using use_valid[OF assms(4) kernel_entry_integrity] enter by blast
  note no_write = no_new_write[OF refined_authority[OF entry_refined[OF assms(1-4)]] assms(1) p]
  have objs: "valid_objs s"
    using kernel_entry_keeps_rules[OF assms(1-4)] by (simp add: may_run_def invs_def valid_state_def valid_pspace_def)
  have "p \<notin> auth_ipc_buffers s t" for t
  proof (cases "pasObjectAbs aag t \<in> untrusted")
    case True
    then show ?thesis using buffer_authority[OF _ objs, of p t aag] no_write by blast
  next
    case False
    then show ?thesis using buffers_kept[OF int, of t] p assms(1) by (auto simp: out_of_reach_def)
  qed
  moreover have "underlying_memory (machine_state s) p = underlying_memory (machine_state st) p"
    by (rule memory_unchanged[OF int]) (use p assms(1) in \<open>auto simp: out_of_reach_def authority_running\<close>)
  ultimately show ?thesis using no_write p unfolding out_of_reach_def by blast
qed

lemma saved_out_of_reach:
  assumes "may_run aag untrusted st" "u \<in> untrusted" "(r, s) \<in> fst (save_registers tc t st)"
    and p: "out_of_reach aag untrusted st p"
  shows "out_of_reach aag untrusted s p \<and> machine_state s = machine_state st"
proof -
  have "pas_refined (for_state (running aag u) st) s"
    by (rule use_valid[OF assms(3) save_registers_refined may_run_refined[OF assms(1,2)]])
  note no_write = no_new_write[OF refined_authority[OF this] assms(2) p]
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
  assumes "only_machine st s" "out_of_reach aag untrusted st p"
  shows "out_of_reach aag untrusted s p"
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
    and p: "out_of_reach aag untrusted (snd (fst g)) p"
  shows "out_of_reach aag untrusted (snd (fst g')) p \<and>
    underlying_memory (machine_state (snd (fst g'))) p = underlying_memory (machine_state (snd (fst g))) p"
proof -
  obtain tc s m e tc' s' m' e' where g: "g = ((tc, s), m, e)" "g' = ((tc', s'), m', e')"
    by (metis prod.exhaust)
  have ok: "may_run aag untrusted s" and p': "out_of_reach aag untrusted s p" using assms(2) p g by simp_all
  from assms(1,2)[unfolded g] show ?thesis
  proof (cases rule: step_cases)
    case (enter u ev s1 r r1)
    note saved = saved_out_of_reach[OF ok enter(1,2) p']
    show ?thesis using entry_out_of_reach[OF enter(1,4,5,3)] saved by (simp add: g)
  next
    case (compute u uop r)
    have "only_machine s s'"
      by (rule use_valid[OF compute(4) program_only_machine]) (rule only_machine_refl)
    moreover have "underlying_memory (machine_state s') p = underlying_memory (machine_state s) p"
      by (rule memory_unchanged[OF program_step_integrity[OF ok compute(1,2,4)]])
         (use p' compute(1) in \<open>auto simp: out_of_reach_def authority_running\<close>)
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
    then show ?case using step_goes_on[OF step(2)] step_out_of_reach[OF step(2)] by simp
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
    by (simp add: state_keeps_rules_iff init_authority)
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

text \<open>The conditions for repeated entries hold there too, for the same party.\<close>

theorem may_run_witness:
  "may_run nothing_yet {True} init_A_st \<and> enters nothing_yet True event.Interrupt init_A_st"
proof -
  have same: "running nothing_yet True = nothing_yet" by (simp add: running_def nothing_yet_def)
  have idle: "ct_idle (init_A_st :: det_state)" by (rule ct_idle_init_A_st)
  then have "\<not> ct_running (init_A_st :: det_state)"
    by (auto simp: ct_in_state_def pred_tcb_at_def obj_at_def)
  moreover have "pasDomainAbs nothing_yet d = UNIV" "pasMayActivate nothing_yet"
    "pasMayEditReadyQueues nothing_yet" "pasMaySendIrqs nothing_yet" for d
    by (simp_all add: nothing_yet_def)
  ultimately show ?thesis
    using idle may_enter_witness unfolding may_run_def may_enter_def enters_def by (simp add: same)
qed

text \<open>A run can start there.\<close>

theorem may_go_on_witness: "may_go_on nothing_yet {True} ((tc, init_A_st), IdleMode, None)"
  using may_run_witness by (simp add: ct_idle_init_A_st)

subsection \<open>An agent, a monitor and an endpoint between them\<close>

text \<open>The agent can call the monitor, which waits for requests and controls the agent's thread.
  The state is only about who holds what: that the kernel's invariants hold in it is not shown.\<close>

datatype example_party = Agent | Monitor | Channel | Nobody

definition agent_and_monitor :: det_state where
  "agent_and_monitor = init_A_st\<lparr>kheap := [
     0x1000 \<mapsto> TCB (default_tcb 0\<lparr>tcb_ctable := CNodeCap 0x2000 1 [], tcb_state := Running,
       tcb_reply := ReplyCap 0x1000 True {AllowGrant, AllowWrite}\<rparr>),
     0x2000 \<mapsto> CNode 1 [[False] \<mapsto> EndpointCap 0x3000 7 {AllowWrite, AllowGrantReply}, [True] \<mapsto> NullCap],
     0x3000 \<mapsto> kernel_object.Endpoint (RecvEP [0x4000]),
     0x4000 \<mapsto> TCB (default_tcb 0\<lparr>tcb_ctable := CNodeCap 0x5000 1 [],
       tcb_state := BlockedOnReceive 0x3000 \<lparr>receiver_can_grant = False\<rparr>,
       tcb_reply := ReplyCap 0x4000 True {AllowGrant, AllowWrite}\<rparr>),
     0x5000 \<mapsto> CNode 1 [[False] \<mapsto> EndpointCap 0x3000 0 {AllowRead}, [True] \<mapsto> ThreadCap 0x1000]]\<rparr>"

definition agent_runs :: "example_party PAS" where
  "agent_runs = \<lparr>pasObjectAbs = (\<lambda>_. Nobody)(0x1000 := Agent, 0x2000 := Agent, 0x3000 := Channel,
       0x4000 := Monitor, 0x5000 := Monitor),
     pasASIDAbs = \<lambda>_. Nobody, pasIRQAbs = \<lambda>_. Nobody, pasPolicy = {}, pasSubject = Agent,
     pasMayActivate = True, pasMayEditReadyQueues = True, pasMaySendIrqs = True,
     pasDomainAbs = \<lambda>_. UNIV\<rparr>"

lemma example_caps:
  "caps_of_state agent_and_monitor (p, i) = Some cap \<Longrightarrow>
     cap = NullCap
   \<or> p = 0x1000 \<and> cap \<in> {CNodeCap 0x2000 1 [], ReplyCap 0x1000 True {AllowGrant, AllowWrite}}
   \<or> p = 0x2000 \<and> cap = EndpointCap 0x3000 7 {AllowWrite, AllowGrantReply}
   \<or> p = 0x4000 \<and> cap \<in> {CNodeCap 0x5000 1 [], ReplyCap 0x4000 True {AllowGrant, AllowWrite}}
   \<or> p = 0x5000 \<and> cap \<in> {EndpointCap 0x3000 0 {AllowRead}, ThreadCap 0x1000}"
  by (auto simp: caps_of_state_cte_wp_at cte_wp_at_cases agent_and_monitor_def default_tcb_def
                 tcb_cap_cases_def
           split: if_splits)

theorem agent_and_monitor_set_apart: "set_apart agent_runs agent_and_monitor"
proof -
  have asids: "arm_asid_table (arch_state agent_and_monitor) = Map.empty"
    by (simp add: agent_and_monitor_def init_A_st_def init_arch_state_def)
  have cdt: "cdt agent_and_monitor = Map.empty"
    by (simp add: agent_and_monitor_def init_A_st_def init_cdt_def)
  have "no_grant agent_and_monitor"
    unfolding no_grant_def
    by (auto dest!: example_caps) (auto simp: agent_and_monitor_def split: if_splits)
  moreover have "channels_apart agent_runs agent_and_monitor"
    by (auto simp: channels_apart_def agent_runs_def agent_and_monitor_def obj_at_def is_ep_def
                   is_ntfn_def split: if_splits)
  moreover have "own_caps agent_runs agent_and_monitor"
    unfolding own_caps_def
    by (auto dest!: example_caps simp: agent_runs_def split: if_splits)
  moreover have "own_derived agent_runs agent_and_monitor" by (simp add: own_derived_def cdt)
  moreover have "own_tables agent_runs agent_and_monitor"
    by (auto simp: own_tables_def asids agent_and_monitor_def default_tcb_def default_arch_tcb_def
             split: if_splits)
  ultimately show ?thesis by (simp add: set_apart_def)
qed

text \<open>The agent really can reach the monitor there.\<close>

lemma agent_can_call: "(Agent, Types.Call, Channel) \<in> authority agent_runs agent_and_monitor"
proof -
  have "caps_of_state agent_and_monitor (0x2000, [False])
      = Some (EndpointCap 0x3000 7 {AllowWrite, AllowGrantReply})"
    by (auto simp: caps_of_state_cte_wp_at cte_wp_at_cases agent_and_monitor_def
                   well_formed_cnode_n_def length_Suc_conv ex_bool_eq)
  then have "(0x2000, Types.Call, 0x3000) \<in> state_objs_to_policy agent_and_monitor"
    unfolding state_objs_to_policy_def
    by (rule sbta_caps[where ptr="(0x2000, [False])", simplified])
       (auto simp: cap_auth_conferred_def cap_rights_to_auth_def)
  then have "(pasObjectAbs agent_runs 0x2000, Types.Call, pasObjectAbs agent_runs 0x3000)
      \<in> authority agent_runs agent_and_monitor"
    unfolding authority_def auth_graph_map_def by blast
  moreover have "pasObjectAbs agent_runs 0x2000 = Agent" "pasObjectAbs agent_runs 0x3000 = Channel"
    by (simp_all add: agent_runs_def)
  ultimately show ?thesis by simp
qed

end

end
