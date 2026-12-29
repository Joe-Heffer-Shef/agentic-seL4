(*
 * The conditions of the integrity theorem at the start of the agent's image, from what the image's
 * description says, and runs that begin when the kernel hands over. For issue 90.
 *)

theory Agentic_From_Boot
  imports Agentic_Monitor_At_Work Agentic_Start_Up
begin

text \<open>
  \<open>agent_image_keeps_plan\<close> assumes four things about the state after start-up: the kernel's own
  invariants, that nobody can pass capabilities on, that endpoints are apart from the parties, and
  the rules of the integrity theorem. It also assumes at every call of the monitor that no
  virtual processor is active. This theory replaces them.

  \<^item> The kernel's invariants hold after start-up if they held when the kernel started its first
    thread. Nothing about the loader is assumed for this.
  \<^item> The rest follows if the state is as the image's description says.
  \<^item> No virtual processor is active when the monitor runs, because its thread has none.
\<close>

section \<open>The kernel's invariants hold from the start\<close>

text \<open>
  \<open>any_step\<close> is any step of l4v's machine, whichever thread runs and whatever it asks for. So it
  covers the capDL loader, which has far more rights than the monitor. l4v assumes the kernel's
  invariants for the state in which the kernel starts its first thread (\<open>Init_A\<close>), and so do we. \<open>valid_cur_hyp\<close>,
  about virtual processors, is not a part of \<open>Init_A\<close>.
\<close>

definition any_step :: "(det_state global_state \<times> det_state global_state) set" where
  "any_step = {(g, g'). \<exists>uop. (g, g') \<in> Step (ADT_A uop) ()}"

definition kernel_sound :: "det_state \<Rightarrow> bool" where
  "kernel_sound s \<longleftrightarrow> einvs s \<and> valid_cur_hyp s \<and> schact_is_rct s \<and> (ct_running s \<or> ct_idle s)"

fun fits_mode :: "det_state \<Rightarrow> mode \<Rightarrow> event option \<Rightarrow> bool" where
  "fits_mode s UserMode e = (ct_running s \<and> e = None)"
| "fits_mode s IdleMode e = (ct_idle s \<and> e = None)"
| "fits_mode s KernelMode e = (\<exists>ev. e = Some ev \<and> (ev \<noteq> event.Interrupt \<longrightarrow> ct_running s))"

definition sound :: "det_state global_state \<Rightarrow> bool" where
  "sound g \<longleftrightarrow> kernel_sound (snd (fst g)) \<and> fits_mode (snd (fst g)) (fst (snd g)) (snd (snd g))"

lemma machine_sound:
  assumes "kernel_sound st" "only_machine st s" "invs s"
  shows "kernel_sound s \<and> ct_running s = ct_running st \<and> ct_idle s = ct_idle st"
proof -
  obtain m where s: "s = st\<lparr>machine_state := m\<rparr>" using assms(2) unfolding only_machine_def by blast
  have "valid_list s \<and> valid_sched s \<and> valid_cur_hyp s \<and> ct_running s = ct_running st \<and> ct_idle s = ct_idle st"
    using assms(1) unfolding kernel_sound_def s
    by (simp add: AARCH64.valid_cur_hyp_def AARCH64.valid_cur_vcpu_def AARCH64.active_cur_vcpu_of_def ct_in_state_def)
  moreover have "schact_is_rct s" using assms(1) by (simp add: kernel_sound_def s schact_is_rct_def)
  ultimately show ?thesis using assms(1,3) unfolding kernel_sound_def by blast
qed

lemma program_sound:
  assumes "kernel_sound st" "ct_running st" "(r, s) \<in> fst (do_user_op uop tc st)"
  shows "kernel_sound s \<and> ct_running s"
proof -
  have "only_machine st s" by (rule use_valid[OF assms(3) program_only_machine]) (rule only_machine_refl)
  moreover have "invs s" using use_valid[OF assms(3) do_user_op_invs] assms(1,2) by (simp add: kernel_sound_def)
  ultimately show ?thesis using machine_sound[OF assms(1)] assms(2) by blast
qed

lemma irq_sound:
  assumes "kernel_sound st" "(r, s) \<in> fst (check_active_irq st)"
  shows "kernel_sound s \<and> ct_running s = ct_running st \<and> ct_idle s = ct_idle st"
proof -
  have "only_machine st s" by (rule use_valid[OF assms(2) irq_only_machine]) (rule only_machine_refl)
  moreover have "check_active_irq \<lbrace>invs :: det_state \<Rightarrow> bool\<rbrace>"
    unfolding check_active_irq_def by (wpsimp wp: getActiveIRQ_wp)
  from use_valid[OF assms(2) this] have "invs s" using assms(1) by (simp add: kernel_sound_def)
  ultimately show ?thesis using machine_sound[OF assms(1)] by blast
qed

lemma saved_sound:
  assumes "kernel_sound st" and step: "(r, s) \<in> fst (save_registers tc (cur_thread st) st)"
  shows "kernel_sound s \<and> ct_running s = ct_running st \<and> cur_thread s = cur_thread st"
proof -
  note st = assms(1)[unfolded kernel_sound_def]
  obtain tcb where s: "kheap st (cur_thread st) = Some (TCB tcb)"
      "s = st\<lparr>kheap := (kheap st)(cur_thread st \<mapsto> TCB (tcb\<lparr>tcb_arch := arch_tcb_context_set tc (tcb_arch tcb)\<rparr>))\<rparr>"
    using registers_saved[OF step] by blast
  have ct: "ct_running s = ct_running st" "ct_idle s = ct_idle st" "cur_thread s = cur_thread st"
    using s by (auto simp: ct_in_state_def pred_tcb_at_def obj_at_def)
  have "invs s" by (rule use_valid[OF step thread_set_invs_trivial]) (use st in \<open>auto simp: ran_tcb_cap_cases\<close>)
  moreover have "valid_sched s" by (rule use_valid[OF step thread_set_not_state_valid_sched]) (use st in auto)
  moreover have "valid_list s" "schact_is_rct s" using st by (simp_all add: s(2) schact_is_rct_def)
  moreover have "valid_cur_hyp s" by (rule use_valid[OF step save_registers_vcpu]) (use st in blast)
  ultimately show ?thesis using st ct unfolding kernel_sound_def by simp
qed

lemma any_step_sound:
  assumes "(g, g') \<in> any_step" "sound g"
  shows "sound g'"
proof -
  obtain tc s m e tc' s' m' e' where g: "g = ((tc, s), m, e)" "g' = ((tc', s'), m', e')" by (metis prod.exhaust)
  obtain uop where step: "(((tc, s), m, e), ((tc', s'), m', e')) \<in> Step (ADT_A uop) ()"
    using assms(1) unfolding any_step_def g by blast
  have ok: "kernel_sound s" and mode: "fits_mode s m e" using assms(2) unfolding sound_def g by simp_all
  have "kernel_sound s' \<and> fits_mode s' m' e'"
  proof (cases m)
    case KernelMode
    then obtain ev where ev: "e = Some ev" "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s" using mode by auto
    with KernelMode step have k: "(tc', s') \<in> fst (kernel_entry ev tc s)" "e' = None"
        "m' = (if ct_running s' then UserMode else IdleMode)"
      by (auto simp: ADT_A_def global_automaton_def kernel_call_A_def)
    from entry_split[OF k(1)] obtain r s1 r1 where s1: "(r1, s1) \<in> fst (save_registers tc (cur_thread s) s)"
        "(r, s') \<in> fst (call_kernel ev s1)" by blast
    have "kernel_sound s'" unfolding kernel_sound_def
      by (rule use_valid[OF s1(2) entry_keeps_kernel_invariants])
         (use saved_sound[OF ok s1(1)] ev(2) in \<open>auto simp: kernel_sound_def\<close>)
    then show ?thesis using k(2,3) by (auto simp: kernel_sound_def)
  next
    case UserMode
    then have run: "ct_running s" "e = None" using mode by auto
    with UserMode step consider
        r where "(r, s') \<in> fst (do_user_op uop tc s)" "m' = UserMode \<and> e' = None \<or> m' = KernelMode \<and> (\<exists>ev. e' = Some ev)"
      | r where "(r, s') \<in> fst (check_active_irq s)" "m' = KernelMode \<and> e' = Some event.Interrupt"
      by (auto simp: ADT_A_def global_automaton_def do_user_op_A_def monad_to_transition_def check_active_irq_A_def)
    then show ?thesis using program_sound[OF ok run(1)] irq_sound[OF ok] by cases auto
  next
    case IdleMode
    then have "ct_idle s" "e = None" using mode by auto
    with IdleMode step obtain r where "(r, s') \<in> fst (check_active_irq s)"
        "m' = IdleMode \<and> e' = None \<or> m' = KernelMode \<and> e' = Some event.Interrupt"
      by (auto simp: ADT_A_def global_automaton_def check_active_irq_A_def)
    then show ?thesis using irq_sound[OF ok] \<open>ct_idle s\<close> by auto
  qed
  then show ?thesis by (simp add: sound_def g)
qed

theorem kernel_invariants_from_boot:
  assumes "(g, g') \<in> any_step\<^sup>*" "sound g"
  shows "sound g'"
  using assms by (induction rule: rtrancl_induct) (blast intro: any_step_sound)+

section \<open>No virtual processor is active while the monitor runs\<close>

text \<open>
  \<open>own_mappings\<close> says that the monitor's thread has no virtual processor. The kernel keeps the
  active virtual processor in step with the running thread, so none is active when the monitor enters
  the kernel.
\<close>

lemma own_thread_no_vcpu:
  assumes "kernel_sound s" "own_mappings aag me s" "ct_running s \<longrightarrow> pasObjectAbs aag (cur_thread s) = me"
  shows "no_vcpu_active (arch_state s)"
proof (cases "ct_running s")
  case False
  then show ?thesis using assms(1) by (intro idle_no_vcpu) (auto simp: kernel_sound_def)
next
  case True
  then obtain tcb where tcb: "kheap s (cur_thread s) = Some (TCB tcb)"
    by (auto simp: ct_in_state_def pred_tcb_at_def obj_at_def)
  then have none: "no_vcpu tcb" using assms(2,3) True unfolding own_mappings_def by fastforce
  have "in_cur_domain (cur_thread s) s \<or> cur_thread s = idle_thread s"
    using assms(1) unfolding kernel_sound_def valid_sched_def ct_in_cur_domain_def schact_is_rct_def by auto
  then have "AARCH64.active_cur_vcpu_of s = None"
    using assms(1) tcb none
    unfolding kernel_sound_def AARCH64.valid_cur_hyp_def AARCH64.valid_cur_vcpu_def no_vcpu_def
    by (auto simp: pred_tcb_at_def obj_at_def AARCH64.arch_tcb_to_iarch_tcb_def)
  then show ?thesis unfolding no_vcpu_active_def AARCH64.active_cur_vcpu_of_def by (auto split: option.splits)
qed

text \<open>A thread is in no message buffer, because the kernel's objects do not overlap.\<close>

context Arch begin

lemma thread_in_no_buffer:
  assumes "invs s" "tcb_at t s"
  shows "t \<notin> auth_ipc_buffers s t'"
proof
  assume "t \<in> auth_ipc_buffers s t'"
  then obtain tcb where tcb: "kheap s t' = Some (TCB tcb)" and t: "t \<in> message_buffer tcb"
    unfolding buffer_of_thread get_tcb_def by (auto split: option.splits kernel_object.splits)
  then obtain q R sz m where c: "tcb_ipcframe tcb = ArchObjectCap (FrameCap q R sz False m)"
      and p: "t \<in> ptr_range (q + (tcb_ipc_buffer tcb && mask (pageBitsForSize sz))) msg_align_bits"
    unfolding message_buffer_def buffer_in_def by (auto split: cap.splits arch_cap.splits bool.splits if_splits)
  have objs: "valid_objs s" "pspace_aligned s" "pspace_distinct s" using assms(1) by auto
  have valid: "valid_tcb t' tcb s" using valid_tcb_objs[OF objs(1)] tcb by (simp add: get_tcb_def)
  have cap: "s \<turnstile> ArchObjectCap (FrameCap q R sz False m)" and buf: "is_aligned (tcb_ipc_buffer tcb) msg_align_bits"
    using valid c by (auto simp: valid_tcb_def ran_tcb_cap_cases valid_ipc_buffer_cap_def)
  have frame: "typ_at (AArch (AUserData sz)) q s" "is_aligned q (pageBitsForSize sz)"
    using cap by (auto simp: valid_cap_def cap_aligned_def)
  have small: "tcb_ipc_buffer tcb && mask (pageBitsForSize sz) < 2 ^ pageBitsForSize sz"
    by (rule and_mask_less') (cases sz; simp add: pageBitsForSize_def bit_simps word_bits_def)
  have "ptr_range (q + (tcb_ipc_buffer tcb && mask (pageBitsForSize sz))) msg_align_bits \<subseteq> ptr_range q (pageBitsForSize sz)"
    by (rule ptr_range_subset[OF frame(2)])
       (use buf small in \<open>auto intro!: is_aligned_andI1 simp: msg_align_bits' pageBitsForSize_def pt_bits_left_def pageBits_def ptTranslationBits_def bit_simps split: vmpage_size.splits\<close>)
  then have inside: "t \<in> ptr_range q (pageBitsForSize sz)" using p by blast
  obtain ko tko where ko: "kheap s q = Some ko" "a_type ko = AArch (AUserData sz)" and tko: "kheap s t = Some (TCB tko)"
    using frame(1) assms(2) by (auto simp: obj_at_def is_tcb split: kernel_object.splits)
  have size: "obj_bits ko = pageBitsForSize sz" using ko(2)
    by (auto simp: a_type_def split: kernel_object.splits arch_kernel_obj.splits if_split_asm)
  have "q \<noteq> t" using ko tko by auto
  with objs(3)[unfolded pspace_distinct_def, rule_format, of q ko t "TCB tko"] ko(1) tko
  have "obj_range q ko \<inter> obj_range t (TCB tko) = {}" unfolding obj_range_def by (simp add: add_diff_eq add_ac)
  moreover have "t \<in> obj_range q ko" using inside size unfolding obj_range_def ptr_range_def by simp
  moreover have "is_aligned t (obj_bits (TCB tko))" by (rule pspace_alignedD[OF tko objs(2)])
  from is_aligned_no_overflow[OF this] have "t \<in> obj_range t (TCB tko)"
    unfolding obj_range_def by (simp only: atLeastAtMost_iff order_refl simp_thms)
  ultimately show False by blast
qed

end

text \<open>
  \<open>request_step\<close> is \<open>planned_step\<close> without the assumption about virtual processors. \<open>asked\<close> says what
  an entry into the kernel looks like. It may be \<open>planned_entry\<close> or \<open>library_entry\<close>.
\<close>

definition planned_entry :: "(cptr \<Rightarrow> slot_use) \<Rightarrow> event \<Rightarrow> det_state \<Rightarrow> bool" where
  "planned_entry use ev s \<longleftrightarrow> ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s)"

definition library_entry :: "(cptr \<Rightarrow> slot_use) \<Rightarrow> machine_word \<Rightarrow> event \<Rightarrow> det_state \<Rightarrow> bool" where
  "library_entry use ubuf ev s \<longleftrightarrow> ev = event.Interrupt
     \<or> (\<exists>c entry. listed use c \<and> passes_on c ubuf entry \<and> delivered entry ubuf ev s)"

lemma library_entry_planned: "library_entry use ubuf ev s \<Longrightarrow> planned_entry use ev s"
  unfolding library_entry_def planned_entry_def using passed_on_call_carries by blast

definition request_step :: "(event \<Rightarrow> det_state \<Rightarrow> bool) \<Rightarrow> obj_ref \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "request_step asked mt = {(((tc, s), m, e), g'). (\<exists>uop. (((tc, s), m, e), g') \<in> Step (ADT_A uop) ())
     \<and> (ct_running s \<longrightarrow> cur_thread s = mt)
     \<and> (\<forall>ev r s1. m = KernelMode \<and> e = Some ev \<and> (r, s1) \<in> fst (save_registers tc (cur_thread s) s) \<longrightarrow> asked ev s1)}"

lemma may_run_sound: "may_run aag U s \<Longrightarrow> kernel_sound s"
  unfolding may_run_def kernel_sound_def by blast

lemma request_step_home:
  assumes step: "(g, g') \<in> request_step asked mt" and asked: "\<And>ev s. asked ev s \<Longrightarrow> planned_entry use ev s"
    and go: "may_go_on aag U g" and plan: "on_plan aag U use cn bits mt (snd (fst g))" and some: "U \<noteq> {}"
    and home: "own_mappings aag (pasObjectAbs aag mt) (snd (fst g))"
  shows "(g, g') \<in> planned_step aag use mt" and "own_mappings aag (pasObjectAbs aag mt) (snd (fst g'))"
proof -
  let ?me = "pasObjectAbs aag mt"
  obtain tc s k e tc' s' k' e' where g: "g = ((tc, s), k, e)" "g' = ((tc', s'), k', e')" by (metis prod.exhaust)
  obtain u where u: "u \<in> U" using some by blast
  have ok: "may_run aag U s" and plan': "on_plan aag U use cn bits mt s" and h: "own_mappings aag ?me s"
    using go plan home g by simp_all
  obtain uop where uop: "(((tc, s), k, e), ((tc', s'), k', e')) \<in> Step (ADT_A uop) ()"
    and mt: "ct_running s \<longrightarrow> cur_thread s = mt"
    and entry: "\<And>ev r s1. k = KernelMode \<Longrightarrow> e = Some ev \<Longrightarrow> (r, s1) \<in> fst (save_registers tc (cur_thread s) s) \<Longrightarrow> planned_entry use ev s1"
    using step asked unfolding request_step_def g by auto
  have now: "may_run aag U s1 \<and> own_mappings aag ?me s1 \<and> no_vcpu_active (arch_state s1)
      \<and> (ct_running s1 \<longrightarrow> cur_thread s1 = mt)" if r: "(r, s1) \<in> fst (save_registers tc (cur_thread s) s)" for r s1
  proof -
    note saved = saved_may_run[OF ok u r] and h1 = saved_home[OF r h]
    have "no_vcpu_active (arch_state s1)"
      by (rule own_thread_no_vcpu[OF may_run_sound h1]) (use saved mt in auto)
    then show ?thesis using saved h1 mt by simp
  qed
  have step': "\<exists>uop. (((tc, s), k, e), ((tc', s'), k', e')) \<in> Step (ADT_A uop) ()" using uop by blast
  have call: "no_vcpu_active (arch_state s1) \<and> (ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1))"
    if "k = KernelMode \<and> e = Some ev \<and> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)" for ev r s1
    using now[OF that[THEN conjunct2, THEN conjunct2]] entry[of ev r s1] that unfolding planned_entry_def by simp
  show "(g, g') \<in> planned_step aag use mt"
    unfolding planned_step_def g mem_Collect_eq prod.case
    by (rule conjI, rule step', rule conjI, rule mt, intro allI impI, erule call)
  have "own_mappings aag ?me s'"
    using uop go[unfolded g(1)]
  proof (cases rule: step_shape)
    case (enter ev r1 s1 r)
    note n = now[OF enter(4)] and p1 = saved_on_plan[OF plan' ok u enter(4)]
    have run: "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s1" using enter(3) saved_may_run[OF ok u enter(4)] by simp
    have "tcb_at mt s1" "invs s1" using p1 n unfolding on_plan_def may_run_def by blast+
    then have "calm aag ?me mt (underlying_memory (machine_state s1) mt) s1"
      using Arch.thread_in_no_buffer n unfolding calm_parts by blast
    from monitor_entry_calm[OF u conjunct1[OF n] p1 enter(5) run _ _ _ this] n
      entry[OF enter(1,2,4), unfolded planned_entry_def]
    show ?thesis unfolding calm_parts by blast
  next
    case machine
    with h show ?thesis by (simp add: machine_home)
  qed
  then show "own_mappings aag ?me (snd (fst g'))" by (simp add: g)
qed

text \<open>
  So the assumption can go from every theorem about runs of \<open>planned_step\<close>, such as
  \<open>planned_run_memory_unchanged\<close>. What is left is that the monitor's thread has no virtual processor
  at the start.
\<close>

theorem request_run_is_planned:
  assumes run: "(g, g') \<in> (untrusted_step aag R \<union> request_step asked mt)\<^sup>*" and R: "R \<subseteq> U"
    and asked: "\<And>ev s. asked ev s \<Longrightarrow> planned_entry use ev s"
    and start: "may_go_on aag U g" "on_plan aag U use cn bits mt (snd (fst g))" "U \<noteq> {}"
      "own_mappings aag (pasObjectAbs aag mt) (snd (fst g))"
  shows "(g, g') \<in> (untrusted_step aag R \<union> planned_step aag use mt)\<^sup>*
    \<and> may_go_on aag U g' \<and> on_plan aag U use cn bits mt (snd (fst g')) \<and> own_mappings aag (pasObjectAbs aag mt) (snd (fst g'))"
  using run
proof (induction rule: rtrancl_induct)
  case base
  show ?case using start by blast
next
  case (step g1 g2)
  then have path: "(g, g1) \<in> (untrusted_step aag R \<union> planned_step aag use mt)\<^sup>*" and go: "may_go_on aag U g1"
    and plan: "on_plan aag U use cn bits mt (snd (fst g1))" and home: "own_mappings aag (pasObjectAbs aag mt) (snd (fst g1))" by blast+
  have me: "pasObjectAbs aag mt \<notin> R" using start(2) R unfolding on_plan_def by blast
  have "(g1, g2) \<in> untrusted_step aag R \<union> planned_step aag use mt \<and> own_mappings aag (pasObjectAbs aag mt) (snd (fst g2))"
    using step.hyps(2)
  proof
    assume s: "(g1, g2) \<in> untrusted_step aag R"
    from s untrusted_step_home[OF s fewer_may_go_on[OF go R] me home] show ?thesis by blast
  next
    assume s: "(g1, g2) \<in> request_step asked mt"
    from request_step_home[OF s asked go plan start(3) home] show ?thesis by blast
  qed
  moreover from this have "(g1, g2) \<in> (untrusted_step aag U \<union> planned_step aag use mt)\<^sup>*" using fewer_step[OF R, of aag] by blast
  from planned_run_keeps_plan[OF this go plan start(3)] have "may_go_on aag U g2 \<and> on_plan aag U use cn bits mt (snd (fst g2))" .
  ultimately show ?case using path by (blast intro: rtrancl_into_rtrancl)
qed

section \<open>The rest of the state is as described\<close>

text \<open>
  \<open>as_described\<close> is about the monitor's CNode and those of the domains. The rest of what the
  description says is below.

  \<^item> The untrusted parties are the domains, and nobody else. l4v's policy names one party as the
    subject, and any of them will do.
  \<^item> A domain's thread has one of the domain's CNodes and its page tables, and can answer nobody.
  \<^item> No other slot, such as one of the loader's, holds an endpoint capability with the grant right. No
    slot lets its holder answer a call or change scheduling domains. The loader's end
    (\<open>capdl_finish.c\<close>) empties its own slots.
  \<^item> No thread waits with the right to pass capabilities on.
  \<^item> An endpoint or a notification belongs to none of the parties that have a thread.
  \<^item> The page tables of a domain lead only to its own (\<open>own_tables\<close>), and an interrupt that a domain
    handles is its own.
\<close>

context Arch begin

fun thread_may_hold :: "'a PAS \<Rightarrow> layout \<Rightarrow> (thing \<Rightarrow> obj_ref) \<Rightarrow> nat \<Rightarrow> cap \<Rightarrow> bool" where
  "thread_may_hold aag l place_of d NullCap = True"
| "thread_may_hold aag l place_of d (CNodeCap p _ _) = (\<exists>k < length (cnodes l). owner (cnodes l ! k) = d \<and> p = place_of (CNode_number k))"
| "thread_may_hold aag l place_of d (ReplyCap t m _) = (t = place_of (Thread_of d) \<and> m)"
| "thread_may_hold aag l place_of d (ArchObjectCap (FrameCap _ _ _ _ m)) =
     (\<forall>(asid, _) \<in> set_option m. pasASIDAbs aag asid = pasObjectAbs aag (place_of (Thread_of d)))"
| "thread_may_hold aag l place_of d (ArchObjectCap (PageTableCap p _ m)) =
     (pasObjectAbs aag p = pasObjectAbs aag (place_of (Thread_of d))
      \<and> (\<forall>(asid, _) \<in> set_option m. pasASIDAbs aag asid = pasObjectAbs aag (place_of (Thread_of d))))"
| "thread_may_hold aag l place_of d _ = False"

fun passes_nothing :: "cap \<Rightarrow> bool" where
  "passes_nothing (EndpointCap _ _ R) = (AllowGrant \<notin> R)"
| "passes_nothing _ = True"

definition rest_as_described :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> layout \<Rightarrow> (thing \<Rightarrow> obj_ref) \<Rightarrow> det_state \<Rightarrow> bool" where
  "rest_as_described aag U l place_of s \<longleftrightarrow>
     (let party = \<lambda>x. pasObjectAbs aag (place_of x); listed = place_of ` insert Its_CNode (CNode_number ` {..<length (cnodes l)}) in
       U = (\<lambda>d. party (Thread_of d)) ` {..<domains l} \<and> pasSubject aag \<in> U
     \<and> (\<forall>d < domains l. \<forall>i c. caps_of_state s (place_of (Thread_of d), i) = Some c \<longrightarrow> thread_may_hold aag l place_of d c)
     \<and> (\<forall>p i c. caps_of_state s (p, i) = Some c \<and> p \<notin> listed \<longrightarrow> passes_nothing c)
     \<and> (\<forall>slot. caps_of_state s slot \<noteq> Some DomainCap \<and> (\<forall>t R. caps_of_state s slot \<noteq> Some (ReplyCap t False R)))
     \<and> (\<forall>t tcb. kheap s t = Some (TCB tcb) \<longrightarrow> \<not> waits_with_grant (tcb_state tcb))
     \<and> (\<forall>p. ep_at p s \<or> ntfn_at p s \<longrightarrow> pasObjectAbs aag p \<notin> U \<and> (\<forall>t. tcb_at t s \<longrightarrow> pasObjectAbs aag t \<noteq> pasObjectAbs aag p))
     \<and> (\<forall>u \<in> U. own_tables (running aag u) s)
     \<and> (\<forall>k < length (cnodes l). \<forall>i irq. caps_of_state s (place_of (CNode_number k), i) = Some (IRQHandlerCap irq)
          \<longrightarrow> pasIRQAbs aag irq = party (CNode_number k)))"

text \<open>Choices about the policy itself. Every party may run in every scheduling domain, since the
  image uses one, and an interrupt belongs to the party of its slot.\<close>

definition policy_fits :: "'a PAS \<Rightarrow> det_state \<Rightarrow> bool" where
  "policy_fits aag s \<longleftrightarrow> irq_map_wellformed aag s \<and> (\<forall>d. pasDomainAbs aag d = UNIV)
     \<and> pasMayActivate aag \<and> pasMayEditReadyQueues aag \<and> pasMaySendIrqs aag"

lemma right_of_grant: "AllowGrant \<in> right_of ` A \<longleftrightarrow> access.Grant \<in> A"
proof -
  have "right_of a = AllowGrant \<longleftrightarrow> a = access.Grant" for a by (cases a) simp_all
  then show ?thesis unfolding image_iff by metis
qed

lemma described_cap:
  assumes "slots_as_described l place_of cn bits held s" "bits < 64" "caps_of_state s (cn, i) = Some c"
  shows "c = NullCap \<or> (\<exists>p h. (p, h) \<in> set held \<and> is_cap l place_of h c)"
proof -
  have "length i = bits" using assms(1,3) unfolding slots_as_described_def by blast
  then obtain p where p: "p < 2 ^ bits" "i = place bits p" using place_onto assms(2) by blast
  from described_slot[OF assms(1) p(1)] show ?thesis
    using assms(3) unfolding p(2) by (cases "map_of held (unat p)") (auto dest: map_of_SomeD)
qed

lemma described_passes_nothing: "is_cap l place_of h c \<Longrightarrow> lacks_grant h \<Longrightarrow> passes_nothing c"
  by (cases h rule: lacks_grant.cases) (auto simp: right_of_grant own_cspace_def)

lemma held_lacks_grant: "domain_may_hold l d h \<Longrightarrow> lacks_grant h"
  by (cases h rule: lacks_grant.cases) auto

theorem described_set_apart:
  assumes layout: "layout_fits l plan" "layout_apart l" and s: "as_described aag U l place_of loader s"
    and rest: "rest_as_described aag U l place_of s"
  shows "no_grant s" "channels_apart aag s" "\<And>u. u \<in> U \<Longrightarrow> set_apart (running aag u) s"
proof -
  let ?abs = "pasObjectAbs aag" and ?cn = "place_of Its_CNode" and ?node = "\<lambda>k. place_of (CNode_number k)"
  let ?party = "\<lambda>d. ?abs (place_of (Thread_of d))"
  note r = rest[unfolded rest_as_described_def Let_def]
  have own: "slots_as_described l place_of ?cn (monitor_bits l) (monitor_holds l) s"
    and nodes: "\<And>k. k < length (cnodes l) \<Longrightarrow> slots_as_described l place_of (?node k) (size_bits (cnodes l ! k)) (holds (cnodes l ! k)) s"
    and parties: "parties_as_described aag U l place_of s"
    and loader: "?abs loader \<notin> U" "\<And>slot parent. cdt s slot = Some parent \<Longrightarrow> fst parent = loader"
    using s unfolding as_described_def derived_from_loader_def by blast+
  have bits: "monitor_bits l < 64" "\<And>k. k < length (cnodes l) \<Longrightarrow> size_bits (cnodes l ! k) < 64"
    using layout(1) nth_mem unfolding layout_fits_def by blast+
  have node: "\<And>k p h. k < length (cnodes l) \<Longrightarrow> (p, h) \<in> set (holds (cnodes l ! k)) \<Longrightarrow> domain_may_hold l (owner (cnodes l ! k)) h"
    and monitor: "\<And>p h. (p, h) \<in> set (monitor_holds l) \<Longrightarrow> lacks_grant h"
    using layout(2) nth_mem unfolding layout_apart_def by fast+
  have clean: "passes_nothing c" if c: "caps_of_state s (p, i) = Some c" for p i c
  proof (cases "p = ?cn \<or> (\<exists>k < length (cnodes l). p = ?node k)")
    case True
    then show ?thesis
    proof
      assume "p = ?cn"
      from described_cap[OF own bits(1) c[unfolded this]] show ?thesis using monitor described_passes_nothing by auto
    next
      assume "\<exists>k < length (cnodes l). p = ?node k"
      then obtain k where k: "k < length (cnodes l)" "p = ?node k" by blast
      from described_cap[OF nodes[OF k(1)] bits(2)[OF k(1)] c[unfolded k(2)]] show ?thesis
        by (elim disjE exE conjE, simp, blast intro: described_passes_nothing held_lacks_grant node[OF k(1)])
    qed
  next
    case False
    then have "p \<notin> place_of ` insert Its_CNode (CNode_number ` {..<length (cnodes l)})" by auto
    then show ?thesis using r c by blast
  qed
  have "AllowGrant \<notin> R" if "caps_of_state s slot = Some (EndpointCap ep b R)" for slot ep b R
    using clean[of "fst slot" "snd slot" "EndpointCap ep b R"] that by simp
  then show grants: "no_grant s" unfolding no_grant_def using r by blast
  have channels: "?abs p \<notin> U \<and> (\<forall>t. tcb_at t s \<longrightarrow> ?abs t \<noteq> ?abs p)" if "ep_at p s \<or> ntfn_at p s" for p
    using r that by blast
  have threads: "tcb_at t s" if "kheap s t = Some (TCB tcb)" for t tcb using that by (simp add: obj_at_def is_tcb)
  have apart: "channels_apart aag' s" if "pasObjectAbs aag' = ?abs" "pasSubject aag' \<in> U" for aag' :: "'a PAS"
    unfolding channels_apart_def that(1)
  proof (intro allI impI conjI)
    fix p t tcb assume p: "ep_at p s \<or> ntfn_at p s"
    show "\<not> ?abs p = pasSubject aag'" using channels[OF p] that(2) by metis
    show "?abs t \<noteq> ?abs p" if "kheap s t = Some (TCB tcb)" using channels[OF p] threads[OF that] by blast
  qed
  have "pasSubject aag \<in> U" using r by blast
  then show "channels_apart aag s" by (rule apart[OF refl])
  fix u assume u: "u \<in> U"
  then obtain d where d: "d < domains l" "u = ?party d" using r by blast
  have "own_cap (running aag u) c" if c: "caps_of_state s (p, i) = Some c" "?abs p = u" for p i c
  proof (cases "tcb_at p s")
    case True
    then have "p = place_of (Thread_of d)" using parties d c(2) unfolding parties_as_described_def Let_def by blast
    then have "thread_may_hold aag l place_of d c" using r c(1) d(1) by blast
    then show ?thesis using parties d
      by (cases "(aag, l, place_of, d, c)" rule: thread_may_hold.cases)
         (auto simp: parties_as_described_def Let_def split_beta)
  next
    case False
    then obtain k where k: "k < length (cnodes l)" "owner (cnodes l ! k) = d" "p = ?node k"
      using parties d c unfolding parties_as_described_def Let_def by blast
    have irq: "pasIRQAbs aag irq = u" if "c = IRQHandlerCap irq" for irq
      using r k(1) c that unfolding k(3) by blast
    have mine: "?abs (?node j) = u" if "j < length (cnodes l)" "owner (cnodes l ! j) = d" for j
      using parties that d unfolding parties_as_described_def Let_def by blast
    from described_cap[OF nodes[OF k(1)] bits(2)[OF k(1)] c(1)[unfolded k(3)]] show ?thesis
    proof (elim disjE exE conjE)
      fix q h assume h: "(q, h) \<in> set (holds (cnodes l ! k))" "is_cap l place_of h c"
      from node[OF k(1) h(1)] show ?thesis using h(2) irq mine k(2)
        by (cases "(l, d, h)" rule: domain_may_hold.cases) auto
    qed simp
  qed
  then have caps: "own_caps (running aag u) s" unfolding own_caps_def by (simp, blast)
  have derived: "own_derived (running aag u) s"
    unfolding own_derived_def using loader u by fastforce
  have "channels_apart (running aag u) s" by (rule apart) (simp_all add: running_def u)
  then show "set_apart (running aag u) s"
    using grants caps derived r u unfolding set_apart_def by blast
qed

theorem described_may_run:
  assumes layout: "layout_fits l plan" "layout_apart l" and s: "as_described aag U l place_of loader s"
    and rest: "rest_as_described aag U l place_of s" and policy: "policy_fits aag s" and kernel: "kernel_sound s"
  shows "may_run aag U s"
proof -
  have inv: "invs s" using kernel by (simp add: kernel_sound_def)
  have rules: "state_keeps_rules (running aag u) s" if "u \<in> U" for u
    by (rule set_apart_keeps_rules[OF inv described_set_apart(3)[OF layout s rest that]])
  have "\<forall>slot. caps_of_state s slot \<noteq> Some DomainCap" using rest unfolding rest_as_described_def Let_def by blast
  then have "domain_sep_inv True s s" unfolding domain_sep_inv_def by (auto simp: cte_wp_at_caps_of_state)
  then show ?thesis using kernel rules policy
    unfolding may_run_def kernel_sound_def policy_fits_def by (auto simp: tcb_domain_map_wellformed_aux_def)
qed

end

section \<open>The image that runs an agent, from boot\<close>

text \<open>
  The main result. The kernel starts its first thread in \<open>g0\<close>, and start-up takes the machine to
  \<open>g\<close>, by any steps at all. If the state in \<open>g\<close> is as the image's description says, then from
  there on the rules of the integrity theorem hold and the monitor's slots fit the plan, over any run
  in which the domains and the monitor take turns.

  About the kernel this assumes what l4v does: its invariants hold when it starts its first thread.
  About the monitor it assumes that each of its calls is on the list and went through seL4's
  library. \<open>proofs/calls/\<close> proves that from the C code.
\<close>

abbreviation "state_of g \<equiv> snd (fst g)"

definition agent_started :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> (thing \<Rightarrow> obj_ref) \<Rightarrow> obj_ref \<Rightarrow> det_state \<Rightarrow> bool" where
  "agent_started aag U place_of loader s \<longleftrightarrow> as_described aag U agent_layout place_of loader s
     \<and> Arch.rest_as_described aag U agent_layout place_of s
     \<and> own_mappings aag (pasObjectAbs aag (place_of The_Monitor)) s \<and> Arch.policy_fits aag s"

theorem agent_image_from_boot:
  assumes boot: "sound g0" "(g0, g) \<in> any_step\<^sup>*" and start: "agent_started aag U place_of loader (state_of g)"
    and run: "(g, g') \<in> (untrusted_step aag U \<union> request_step (library_entry (plan_of agent_plan) ubuf) (place_of The_Monitor))\<^sup>*"
  shows "may_go_on aag U g'"
    and "on_plan aag U (plan_of agent_plan) (place_of Its_CNode) 10 (place_of The_Monitor) (state_of g')"
    and "(g, g') \<in> (untrusted_step aag U \<union> planned_step aag (plan_of agent_plan) (place_of The_Monitor))\<^sup>*"
proof -
  note s = start[unfolded agent_started_def]
  have sound: "kernel_sound (state_of g)" "fits_mode (state_of g) (fst (snd g)) (snd (snd g))"
    using kernel_invariants_from_boot[OF boot(2,1)] unfolding sound_def by blast+
  have may: "may_run aag U (state_of g)"
    by (rule Arch.described_may_run[OF agent_layout_fits agent_layout_apart]) (use s sound in blast)+
  have go: "may_go_on aag U g"
    using may sound(2) by (cases g; cases "fst g"; cases "fst (snd g)") (auto split: mode.splits)
  have inv: "invs (state_of g)" using sound(1) by (simp add: kernel_sound_def)
  note apart = Arch.described_set_apart[OF agent_layout_fits agent_layout_apart, of aag U place_of loader "state_of g"]
  have plan: "on_plan aag U (plan_of agent_plan) (place_of Its_CNode) 10 (place_of The_Monitor) (state_of g)"
    by (rule agent_start_on_plan) (use s inv apart(1,2) in blast)+
  have some: "U \<noteq> {}" using s unfolding Arch.rest_as_described_def Let_def by blast
  have all: "(g, g') \<in> (untrusted_step aag U \<union> planned_step aag (plan_of agent_plan) (place_of The_Monitor))\<^sup>*
    \<and> may_go_on aag U g' \<and> on_plan aag U (plan_of agent_plan) (place_of Its_CNode) 10 (place_of The_Monitor) (state_of g')
    \<and> own_mappings aag (pasObjectAbs aag (place_of The_Monitor)) (state_of g')"
  proof (rule request_run_is_planned[OF run order_refl _ go plan some])
    show "planned_entry (plan_of agent_plan) ev s" if "library_entry (plan_of agent_plan) ubuf ev s" for ev s
      using that by (rule library_entry_planned)
    show "own_mappings aag (pasObjectAbs aag (place_of The_Monitor)) (state_of g)" using s by blast
  qed
  show "may_go_on aag U g'" "on_plan aag U (plan_of agent_plan) (place_of Its_CNode) 10 (place_of The_Monitor) (state_of g')"
      "(g, g') \<in> (untrusted_step aag U \<union> planned_step aag (plan_of agent_plan) (place_of The_Monitor))\<^sup>*"
    using all by blast+
qed

section \<open>The conditions can hold\<close>

text \<open>\<open>agent_at_work\<close> meets them for its own, smaller description. So the parts of a description do
  not contradict each other or the kernel's invariants.\<close>

lemma example_layout_apart: "layout_apart example_layout"
  by code_simp

context Arch begin

theorem from_boot_witness:
  "sound ((tc, agent_at_work), UserMode, None)
   \<and> as_described example {Agent} example_layout example_place start_cnode agent_at_work
   \<and> rest_as_described example {Agent} example_layout example_place agent_at_work
   \<and> own_mappings example (pasObjectAbs example (example_place The_Monitor)) agent_at_work
   \<and> policy_fits example agent_at_work"
proof (intro conjI)
  note may = may_run_witness[unfolded may_run_def]
  show "sound ((tc, agent_at_work), UserMode, None)"
    using may agent_running by (simp add: sound_def kernel_sound_def)
  show "as_described example {Agent} example_layout example_place start_cnode agent_at_work" by (rule as_described_witness)
  show "own_mappings example (pasObjectAbs example (example_place The_Monitor)) agent_at_work" using example_home by simp
  show "policy_fits example agent_at_work" using may by (simp add: policy_fits_def)
  note apart = agent_at_work_set_apart[unfolded set_apart_def]
  have thread: "thread_may_hold example example_layout example_place 0 c"
    if "caps_of_state agent_at_work (agent_thread, i) = Some c" for i c
    using that by (auto simp: other_caps thread_caps agent_tcb_def default_tcb_def example_layout_def root_cap_def tcb_cnode_map_def
        split: if_split_asm option.splits)
  have caps: "passes_nothing c \<and> c \<noteq> DomainCap \<and> (\<forall>t R. c \<noteq> ReplyCap t False R)"
    if "caps_of_state agent_at_work (p, i) = Some c" for p i c
    using that by (auto dest!: every_cap simp: cap_defs buffer_cap_def tool_page_cap_def)
  have none: "caps_of_state agent_at_work slot \<noteq> Some DomainCap" "caps_of_state agent_at_work slot \<noteq> Some (ReplyCap t False R)"
    "caps_of_state agent_at_work slot \<noteq> Some (IRQHandlerCap irq)" for slot t R irq
    using caps[of "fst slot" "snd slot"] every_cap[of slot]
    by (auto simp: cap_defs buffer_cap_def tool_page_cap_def)
  have things: "belongs_to p \<noteq> Agent \<and> (\<forall>t. tcb_at t agent_at_work \<longrightarrow> belongs_to t \<noteq> belongs_to p)"
    if "ep_at p agent_at_work \<or> ntfn_at p agent_at_work" for p
    using apart that unfolding channels_apart_def by (auto simp: obj_at_def is_tcb)
  show "rest_as_described example {Agent} example_layout example_place agent_at_work"
    unfolding rest_as_described_def Let_def
    apply (intro conjI)
            apply (simp add: example_layout_def lessThan_Suc)
          apply simp
         apply (use thread in \<open>simp add: example_layout_def\<close>)
        apply (use caps in blast)
       apply (use none in blast)
      apply (use apart in \<open>auto simp: no_grant_def\<close>)[1]
     apply (use things in simp)
    apply (use apart in simp)
   apply (use none in blast)
   done
qed

end

end
