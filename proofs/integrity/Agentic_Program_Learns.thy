(*
 * What a program finds on seL4: what its own step depends on, and every way in which a step of the untrusted parties can change its registers.
 *)

theory Agentic_Program_Learns
  imports Agentic_Kernel_Tells
begin

section \<open>The program's own step\<close>

lemma program_step:
  "((ev, tc'), s') \<in> fst (do_user_op uop tc s) \<longleftrightarrow>
     (\<exists>um ds. (ev, tc', um, ds) \<in> fst (uop (cur_thread s)
        (restrict_map (AARCH64.ptable_lift (cur_thread s) s) {pa. AARCH64.ptable_rights (cur_thread s) s pa \<noteq> {}})
        (AARCH64.ptable_rights (cur_thread s) s)
        (tc, (user_mem s \<circ> ptrFromPAddr) |` reads_from (cur_thread s) s,
         (device_state (machine_state s) \<circ> ptrFromPAddr) |` reads_from (cur_thread s) s))
      \<and> s' = s\<lparr>machine_state := (machine_state s)\<lparr>
          underlying_memory := (\<lambda>a. case ((um |` {pa. \<exists>va. AARCH64.ptable_lift (cur_thread s) s va = Some pa \<and> AllowWrite \<in> AARCH64.ptable_rights (cur_thread s) s va}
              \<circ> addrFromPPtr) |` (- dom (device_state (machine_state s)))) a of Some x \<Rightarrow> x | None \<Rightarrow> underlying_memory (machine_state s) a),
          device_state := device_state (machine_state s) ++ ((ds |` {pa. \<exists>va. AARCH64.ptable_lift (cur_thread s) s va = Some pa \<and> AllowWrite \<in> AARCH64.ptable_rights (cur_thread s) s va}
              \<circ> addrFromPPtr) |` dom (device_state (machine_state s)))\<rparr>\<rparr>)"
  unfolding do_user_op_def reads_from_def
  by (auto simp: in_monad select_def do_machine_op_def user_memory_update_def device_memory_update_def
        gets_def get_def put_def modify_def bind_def return_def select_f_def simpler_modify_def split_def)
    ((rule exI)+, rule conjI, assumption, simp add: fun_eq_iff, rule bexI[rotated], assumption, simp add: fun_eq_iff)


text \<open>\<open>same_sight\<close> says that a program finds the same in two states. Whatever it does in one, it can do in the other, and then it finds the same again.\<close>

theorem program_step_same:
  assumes same: "same_sight s1 s2" and step: "(r, s1') \<in> fst (do_user_op uop tc s1)"
  shows "\<exists>s2'. (r, s2') \<in> fst (do_user_op uop tc s2) \<and> same_sight s1' s2'"
proof -
  let ?t = "cur_thread s1"
  obtain ev tc' where r: "r = (ev, tc')" by (cases r)
  have t: "cur_thread s2 = ?t" and lift: "AARCH64.ptable_lift ?t s2 = AARCH64.ptable_lift ?t s1"
    and rights: "AARCH64.ptable_rights ?t s2 = AARCH64.ptable_rights ?t s1"
    using same unfolding same_sight_def by metis+
  have from': "reads_from ?t s2 = reads_from ?t s1" by (simp add: reads_from_def lift rights)
  have seen: "user_mem s2 (ptrFromPAddr pa) = user_mem s1 (ptrFromPAddr pa)"
      "device_state (machine_state s2) (ptrFromPAddr pa) = device_state (machine_state s1) (ptrFromPAddr pa)" if "pa \<in> reads_from ?t s1" for pa
    using same that unfolding same_sight_def by auto
  have mem: "(user_mem s2 \<circ> ptrFromPAddr) |` reads_from ?t s1 = (user_mem s1 \<circ> ptrFromPAddr) |` reads_from ?t s1"
    "(device_state (machine_state s2) \<circ> ptrFromPAddr) |` reads_from ?t s1 = (device_state (machine_state s1) \<circ> ptrFromPAddr) |` reads_from ?t s1"
    using seen by (auto simp: restrict_map_def fun_eq_iff)
  let ?W = "{pa. \<exists>va. AARCH64.ptable_lift ?t s1 va = Some pa \<and> AllowWrite \<in> AARCH64.ptable_rights ?t s1 va}"
  let ?after = "\<lambda>s um ds. s\<lparr>machine_state := (machine_state s)\<lparr>
      underlying_memory := (\<lambda>a. case ((um |` ?W \<circ> addrFromPPtr) |` (- dom (device_state (machine_state s)))) a of Some x \<Rightarrow> x | None \<Rightarrow> underlying_memory (machine_state s) a),
      device_state := device_state (machine_state s) ++ ((ds |` ?W \<circ> addrFromPPtr) |` dom (device_state (machine_state s)))\<rparr>\<rparr>"
  obtain um ds where u: "(ev, tc', um, ds) \<in> fst (uop ?t (restrict_map (AARCH64.ptable_lift ?t s1) {pa. AARCH64.ptable_rights ?t s1 pa \<noteq> {}}) (AARCH64.ptable_rights ?t s1)
        (tc, (user_mem s1 \<circ> ptrFromPAddr) |` reads_from ?t s1, (device_state (machine_state s1) \<circ> ptrFromPAddr) |` reads_from ?t s1))"
    "s1' = ?after s1 um ds"
    using step unfolding r program_step by blast
  let ?s = "?after s2 um ds"
  have "((ev, tc'), ?s) \<in> fst (do_user_op uop tc s2)"
    unfolding program_step t lift rights from' mem using u(1) by (intro exI conjI) (assumption, rule refl)
  moreover have "same_sight s1' ?s"
  proof -
    have maps: "AARCH64.ptable_lift x (?after s um ds) = AARCH64.ptable_lift x s" "AARCH64.ptable_rights x (?after s um ds) = AARCH64.ptable_rights x s" for x s
      by (simp_all add: fun_eq_iff AARCH64.ptable_lift_def AARCH64.ptable_rights_def)
    have reads: "reads_from x (?after s um ds) = reads_from x s" for x s unfolding reads_from_def maps ..
    have "user_mem (?after s1 um ds) (ptrFromPAddr pa) = user_mem (?after s2 um ds) (ptrFromPAddr pa)
        \<and> device_state (machine_state (?after s1 um ds)) (ptrFromPAddr pa) = device_state (machine_state (?after s2 um ds)) (ptrFromPAddr pa)"
      if "pa \<in> reads_from ?t s1" for pa
    proof -
      let ?p = "ptrFromPAddr pa"
      have frame: "AARCH64_A.in_user_frame ?p s1 = AARCH64_A.in_user_frame ?p s2"
        and val: "AARCH64_A.in_user_frame ?p s1 \<Longrightarrow> underlying_memory (machine_state s1) ?p = underlying_memory (machine_state s2) ?p"
        using seen(1)[OF that] unfolding AARCH64.user_mem_def by (auto split: if_splits)
      note dev = seen(2)[OF that]
      have in_frame: "AARCH64_A.in_user_frame ?p (?after s um ds) = AARCH64_A.in_user_frame ?p s" for s
        by (simp add: AARCH64_A.in_user_frame_def)
      have dom: "?p \<in> dom (device_state (machine_state s1)) \<longleftrightarrow> ?p \<in> dom (device_state (machine_state s2))" using dev by (simp add: domIff)
      have "user_mem (?after s1 um ds) ?p = user_mem (?after s2 um ds) ?p"
        unfolding AARCH64.user_mem_def in_frame frame using dom val frame by (auto simp: restrict_map_def split: option.splits)
      moreover have "device_state (machine_state (?after s1 um ds)) ?p = device_state (machine_state (?after s2 um ds)) ?p"
        using dom dev by (auto simp: map_add_def restrict_map_def split: option.splits)
      ultimately show ?thesis ..
    qed
    then show ?thesis unfolding same_sight_def u(2) maps reads using t lift rights by simp
  qed
  ultimately show ?thesis unfolding r by blast
qed

section \<open>One step of an untrusted party, for a thread that does not have its turn\<close>

definition user_regs_of :: "user_context \<Rightarrow> registers" where
  "user_regs_of tc = AARCH64.user_regs tc"

text \<open>\<open>program_regs g t\<close>: what the program of \<open>t\<close> has in its registers. While it runs they are in the processor, else in its thread object.\<close>

definition program_regs :: "det_state global_state \<Rightarrow> obj_ref \<Rightarrow> registers option" where
  "program_regs = (\<lambda>((tc, s), m, e) t. if ct_running s \<and> cur_thread s = t then Some (user_regs_of tc) else registers_in t s)"

lemma saved_in:
  assumes "(x, s1) \<in> fst (save_registers tc (cur_thread s) s)"
  shows "registers_in t s1 = (if t = cur_thread s then Some (user_regs_of tc) else registers_in t s)" "states s1 = states s"
proof -
  obtain tcb where t: "kheap s (cur_thread s) = Some (TCB tcb)"
    "s1 = s\<lparr>kheap := (kheap s)(cur_thread s \<mapsto> TCB (tcb\<lparr>tcb_arch := arch_tcb_context_set tc (tcb_arch tcb)\<rparr>))\<rparr>"
    using registers_saved[OF assms] by blast
  show "registers_in t s1 = (if t = cur_thread s then Some (user_regs_of tc) else registers_in t s)" "states s1 = states s"
    using t(1) unfolding t(2) by (auto simp: registers_in_def states_def get_tcb_def user_regs_of_def fun_eq_iff
      AARCH64_A.arch_tcb_get_registers_def AARCH64_A.arch_tcb_context_set_def AARCH64_A.arch_tcb_context_get_def)
qed

lemma machine_parts: "only_machine s s' \<Longrightarrow> registers_in t s' = registers_in t s \<and> states s' = states s \<and> cur_thread s' = cur_thread s"
  unfolding only_machine_def by (auto simp: registers_in_def states_def get_tcb_def fun_eq_iff)

section \<open>Two states that look the same to one domain\<close>

lemma across: "a = b - c + d \<Longrightarrow> a + c = b + d" for a b c d :: machine_word by simp

context sel4_memory
begin

text \<open>
  \<open>own_same d s1 s2\<close>: the domain \<open>d\<close> has its turn in both states. The same addresses lead to the same pages with the same rights, and
  all memory that it can read is the same, except for what the shared pages hold.
\<close>

definition on_shared :: "'d \<Rightarrow> paddr \<Rightarrow> bool" where
  "on_shared d pa \<longleftrightarrow> (\<exists>x. (x, d) \<in> shared \<and> pa && ~~ mask pageBits = AARCH64.addrFromPPtr (page x))"

definition own_same :: "'d \<Rightarrow> det_state \<Rightarrow> det_state \<Rightarrow> bool" where
  "own_same d s1 s2 \<longleftrightarrow> cur_thread s1 = thread d \<and> cur_thread s2 = thread d
     \<and> AARCH64.ptable_lift (thread d) s1 = AARCH64.ptable_lift (thread d) s2
     \<and> AARCH64.ptable_rights (thread d) s1 = AARCH64.ptable_rights (thread d) s2
     \<and> (\<forall>pa \<in> reads_from (thread d) s1. device_state (machine_state s1) (ptrFromPAddr pa) = device_state (machine_state s2) (ptrFromPAddr pa)
          \<and> AARCH64_A.in_user_frame (ptrFromPAddr pa) s1 = AARCH64_A.in_user_frame (ptrFromPAddr pa) s2
          \<and> (\<not> on_shared d pa \<longrightarrow> user_mem s1 (ptrFromPAddr pa) = user_mem s2 (ptrFromPAddr pa)))"

definition can_read :: "(32 word \<Rightarrow> 'd \<Rightarrow> 32 word) \<Rightarrow> 32 word \<Rightarrow> 'd \<Rightarrow> bool" where
  "can_read access x d \<longleftrightarrow> (x, d) \<in> shared \<and> access x d \<noteq> 0"

theorem looks_the_same:
  assumes placed: "placed s1 access" and inv: "invs s1" and own: "own_same d s1 s2"
    and pages: "\<And>x. can_read access x d \<Longrightarrow> page_bytes s1 x = page_bytes s2 x"
  shows "same_sight s1 s2"
proof -
  have "user_mem s1 (ptrFromPAddr pa) = user_mem s2 (ptrFromPAddr pa)" if pa: "pa \<in> reads_from (thread d) s1" for pa
  proof (cases "on_shared d pa")
    case False
    then show ?thesis using own pa unfolding own_same_def by blast
  next
    case True
    then obtain x where x: "(x, d) \<in> shared" "pa && ~~ mask pageBits = AARCH64.addrFromPPtr (page x)" unfolding on_shared_def by blast
    obtain va where va: "AARCH64.ptable_lift (thread d) s1 va = Some pa" using pa unfolding reads_from_def by blast
    then have "access x d \<noteq> 0" using program_access[OF placed x(1) inv, of va "AARCH64.ptable_rights (thread d) s1 va"] x(2) by blast
    then have same: "page_bytes s1 x = page_bytes s2 x" using pages x(1) unfolding can_read_def by blast
    let ?i = "ucast pa :: 12 word"
    have "pa = AARCH64.addrFromPPtr (page x) + (pa && mask pageBits)" using x(2) by (metis word_plus_and_or_coroll2 add.commute)
    moreover have "pa && mask pageBits = ucast ?i" by (rule word_eqI) (auto simp: word_size nth_ucast pageBits_def word_ao_nth)
    ultimately have "pa = AARCH64.addrFromPPtr (page x) + ucast ?i" by simp
    then have "ptrFromPAddr pa = page x + ucast ?i" unfolding AARCH64.addrFromPPtr_def ptrFromPAddr_def by (rule across)
    then have "underlying_memory (machine_state s1) (ptrFromPAddr pa) = underlying_memory (machine_state s2) (ptrFromPAddr pa)"
      using fun_cong[OF same, of ?i] unfolding page_bytes_def by simp
    moreover have "AARCH64_A.in_user_frame (ptrFromPAddr pa) s1 = AARCH64_A.in_user_frame (ptrFromPAddr pa) s2" using own pa unfolding own_same_def by blast
    ultimately show ?thesis unfolding AARCH64.user_mem_def by simp
  qed
  then show ?thesis using own unfolding same_sight_def own_same_def by simp
qed

end

section \<open>Every step that untrusted parties take\<close>

lemma entry_registers:
  assumes "(tc', s') \<in> fst (kernel_entry ev tc s)"
  shows "\<exists>r s1 r1. (r1, s1) \<in> fst (save_registers tc (cur_thread s) s) \<and> (r, s') \<in> fst (call_kernel ev s1)
     \<and> registers_in (cur_thread s') s' = Some (user_regs_of tc')"
  using assms unfolding kernel_entry_def
  by (clarsimp simp: in_monad thread_get_def gets_the_def registers_in_def user_regs_of_def AARCH64_A.arch_tcb_get_registers_def
      AARCH64_A.arch_tcb_context_get_def split: option.splits) blast

text \<open>
  l4v's \<open>check_active_irq_A\<close> is \<open>{((tc, s), (irq, (tc, s'))). \<dots>}\<close>. The second \<open>tc\<close> hides the first, so the set lets the registers change to anything
  when the machine looks for an interrupt. The next lemma shows it.
\<close>

lemma irq_check_leaves_open:
  "((tc, s), (irq, (tc', s'))) \<in> check_active_irq_A \<longleftrightarrow> (irq, s') \<in> fst (check_active_irq s)"
  by (simp add: check_active_irq_A_def)

lemma step_parts [consumes 2, case_names enter compute look]:
  assumes step: "(((tc, s), m, e), ((tc', s'), m', e')) \<in> Step (ADT_A uop) ()" and go: "may_go_on aag U ((tc, s), m, e)"
  obtains (enter) ev r1 s1 r where "e = Some ev" "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s"
      "(r1, s1) \<in> fst (save_registers tc (cur_thread s) s)" "(r, s') \<in> fst (call_kernel ev s1)"
      "registers_in (cur_thread s') s' = Some (user_regs_of tc')"
  | (compute) ev where "ct_running s" "((ev, tc'), s') \<in> fst (do_user_op uop tc s)" "only_machine s s'"
  | (look) irq where "(irq, s') \<in> fst (check_active_irq s)" "only_machine s s'"
proof (cases m)
  case KernelMode
  then obtain ev where ev: "e = Some ev" "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s" using go by auto
  with KernelMode step have "(tc', s') \<in> fst (kernel_entry ev tc s)"
    by (auto simp: ADT_A_def global_automaton_def kernel_call_A_def)
  from entry_registers[OF this] show ?thesis using enter[OF ev] by blast
next
  case UserMode
  then have "e = None" "ct_running s" using go by auto
  with UserMode step consider ev where "((ev, tc'), s') \<in> fst (do_user_op uop tc s)" | r where "(r, s') \<in> fst (check_active_irq s)"
    by (auto simp: ADT_A_def global_automaton_def do_user_op_A_def monad_to_transition_def check_active_irq_A_def)
  then show ?thesis
  proof cases
    case 1
    have "only_machine s s'" by (rule use_valid[OF 1 program_only_machine]) (rule only_machine_refl)
    then show ?thesis using compute[OF \<open>ct_running s\<close> 1] by blast
  next
    case 2
    have "only_machine s s'" by (rule use_valid[OF 2 irq_only_machine]) (rule only_machine_refl)
    then show ?thesis using look[OF 2] by blast
  qed
next
  case IdleMode
  then have "e = None" using go by auto
  with IdleMode step obtain r where r: "(r, s') \<in> fst (check_active_irq s)"
    by (auto simp: ADT_A_def global_automaton_def check_active_irq_A_def)
  have "only_machine s s'" by (rule use_valid[OF r irq_only_machine]) (rule only_machine_refl)
  then show ?thesis using look[OF r] by blast
qed

lemma running_machine: "only_machine s s' \<Longrightarrow> ct_running s' = ct_running s"
  unfolding only_machine_def by (auto simp: ct_in_state_def pred_tcb_at_def obj_at_def)

context sel4_memory
begin

text \<open>
  What the thread of a domain \<open>d\<close> finds in its registers after a step of the untrusted parties, whichever of them took it. There are five cases.
  The step told it nothing. Or it waited for a message, or for an answer, and so asked to be told. Or it entered the kernel itself, and
  \<open>entry_answer\<close> says what it got. Or it was its own program that computed. The case \<open>checked\<close> is there because of \<open>irq_check_leaves_open\<close>:
  a processor that looks for an interrupt keeps the registers, but l4v's model does not say so.
\<close>

theorem domain_learns [consumes 4, case_names same waited asked computed checked]:
  assumes step: "(g, g') \<in> domain_steps UNIV" and here: "pages_in_place g access" and idle: "thread d \<noteq> idle_thread (snd (fst g))"
    and r: "program_regs g (thread d) = Some r"
  obtains
    (same) r' where "program_regs g' (thread d) = Some r'" "told_nothing r r'"
  | (waited) y where "states (snd (fst g)) (thread d) = Some y" "listening y"
  | (asked) ev s1 r0 r1 r' where "cur_thread (snd (fst g)) = thread d" "snd (snd g) = Some ev" "ev \<noteq> event.Interrupt"
      "(r0, s1) \<in> fst (save_registers (fst (fst g)) (thread d) (snd (fst g)))" "entry_answer s1 ev r r1" "told_nothing r1 r'" "program_regs g' (thread d) = Some r'"
  | (computed) uop ev where "cur_thread (snd (fst g)) = thread d" "((ev, fst (fst g')), snd (fst g')) \<in> fst (do_user_op uop (fst (fst g)) (snd (fst g)))"
      "program_regs g' (thread d) = Some (user_regs_of (fst (fst g')))"
  | (checked) irq where "cur_thread (snd (fst g)) = thread d" "(irq, snd (fst g')) \<in> fst (check_active_irq (snd (fst g)))"
proof -
  let ?t = "thread d"
  obtain tc s m e where g: "g = ((tc, s), m, e)" by (metis prod.exhaust)
  obtain tc' s' m' e' where g': "g' = ((tc', s'), m', e')" by (metis prod.exhaust)
  have go: "may_go_on aag U ((tc, s), m, e)" and plan: "on_plan aag U use cn bits mt s" and placed: "placed s access"
    using here unfolding pages_in_place_def g by simp_all
  have run: "may_run aag U s" using go by simp
  have inv: "invs s" using run by (simp add: may_run_def)
  have vcpu: "no_vcpu_active (arch_state s)" using step unfolding domain_steps_def g by simp
  obtain uop u where st: "(((tc, s), m, e), ((tc', s'), m', e')) \<in> Step (ADT_A uop) ()" and u: "u \<in> U" "ct_running s \<longrightarrow> pasObjectAbs aag (cur_thread s) = u"
    using step unfolding domain_steps_def untrusted_step_def g g' by auto
  have "space_held s d" using placed unfolding placed_def by blast
  then have held: "pasObjectAbs aag ?t \<in> pasObjectAbs aag ` domain_cnodes use cn bits s" "\<exists>tcb. kheap s ?t = Some (TCB tcb)"
    unfolding space_held_def by auto
  from held(2) obtain tcb where tcb: "kheap s ?t = Some (TCB tcb)" by blast
  from held(1) obtain x where x: "x \<in> domain_cnodes use cn bits s" "pasObjectAbs aag ?t = pasObjectAbs aag x" by blast
  have only: "one_thread aag (pasObjectAbs aag x) s" using plan x(1) unfolding on_plan_def by blast
  have cur: "tcb_at (cur_thread s) s" by (rule tcb_at_invs[OF inv])
  have at: "tcb_at ?t s" using tcb by (simp add: obj_at_def is_tcb)
  have turn: "ct_running s" if "cur_thread s = ?t"
  proof (rule ccontr)
    assume "\<not> ct_running s"
    then have "ct_idle s" using run by (simp add: may_run_def)
    then have "cur_thread s = idle_thread s" using inv unfolding invs_def valid_state_def only_idle_def ct_in_state_def by blast
    then show False using that idle unfolding g by simp
  qed
  have r1: "r = user_regs_of tc" if "cur_thread s = ?t" using r turn[OF that] that unfolding program_regs_def g by simp
  have r2: "registers_in ?t s = Some r" if "cur_thread s \<noteq> ?t" using r that unfolding program_regs_def g by (simp split: if_splits)
  obtain y where y: "states s ?t = Some y" using tcb by (auto simp: states_def get_tcb_def)
  show ?thesis
  proof (cases "listening y")
    case True
    then show ?thesis using waited y unfolding g by simp
  next
    case False
    from st go show ?thesis
    proof (cases rule: step_parts)
      case (enter ev r0 s1 q)
      note s1 = saved_may_run[OF run u(1) enter(3)] and keep = saved_in[OF enter(3)]
      have after: "program_regs g' ?t = registers_in ?t s'" using enter(5) unfolding program_regs_def g' by auto
      have now: "registers_in ?t s1 = Some r" using keep(1)[of ?t] r1 r2 by (cases "cur_thread s = ?t") simp_all
      have deaf: "deaf ?t s1" using y False unfolding deaf_def keep(2) by blast
      have caps: "caps_of_state s1 = caps_of_state s" using same_view_caps[OF saved_view[OF enter(3)]] by simp
      show ?thesis
      proof (cases "ev = event.Interrupt")
        case True
        have "arch_state s1 = arch_state s" using registers_saved[OF enter(3)] by auto
        then have "\<exists>r'. told_nothing r r' \<and> registers_in ?t s' = Some r'"
          using interrupt_tells[OF _ _ deaf now enter(4)[unfolded True]] s1 vcpu by (simp add: may_run_def)
        then show ?thesis using same after by auto
      next
        case ev: False
        have running: "ct_running s" using enter(2) ev by blast
        show ?thesis
        proof (cases "cur_thread s = ?t")
          case True
          have x1: "x \<in> domain_cnodes use cn bits s1" "pasObjectAbs aag (cur_thread s1) = pasObjectAbs aag x"
            using x caps s1 True by (simp_all add: domain_cnodes_def)
          have run1: "may_run aag U s1" "ct_running s1" and c1: "cur_thread s1 = ?t" using s1 running True by simp_all
          note p = plain_domain[OF x1 run1 saved_on_plan[OF plan run u(1) enter(3)]]
          have "einvs s1" "schact_is_rct s1" using run1(1) by (simp_all add: may_run_def)
          from request_tells[OF this(1) active_from_running[OF run1(2)] this(2) p(2,1) _ ev enter(4), unfolded c1, OF now]
          obtain r2 r' where "entry_answer s1 ev r r2" "told_nothing r2 r'" "registers_in ?t s' = Some r'" by blast
          then show ?thesis using asked[of ev r0 s1 r2 r'] True ev enter(1,3) after unfolding g by simp
        next
          case other: False
          have "pasObjectAbs aag ?t \<noteq> pasObjectAbs aag (cur_thread s)"
            using only at cur x(2) other unfolding one_thread_def by metis
          then have no: "\<not> is_subject (for_state (running aag u) s1) ?t" using u(2) running by simp
          have en: "enters aag u ev s1" using u(2) s1 running by (simp add: enters_def)
          have "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s1" using s1 running by simp
          note i = after_untrusted(3)[OF u(1) conjunct1[OF s1] saved_on_plan[OF plan run u(1) enter(3)] enter(4) this en]
          have "states s1 ?t = Some y" unfolding keep(2) by (rule y)
          from others_tell_nothing[OF i no this now False]
          obtain r' where "registers_in ?t s' = Some r'" "told_nothing r r'" by blast
          then show ?thesis using same after by simp
        qed
      qed
    next
      case (compute ev)
      note m = machine_parts[OF compute(3)] running_machine[OF compute(3)]
      show ?thesis
      proof (cases "cur_thread s = ?t")
        case True
        have "program_regs g' ?t = Some (user_regs_of tc')" using m compute(1) True unfolding program_regs_def g' by simp
        then show ?thesis using computed[of ev uop] True compute(2) unfolding g g' by simp
      next
        case False
        have "program_regs g' ?t = Some r" using m r2[OF False] False unfolding program_regs_def g' by simp
        then show ?thesis using same by simp
      qed
    next
      case (look irq)
      note m = machine_parts[OF look(2)] running_machine[OF look(2)]
      show ?thesis
      proof (cases "cur_thread s = ?t")
        case True
        then show ?thesis using checked look(1) unfolding g g' by simp
      next
        case False
        have "program_regs g' ?t = Some r" using m r2[OF False] False unfolding program_regs_def g' by simp
        then show ?thesis using same by simp
      qed
    qed
  qed
qed

end

section \<open>An example\<close>

text \<open>The hypotheses of \<open>domain_learns\<close> hold in the state of \<open>programs_witness\<close>, where the agent is about to run, and there is such a step.\<close>

context Arch
begin

theorem domain_learns_witness:
  fixes tc :: user_context
  defines "g \<equiv> ((tc, agent_at_work), UserMode, None)"
  shows "pages_planned.pages_in_place example {Agent} example_use monitor_cnode 4 monitor_thread (\<lambda>_ :: unit. 1) (\<lambda>_. 9)
      (\<lambda>_. agent_thread) (\<lambda>_. Agent) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) (\<lambda>_. False) {(2, ())} g (\<lambda>_ _. 0)"
    and "\<exists>g'. (g, g') \<in> sel4_memory.domain_steps example {Agent} (\<lambda>_ :: unit. agent_thread) (\<lambda>_. tool_page) {(2, ())} UNIV"
    and "agent_thread \<noteq> idle_thread agent_at_work" and "program_regs g agent_thread = Some (user_regs_of tc)"
proof -
  let ?wording = "\<lambda>f :: 12 word \<Rightarrow> 8 word. if f = (\<lambda>_. 0) then '''' else ''written''"
  interpret ex: sel4_memory example "{Agent}" example_use monitor_cnode 4 monitor_thread "\<lambda>_ :: unit. 4" "\<lambda>_. agent_cnode"
    "\<lambda>_. 1" "\<lambda>_. 2" "\<lambda>_. 6" "\<lambda>_. tool_endpoint" "{0}" 1 "\<lambda>_. 1" "\<lambda>_. 3" "\<lambda>_. agent_thread"
    "\<lambda>_. 1" "\<lambda>_. 9" "\<lambda>_. Agent" "\<lambda>_ _. 8" "\<lambda>_ _. 0x40000000" "\<lambda>_. tool_page" "\<lambda>_. False" "{(2, ())}"
    "{1}" ?wording "\<lambda>_ :: unit. UNIV" "\<lambda>_. {}" "\<lambda>_ _ _. True" "\<lambda>_ (_ :: unit). True"
    by (rule sel4_memory_witness(1))
  note w = programs_witness(1)[of "''''" "\<lambda>_. ''''" tc, folded g_def] and moves = programs_witness(3)[of tc, folded g_def]
  have "ex.full_access (\<lambda>_ _. 0) Map.empty = (\<lambda>_ _. 0)" by (simp add: ex.full_access_def ex.store_rights_def fun_eq_iff)
  then show "ex.pages_in_place g (\<lambda>_ _. 0)" using w unfolding ex.shows_all_def by simp
  obtain g' where "(g, g') \<in> ex.domain_steps {()}" using moves by fast
  then show "\<exists>g'. (g, g') \<in> ex.domain_steps UNIV" unfolding ex.domain_steps_def by fast
  have go: "may_go_on example {Agent} g" using domains_witness[of tc] unfolding g_def by blast
  then have run: "ct_running agent_at_work" and inv: "invs agent_at_work" unfolding g_def by (simp_all add: may_run_def)
  have cur: "cur_thread agent_at_work = agent_thread" by (simp add: agent_at_work_def)
  show "agent_thread \<noteq> idle_thread agent_at_work"
  proof
    assume "agent_thread = idle_thread agent_at_work"
    then have "st_tcb_at runnable (idle_thread agent_at_work) agent_at_work"
      using run unfolding ct_in_state_def cur by (auto elim!: pred_tcb_weakenE)
    from st_tcb_at_idle_thread[OF this invs_valid_idle[OF inv]] show False by simp
  qed
  show "program_regs g agent_thread = Some (user_regs_of tc)" using run by (simp add: program_regs_def g_def cur)
qed

end

end
