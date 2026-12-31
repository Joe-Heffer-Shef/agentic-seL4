(*
 * Two states of seL4 that one domain cannot tell apart: the same registers, address space and private memory. What keeps them so.
 * proofs/joined/ uses this for two whole runs with different secrets.
 *)

theory Agentic_Programs_Alike
  imports Agentic_Program_Learns
begin

section \<open>What a domain has to itself\<close>

text \<open>
  \<open>same_but_place r r'\<close>: the registers are the same, except for the address of the next instruction. When the kernel lets a thread go on, it can
  set this address to that of the last request (\<open>restarted\<close>).
\<close>

definition same_but_place :: "registers \<Rightarrow> registers \<Rightarrow> bool" where
  "same_but_place r r' \<longleftrightarrow> restarted r = restarted r'"

lemma same_but_place_eq:
  "same_but_place r r" "same_but_place r r' \<Longrightarrow> same_but_place r' r" "same_but_place r r' \<Longrightarrow> same_but_place r' r'' \<Longrightarrow> same_but_place r r''"
  by (simp_all add: same_but_place_def)

lemma told_nothing_place: "told_nothing r r' \<Longrightarrow> same_but_place r r'"
  unfolding told_nothing_def same_but_place_def by auto

lemma same_place:
  assumes "same_but_place r r'" "r AARCH64.NextIP = r' AARCH64.NextIP" shows "r = r'"
proof
  fix x show "r x = r' x"
    using fun_cong[OF assms(1)[unfolded same_but_place_def restarted_def], of x] assms(2) by (cases "x = AARCH64.NextIP") simp_all
qed

context sel4_memory
begin

text \<open>\<open>own_alike d s s'\<close>: the part of \<open>own_same\<close> that does not say whose turn it is.\<close>

definition own_alike :: "'d \<Rightarrow> det_state \<Rightarrow> det_state \<Rightarrow> bool" where
  "own_alike d s1 s2 \<longleftrightarrow> AARCH64.ptable_lift (thread d) s1 = AARCH64.ptable_lift (thread d) s2
     \<and> AARCH64.ptable_rights (thread d) s1 = AARCH64.ptable_rights (thread d) s2
     \<and> (\<forall>pa \<in> reads_from (thread d) s1. device_state (machine_state s1) (ptrFromPAddr pa) = device_state (machine_state s2) (ptrFromPAddr pa)
          \<and> AARCH64_A.in_user_frame (ptrFromPAddr pa) s1 = AARCH64_A.in_user_frame (ptrFromPAddr pa) s2
          \<and> (\<not> on_shared d pa \<longrightarrow> user_mem s1 (ptrFromPAddr pa) = user_mem s2 (ptrFromPAddr pa)))"

lemma own_same_alike: "own_same d s1 s2 \<longleftrightarrow> cur_thread s1 = thread d \<and> cur_thread s2 = thread d \<and> own_alike d s1 s2"
  unfolding own_same_def own_alike_def by blast

lemma own_alike_reads: "own_alike d s1 s2 \<Longrightarrow> reads_from (thread d) s1 = reads_from (thread d) s2"
  unfolding own_alike_def reads_from_def by simp

lemma own_alike_refl: "own_alike d s s" by (simp add: own_alike_def)

lemma own_alike_sym: assumes "own_alike d s1 s2" shows "own_alike d s2 s1"
  using assms own_alike_reads[OF assms] unfolding own_alike_def by simp

lemma own_alike_trans: assumes "own_alike d s1 s2" "own_alike d s2 s3" shows "own_alike d s1 s3"
  using assms own_alike_reads[OF assms(1)] unfolding own_alike_def by simp

text \<open>\<open>alike d g g'\<close>: the domain \<open>d\<close> has the same to itself in both. Shared pages are not part of it.\<close>

definition alike :: "'d \<Rightarrow> det_state global_state \<Rightarrow> det_state global_state \<Rightarrow> bool" where
  "alike d g g' \<longleftrightarrow> (\<exists>r r'. program_regs g (thread d) = Some r \<and> program_regs g' (thread d) = Some r' \<and> same_but_place r r')
     \<and> own_alike d (snd (fst g)) (snd (fst g'))"

lemma alike_sym: "alike d g g' \<Longrightarrow> alike d g' g"
  unfolding alike_def using same_but_place_eq(2) own_alike_sym by blast

lemma alike_trans: "alike d g g' \<Longrightarrow> alike d g' g'' \<Longrightarrow> alike d g g''"
proof -
  assume a: "alike d g g'" "alike d g' g''"
  obtain r r' where r: "program_regs g (thread d) = Some r" "program_regs g' (thread d) = Some r'" "same_but_place r r'" using a(1) unfolding alike_def by blast
  obtain q r'' where q: "program_regs g' (thread d) = Some q" "program_regs g'' (thread d) = Some r''" "same_but_place q r''" using a(2) unfolding alike_def by blast
  have "same_but_place r r''" using same_but_place_eq(3)[OF r(3)] q r(2) by simp
  moreover have "own_alike d (snd (fst g)) (snd (fst g''))" using a own_alike_trans unfolding alike_def by blast
  ultimately show ?thesis using r(1) q(2) unfolding alike_def by blast
qed

section \<open>The program's own step\<close>

text \<open>\<open>settled_program uop\<close>: what the program does next depends only on what it finds.\<close>

definition settled_program :: "user_transition \<Rightarrow> bool" where
  "settled_program uop \<longleftrightarrow> (\<forall>t lift rights x y z. y \<in> fst (uop t lift rights x) \<and> z \<in> fst (uop t lift rights x) \<longrightarrow> y = z)"

lemma settled_step:
  fixes s :: det_state
  assumes "settled_program uop" "(r, s1) \<in> fst (do_user_op uop tc s)" "(r', s1') \<in> fst (do_user_op uop tc s)"
  shows "r' = r \<and> s1' = s1"
proof -
  obtain ev t ev' t' where r: "r = (ev, t)" "r' = (ev', t')" by (metis prod.exhaust)
  note one = assms(1)[unfolded settled_program_def, rule_format, OF conjI]
  from assms(2,3) obtain um ds um' ds' where w: "(ev, t, um, ds) \<in> fst (uop (cur_thread s)
        (restrict_map (AARCH64.ptable_lift (cur_thread s) s) {pa. AARCH64.ptable_rights (cur_thread s) s pa \<noteq> {}}) (AARCH64.ptable_rights (cur_thread s) s)
        (tc, (user_mem s \<circ> ptrFromPAddr) |` reads_from (cur_thread s) s, (device_state (machine_state s) \<circ> ptrFromPAddr) |` reads_from (cur_thread s) s))"
      "(ev', t', um', ds') \<in> fst (uop (cur_thread s)
        (restrict_map (AARCH64.ptable_lift (cur_thread s) s) {pa. AARCH64.ptable_rights (cur_thread s) s pa \<noteq> {}}) (AARCH64.ptable_rights (cur_thread s) s)
        (tc, (user_mem s \<circ> ptrFromPAddr) |` reads_from (cur_thread s) s, (device_state (machine_state s) \<circ> ptrFromPAddr) |` reads_from (cur_thread s) s))"
    and s1: "s1 = s\<lparr>machine_state := (machine_state s)\<lparr>
          underlying_memory := (\<lambda>a. case ((um |` {pa. \<exists>va. AARCH64.ptable_lift (cur_thread s) s va = Some pa \<and> AllowWrite \<in> AARCH64.ptable_rights (cur_thread s) s va}
              \<circ> addrFromPPtr) |` (- dom (device_state (machine_state s)))) a of Some x \<Rightarrow> x | None \<Rightarrow> underlying_memory (machine_state s) a),
          device_state := device_state (machine_state s) ++ ((ds |` {pa. \<exists>va. AARCH64.ptable_lift (cur_thread s) s va = Some pa \<and> AllowWrite \<in> AARCH64.ptable_rights (cur_thread s) s va}
              \<circ> addrFromPPtr) |` dom (device_state (machine_state s)))\<rparr>\<rparr>"
    and s2: "s1' = s\<lparr>machine_state := (machine_state s)\<lparr>
          underlying_memory := (\<lambda>a. case ((um' |` {pa. \<exists>va. AARCH64.ptable_lift (cur_thread s) s va = Some pa \<and> AllowWrite \<in> AARCH64.ptable_rights (cur_thread s) s va}
              \<circ> addrFromPPtr) |` (- dom (device_state (machine_state s)))) a of Some x \<Rightarrow> x | None \<Rightarrow> underlying_memory (machine_state s) a),
          device_state := device_state (machine_state s) ++ ((ds' |` {pa. \<exists>va. AARCH64.ptable_lift (cur_thread s) s va = Some pa \<and> AllowWrite \<in> AARCH64.ptable_rights (cur_thread s) s va}
              \<circ> addrFromPPtr) |` dom (device_state (machine_state s)))\<rparr>\<rparr>"
    unfolding r program_step by (elim exE conjE)
  from one[OF w] have "ev' = ev" "t' = t" "um' = um" "ds' = ds" by simp_all
  then show ?thesis unfolding r s1 s2 by simp
qed

lemma shared_frame:
  assumes placed: "placed s access" and inv: "invs s" and x: "(x, d) \<in> shared"
  shows "AARCH64_A.in_user_frame (page x + ucast (j :: 12 word)) s"
proof -
  have al: "is_aligned (page x) pageBits" by (rule mem.frame_aligned[OF inv]) (use placed x in \<open>auto simp: placed_def\<close>)
  have small: "(ucast j :: 64 word) < 2 ^ pageBits" by (rule order_less_le_trans[OF ucast_less]) (simp_all add: pageBits_def)
  have "\<exists>R m. caps_of_state s (cn, place bits (frame x d)) = Some (ArchObjectCap (FrameCap (page x) R ARMSmallPage False m))"
    using placed x unfolding placed_def frame_held_def by blast
  then obtain R m where "caps_of_state s (cn, place bits (frame x d)) = Some (ArchObjectCap (FrameCap (page x) R ARMSmallPage False m))" by blast
  then have "s \<turnstile> ArchObjectCap (FrameCap (page x) R ARMSmallPage False m)" by (rule caps_of_state_valid[OF inv])
  then have "typ_at (AArch (AUserData ARMSmallPage)) (page x) s" by (simp add: valid_cap_def AARCH64.valid_arch_cap_def)
  moreover have "(page x + ucast j) && ~~ mask (pageBitsForSize ARMSmallPage) = page x"
    using is_aligned_add_helper[OF al small] by simp
  moreover obtain ko where ko: "kheap s (page x) = Some ko" "a_type ko = AArch (AUserData ARMSmallPage)" using calculation(1) by (auto simp: obj_at_def)
  moreover have "ko = ArchObj (DataPage False ARMSmallPage)"
    using ko(2) by (cases ko) (auto simp: a_type_def AARCH64_A.aa_type_def split: AARCH64_A.arch_kernel_obj.splits if_splits)
  ultimately show ?thesis unfolding AARCH64_A.in_user_frame_def by (intro exI[of _ ARMSmallPage]) (simp add: obj_at_def a_type_def AARCH64_A.aa_type_def)
qed

text \<open>
  Two states with the same for the domain. If its program takes a step in both, then the step is the same, and so is all that it finds after it. Each
  shared page that was the same is still the same.
\<close>

theorem same_program_step:
  assumes placed: "placed s access" and inv: "invs s" and own: "own_same d s s'"
    and pages: "\<And>x. can_read access x d \<Longrightarrow> page_bytes s x = page_bytes s' x" and settled: "settled_program uop"
    and step: "(r, s1) \<in> fst (do_user_op uop tc s)" "(r', s1') \<in> fst (do_user_op uop tc s')"
  shows "r' = r" "own_same d s1 s1'" "(x, d) \<in> shared \<Longrightarrow> page_bytes s x = page_bytes s' x \<Longrightarrow> page_bytes s1 x = page_bytes s1' x"
proof -
  have sight: "same_sight s s'" by (rule looks_the_same[OF placed inv own pages])
  obtain s2 where s2: "(r, s2) \<in> fst (do_user_op uop tc s')" "same_sight s1 s2" using program_step_same[OF sight step(1)] by blast
  from settled_step[OF settled s2(1) step(2)] have r: "r' = r" "s1' = s2" by blast+
  show "r' = r" by (rule r(1))
  have m: "only_machine s s1" "only_machine s' s1'"
    by (rule use_valid[OF step(1) program_only_machine], rule only_machine_refl, rule use_valid[OF step(2) program_only_machine], rule only_machine_refl)
  have cur: "cur_thread s = thread d" "cur_thread s' = thread d" "cur_thread s1 = thread d" "cur_thread s1' = thread d"
    using own m unfolding own_same_def only_machine_def by auto
  have frame: "AARCH64_A.in_user_frame p s1 = AARCH64_A.in_user_frame p s" "AARCH64_A.in_user_frame p s1' = AARCH64_A.in_user_frame p s'" for p
    using m unfolding only_machine_def by (auto simp: AARCH64_A.in_user_frame_def)
  have maps: "AARCH64.ptable_lift t s1 = AARCH64.ptable_lift t s" "AARCH64.ptable_rights t s1 = AARCH64.ptable_rights t s" for t
    using m(1) unfolding only_machine_def by (auto simp: fun_eq_iff AARCH64.ptable_lift_def AARCH64.ptable_rights_def)
  have reads: "reads_from (thread d) s1 = reads_from (thread d) s" unfolding reads_from_def maps ..
  show "own_same d s1 s1'"
    using s2(2) own unfolding r(2)[symmetric] same_sight_def own_same_def cur frame reads by simp
  assume x: "(x, d) \<in> shared" and same: "page_bytes s x = page_bytes s' x"
  show "page_bytes s1 x = page_bytes s1' x"
  proof
    fix j :: "12 word"
    let ?p = "page x + ucast j" and ?t = "thread d"
    let ?a = "AARCH64.addrFromPPtr ?p"
    let ?W = "{pa. \<exists>va. AARCH64.ptable_lift ?t s va = Some pa \<and> AllowWrite \<in> AARCH64.ptable_rights ?t s va}"
    have there: "ptrFromPAddr ?a = ?p" by simp
    have W': "{pa. \<exists>va. AARCH64.ptable_lift ?t s' va = Some pa \<and> AllowWrite \<in> AARCH64.ptable_rights ?t s' va} = ?W"
      using own unfolding own_same_def by simp
    have before: "underlying_memory (machine_state s) ?p = underlying_memory (machine_state s') ?p"
      using fun_cong[OF same, of j] unfolding page_bytes_def .
    have "underlying_memory (machine_state s1) ?p = underlying_memory (machine_state s1') ?p"
    proof (cases "?a \<in> ?W")
      case False
      have "underlying_memory (machine_state s1) ?p = underlying_memory (machine_state s) ?p"
        using step(1) False
        by (cases r) (auto simp: program_step cur restrict_map_def)
      moreover have "underlying_memory (machine_state s1') ?p = underlying_memory (machine_state s') ?p"
        using step(2) False unfolding W'[symmetric] by (cases r') (auto simp: program_step cur restrict_map_def)
      ultimately show ?thesis using before by simp
    next
      case True
      then obtain va where va: "AARCH64.ptable_lift ?t s va = Some ?a" "AllowWrite \<in> AARCH64.ptable_rights ?t s va" by blast
      have al: "is_aligned (page x) pageBits" by (rule mem.frame_aligned[OF inv]) (use placed x in \<open>auto simp: placed_def\<close>)
      have small: "(ucast j :: 64 word) < 2 ^ pageBits" by (rule order_less_le_trans[OF ucast_less]) (simp_all add: pageBits_def)
      have base: "?a && ~~ mask pageBits = AARCH64.addrFromPPtr (page x)"
        using page_start[OF al, of "ucast j"] small by (simp add: addrFromPPtr_def less_mask_eq algebra_simps)
      then have "AARCH64.ptable_rights ?t s va = page_access (access x d)" using program_access[OF placed x inv] va(1) by blast
      then have "AllowRead \<in> AARCH64.ptable_rights ?t s va" by (simp add: page_access_def)
      then have pa: "?a \<in> reads_from ?t s" using va(1) unfolding reads_from_def by blast
      then have both: "user_mem s1 ?p = user_mem s1' ?p" "device_state (machine_state s1) ?p = device_state (machine_state s1') ?p"
        using s2(2) unfolding r(2)[symmetric] same_sight_def cur reads by (metis there)+
      have "AARCH64_A.in_user_frame ?p s" by (rule shared_frame[OF placed inv x])
      then have "AARCH64_A.in_user_frame ?p s1" "AARCH64_A.in_user_frame ?p s1'" using both(1) frame unfolding AARCH64.user_mem_def by (auto split: if_splits)
      then show ?thesis using both(1) unfolding AARCH64.user_mem_def by simp
    qed
    then show "page_bytes s1 x j = page_bytes s1' x j" unfolding page_bytes_def .
  qed
qed

section \<open>Steps of the other parties\<close>

lemma same_spaces_trans:
  assumes "same_spaces s1 s2" "same_spaces s2 s3" "\<And>d. space_held s1 d \<Longrightarrow> space_held s2 d" shows "same_spaces s1 s3"
  unfolding same_spaces_def
proof (intro conjI allI impI)
  fix d assume d: "space_held s1 d"
  note one = conjunct1[OF assms(1)[unfolded same_spaces_def], rule_format, OF d]
    and two = conjunct1[OF assms(2)[unfolded same_spaces_def], rule_format, OF assms(3)[OF d]]
  show "roots s3 (number d) = roots s1 (number d)" "space_shows s3 (number d) = space_shows s1 (number d)" using one two by simp_all
  fix tcb a assume "kheap s1 (thread d) = Some (TCB tcb) \<and> tcb_vtable tcb = ArchObjectCap a"
  then obtain tcb' where "kheap s2 (thread d) = Some (TCB tcb') \<and> tcb_vtable tcb' = ArchObjectCap a" using one by blast
  then show "\<exists>tcb'. kheap s3 (thread d) = Some (TCB tcb') \<and> tcb_vtable tcb' = ArchObjectCap a" using two by blast
next
  fix i a assume "caps_of_state s1 (cn, i) = Some (ArchObjectCap a)"
  then have "caps_of_state s2 (cn, i) = Some (ArchObjectCap a)" using assms(1) unfolding same_spaces_def by blast
  then show "caps_of_state s3 (cn, i) = Some (ArchObjectCap a)" using assms(2) unfolding same_spaces_def by blast
next
  fix i x b h assume "caps_of_state s1 (cn, i) = Some (CNodeCap x b h)"
  then have "caps_of_state s2 (cn, i) = Some (CNodeCap x b h)" using assms(1) unfolding same_spaces_def by blast
  then show "caps_of_state s3 (cn, i) = Some (CNodeCap x b h)" using assms(2) unfolding same_spaces_def by blast
qed

text \<open>Neither an untrusted party nor a call of the monitor that maps nothing changes an address space.\<close>

lemma still_step_spaces:
  assumes step: "(g, g') \<in> still_steps aag U use mt" and here: "pages_in_place g access"
  shows "same_spaces (snd (fst g)) (snd (fst g'))"
proof -
  obtain tc s m e tc' s' m' e' where g: "g = ((tc, s), m, e)" "g' = ((tc', s'), m', e')" by (metis prod.exhaust)
  have go: "may_go_on aag U g" and plan: "on_plan aag U use cn bits mt (snd (fst g))" using here unfolding pages_in_place_def by blast+
  have any: "(g, g') \<in> untrusted_step aag U \<union> planned_step aag use mt" using step still_step_planned by blast
  have next': "may_go_on aag U g' \<and> on_plan aag U use cn bits mt (snd (fst g'))"
    by (rule planned_run_keeps_plan[OF _ go plan some]) (use any in blast)
  note nodes = step_nodes(2)[OF any go plan some]
  have ok: "may_run aag U s" "may_run aag U s'" and plan': "on_plan aag U use cn bits mt s" "on_plan aag U use cn bits mt s'"
    using go plan next' g by simp_all
  have old: "placed s access" using here g by (simp add: pages_in_place_def)
  have slots: "\<exists>c. caps_of_state s' (cn, i) = Some c" if "caps_of_state st (cn, i) = Some (ArchObjectCap x)" "view st = view s" for i x st
    by (rule slots_stay[OF any go plan some, unfolded g fst_conv snd_conv, OF that(1)[unfolded view_caps[OF that(2)]]])
  have machine: "same_spaces s s'" if "only_machine s s'"
  proof -
    have "kheap s' = kheap s" "arch_state s' = arch_state s" using that unfolding only_machine_def by auto
    then have "frozen (parts s) (arm_asid_table (arch_state s)) s'" by (simp add: frozen_def parts_def fun_eq_iff)
    from frozen_same_spaces[OF this] show ?thesis using machine_view_same[OF that] by (simp_all add: view_def)
  qed
  have saved: "same_spaces s s1 \<and> view s1 = view s \<and> placed s1 access" if "(r, s1) \<in> fst (save_registers tc (cur_thread s) s)" for r s1
  proof -
    have v: "view s1 = view s" by (rule saved_view[OF that])
    have "frozen (parts s) (arm_asid_table (arch_state s)) s1" by (rule use_valid[OF that saved_frozen frozen_self])
    from frozen_same_spaces[OF this] have "same_spaces s s1" using v by (simp_all add: view_def)
    then show ?thesis using v placed_same[OF old] by blast
  qed
  have two: "same_spaces s s'" if "(r, s1) \<in> fst (save_registers tc (cur_thread s) s)" "same_spaces s1 s'" for r s1
    using same_spaces_trans[OF conjunct1[OF saved[OF that(1)]] that(2)] saved[OF that(1)] unfolding placed_def by blast
  from step have "same_spaces s s'"
  proof
    assume "(g, g') \<in> untrusted_step aag U"
    from this[unfolded g] go[unfolded g(1)] show ?thesis
    proof (cases rule: step_cases)
      case (enter u ev s1 r r1)
      note v = conjunct1[OF conjunct2[OF saved[OF enter(2)]]]
      show ?thesis
        by (rule two[OF enter(2)], rule entry_same_spaces[OF enter(4,1) saved_on_plan[OF plan'(1) ok(1) enter(1,2)] plan'(2) enter(3,5)])
           (use slots[OF _ v] nodes[unfolded g, simplified] view_caps[OF v] in auto)
    next
      case (compute u uop r)
      show ?thesis by (rule machine, rule use_valid[OF compute(4) program_only_machine]) (rule only_machine_refl)
    next
      case (interrupt r)
      show ?thesis by (rule machine, rule use_valid[OF interrupt(1) irq_only_machine]) (rule only_machine_refl)
    qed
  next
    assume "(g, g') \<in> still_step aag use mt"
    then obtain uop where uop: "(((tc, s), m, e), ((tc', s'), m', e')) \<in> Step (ADT_A uop) ()"
      and mt: "ct_running s \<Longrightarrow> cur_thread s = mt"
      and entry: "\<And>ev r s1. m = KernelMode \<Longrightarrow> e = Some ev \<Longrightarrow> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)
            \<Longrightarrow> no_vcpu_active (arch_state s1)
              \<and> (ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1 \<and> \<not> changes_maps c))"
      unfolding still_step_def g by auto
    obtain u where u: "u \<in> U" using some by blast
    from uop go[unfolded g(1)] show ?thesis
    proof (cases rule: step_shape)
      case (enter ev r1 s1 r)
      note now = entry[OF enter(1,2,4)] and v = conjunct1[OF conjunct2[OF saved[OF enter(4)]]]
      note run = saved_may_run[OF ok(1) u enter(4)] saved_on_plan[OF plan'(1) ok(1) u enter(4)]
      have r: "may_run aag U s1" "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s1" "ct_running s1 \<Longrightarrow> cur_thread s1 = mt"
        using enter(3) run(1) mt by auto
      have f: "frozen (parts s1) (arm_asid_table (arch_state s1)) s'"
        by (rule monitor_entry_frozen[OF u r(1) run(2) enter(5) r(2,3) conjunct1[OF now] conjunct2[OF now] frozen_self])
      show ?thesis
        by (rule two[OF enter(4)], rule frozen_same_spaces[OF f])
           (use slots[OF _ v] nodes[unfolded g, simplified] view_caps[OF v] in auto)
    next
      case machine': machine
      show ?thesis by (rule machine[OF machine'(1)])
    qed
  qed
  then show ?thesis using g by simp
qed

lemma same_spaces_maps:
  assumes same: "same_spaces s s'" and held: "space_held s d" and inv: "invs s" "invs s'"
  shows "AARCH64.ptable_lift (thread d) s' = AARCH64.ptable_lift (thread d) s" "AARCH64.ptable_rights (thread d) s' = AARCH64.ptable_rights (thread d) s"
proof -
  obtain pt tcb y where t: "kheap s (thread d) = Some (TCB tcb)" "tcb_vtable tcb = ArchObjectCap (PageTableCap pt VSRootPT_T (Some (number d, y)))"
      "roots s (number d) = Some pt" using held unfolding space_held_def by blast
  have shows': "space_shows s' (number d) = space_shows s (number d)" "roots s' (number d) = Some pt" using same held t(3) unfolding same_spaces_def by auto
  obtain tcb' where t': "kheap s' (thread d) = Some (TCB tcb')" "tcb_vtable tcb' = ArchObjectCap (PageTableCap pt VSRootPT_T (Some (number d, y)))"
    using same held t(1,2) unfolding same_spaces_def by blast
  show "AARCH64.ptable_lift (thread d) s' = AARCH64.ptable_lift (thread d) s" "AARCH64.ptable_rights (thread d) s' = AARCH64.ptable_rights (thread d) s"
    by (rule ext, simp only: thread_view[OF inv(2) t' shows'(2)] thread_view[OF inv(1) t] shows'(1))+
qed

text \<open>
  \<open>own_apart d s\<close>: no other party owns the memory that \<open>d\<close> reads outside the shared pages, and none may write to it. The authority of the
  other parties is what l4v's policy for the state \<open>s\<close> says.
\<close>

definition own_apart :: "'d \<Rightarrow> det_state \<Rightarrow> bool" where
  "own_apart d s \<longleftrightarrow> (\<forall>pa \<in> reads_from (thread d) s. \<not> on_shared d pa \<longrightarrow> (\<forall>u. u \<noteq> label d \<longrightarrow>
     u \<noteq> pasObjectAbs aag (ptrFromPAddr pa) \<and> (u, Types.Write, pasObjectAbs aag (ptrFromPAddr pa)) \<notin> authority aag s))"

lemma frame_no_device:
  assumes "AARCH64_A.in_user_frame p s" "invs s" shows "device_state (machine_state s) p = None"
proof (rule ccontr)
  assume "device_state (machine_state s) p \<noteq> None"
  moreover have "pspace_respects_device_region s" using assms(2) by (simp add: invs_def valid_state_def valid_pspace_def)
  moreover have "p \<in> dom (user_mem s)" using assms(1) by (simp add: AARCH64.user_mem_def dom_def)
  ultimately show False unfolding pspace_respects_device_region_def by auto
qed

lemma readable_frame:
  assumes "pa \<in> reads_from t s" "invs s"
  shows "AARCH64_A.in_user_frame (ptrFromPAddr pa) s \<longleftrightarrow> device_state (machine_state s) (ptrFromPAddr pa) = None"
proof -
  obtain va where va: "AARCH64.ptable_lift t s va = Some pa" "AllowRead \<in> AARCH64.ptable_rights t s va" using assms(1) unfolding reads_from_def by blast
  have v: "valid_state s" "pspace_respects_device_region s" using assms(2) by (simp_all add: invs_def valid_state_def valid_pspace_def)
  have "AARCH64_A.in_user_frame (ptrFromPAddr pa) s \<or> in_device_frame (ptrFromPAddr pa) s"
    by (rule AARCH64.ptable_rights_imp_frame[OF v(1), of t va]) (use va in auto)
  then show ?thesis using frame_no_device[OF _ assms(2)] AARCH64.device_frame_in_device_region[OF _ v(2)] by blast
qed

text \<open>What the integrity theorem says about such memory, while the domain waits for nothing.\<close>

lemma apart_kept:
  assumes int: "integrity (for_state (running aag u) st) {} st s" and u: "u \<noteq> label d"
    and p: "\<And>w. w \<noteq> label d \<Longrightarrow> w \<noteq> pasObjectAbs aag p \<and> (w, Types.Write, pasObjectAbs aag p) \<notin> authority aag st"
    and one: "one_thread aag (label d) st" "tcb_at (thread d) st" "pasObjectAbs aag (thread d) = label d" and objs: "valid_objs st"
    and deaf: "states st (thread d) = Some y" "\<not> listening y"
  shows "underlying_memory (machine_state s) p = underlying_memory (machine_state st) p" "device_state (machine_state s) p = device_state (machine_state st) p"
proof -
  let ?aag = "for_state (running aag u) st"
  have me: "pasSubject ?aag = u" "pasObjectAbs ?aag = pasObjectAbs aag" by (simp_all add: for_state_def)
  have no: "(u, Types.Write, pasObjectAbs aag p) \<notin> state_policy (running aag u) st" "u \<noteq> pasObjectAbs aag p"
    using p[OF u] state_policy_adds_no_write[of u "pasObjectAbs aag p" "running aag u" st] by (auto simp: authority_running)
  have pol: "pasPolicy ?aag = state_policy (running aag u) st" by (simp add: for_state_def)
  have mem: "integrity_mem ?aag {u} p (tcb_states_of_state st) (tcb_states_of_state s) (auth_ipc_buffers st) {}
      (underlying_memory (machine_state st) p) (underlying_memory (machine_state s) p)"
    and dev: "integrity_device ?aag {u} p (tcb_states_of_state st) (tcb_states_of_state s)
      (device_state (machine_state st) p) (device_state (machine_state s) p)"
    using int unfolding integrity_subjects_def me(1) by blast+
  from dev show "device_state (machine_state s) p = device_state (machine_state st) p"
    by (cases rule: integrity_device.cases) (use no in \<open>auto simp: me pol\<close>)
  from mem show "underlying_memory (machine_state s) p = underlying_memory (machine_state st) p"
  proof (cases rule: integrity_mem.cases)
    case (trm_ipc t)
    have "pasObjectAbs aag t = label d" using buffer_authority[OF trm_ipc(3) objs, of aag] p by blast
    moreover obtain v where v: "tcb_states_of_state st t = Some v" "can_receive_ipc v" using trm_ipc(1) by (cases "tcb_states_of_state st t") auto
    moreover have "tcb_at t st" using v(1) by (auto simp: tcb_states_of_state_def tcb_at_def dest: get_tcb_SomeD split: option.splits)
    ultimately have t: "t = thread d" using one unfolding one_thread_def by blast
    have "v = y" using v(1) deaf(1) unfolding t by (auto simp: tcb_states_of_state_def states_def split: option.splits)
    then show ?thesis using v(2) deaf(2) by (cases y) (auto split: if_splits)
  qed (use no in \<open>auto simp: me pol\<close>)
qed

text \<open>
  A step of another untrusted party, whatever it is, leaves a domain what it has to itself. The domain must not be waiting for a message or an answer.
  If it waits, then it can be told something, and that is what the event for the answer says.
\<close>

theorem others_keep_alike:
  assumes step: "(g, g') \<in> untrusted_step aag U" and here: "pages_in_place g access" and other: "\<exists>u \<in> U. u \<noteq> label d"
    and turn: "ct_running (snd (fst g)) \<Longrightarrow> pasObjectAbs aag (cur_thread (snd (fst g))) \<noteq> label d" and idle: "thread d \<noteq> idle_thread (snd (fst g))"
    and awake: "states (snd (fst g)) (thread d) = Some y" "\<not> listening y" and apart: "own_apart d (snd (fst g))"
  shows "alike d g g'"
proof -
  let ?t = "thread d"
  obtain tc s m e where g: "g = ((tc, s), m, e)" by (metis prod.exhaust)
  obtain tc' s' m' e' where g': "g' = ((tc', s'), m', e')" by (metis prod.exhaust)
  have go: "may_go_on aag U ((tc, s), m, e)" and plan: "on_plan aag U use cn bits mt s" and placed: "placed s access"
    using here unfolding pages_in_place_def g by simp_all
  have here': "pages_in_place g' access" by (rule still_step_placed[OF _ here]) (use step in blast)
  have placed': "placed s' access" and inv': "invs s'" using here' unfolding pages_in_place_def g' by (simp_all add: may_run_def)
  have run: "may_run aag U s" using go by simp
  have inv: "invs s" using run by (simp add: may_run_def)
  obtain uop w where st: "(((tc, s), m, e), ((tc', s'), m', e')) \<in> Step (ADT_A uop) ()" and w: "w \<in> U" "ct_running s \<longrightarrow> pasObjectAbs aag (cur_thread s) = w"
    using step unfolding untrusted_step_def g g' by auto
  obtain u where u: "u \<in> U" "ct_running s \<longrightarrow> pasObjectAbs aag (cur_thread s) = u" "u \<noteq> label d" 
    using w other turn unfolding g by (cases "ct_running s") auto
  have held: "space_held s d" using placed unfolding placed_def by blast
  then have lab: "pasObjectAbs aag ?t = label d" "label d \<in> pasObjectAbs aag ` domain_cnodes use cn bits s" "\<exists>tcb. kheap s ?t = Some (TCB tcb)"
    unfolding space_held_def by auto
  from lab(3) obtain tcb where tcb: "kheap s ?t = Some (TCB tcb)" by blast
  have only: "one_thread aag (label d) s" using plan lab(2) unfolding on_plan_def by auto
  have at: "tcb_at ?t s" using tcb by (simp add: obj_at_def is_tcb)
  have notme: "\<not> (ct_running s \<and> cur_thread s = ?t)" using u(2,3) lab(1) by auto
  obtain r where r: "registers_in ?t s = Some r" using tcb by (simp add: registers_in_def get_tcb_def)
  have r1: "program_regs g ?t = Some r" using r notme unfolding program_regs_def g by auto
  have y: "states s ?t = Some y" using awake(1) unfolding g by simp
  have maps: "AARCH64.ptable_lift ?t s' = AARCH64.ptable_lift ?t s" "AARCH64.ptable_rights ?t s' = AARCH64.ptable_rights ?t s"
    using same_spaces_maps[OF still_step_spaces[OF _ here, of g', unfolded g g' fst_conv snd_conv] held inv inv'] step unfolding g g' by blast+
  have reads: "reads_from ?t s' = reads_from ?t s" unfolding reads_from_def maps ..
  define away where "away p \<longleftrightarrow> (\<forall>u. u \<noteq> label d \<longrightarrow> u \<noteq> pasObjectAbs aag p \<and> (u, Types.Write, pasObjectAbs aag p) \<notin> authority aag s)" for p
  have main: "(\<exists>r'. program_regs g' ?t = Some r' \<and> told_nothing r r') \<and> (\<forall>p. away p \<longrightarrow>
      underlying_memory (machine_state s') p = underlying_memory (machine_state s) p \<and> device_state (machine_state s') p = device_state (machine_state s) p)"
    using st go
  proof (cases rule: step_parts)
    case (enter ev r0 s1 q)
    note s1 = saved_may_run[OF run u(1) enter(3)] and keep = saved_in[OF enter(3)]
    have after: "program_regs g' ?t = registers_in ?t s'" using enter(5) unfolding program_regs_def g' by auto
    have sv: "view s1 = view s" by (rule saved_view[OF enter(3)])
    have mach: "machine_state s1 = machine_state s" using registers_saved[OF enter(3)] by auto
    have now: "states s1 ?t = Some y" unfolding keep(2) by (rule y)
    have en: "enters aag u ev s1" using u(2) s1 enter(2) by (simp add: enters_def)
    have rn: "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s1" using enter(2) s1 by simp
    note int = after_untrusted(3)[OF u(1) conjunct1[OF s1] saved_on_plan[OF plan run u(1) enter(3)] enter(4) rn en]
    have at1: "tcb_at ?t s1" using now by (auto simp: states_def tcb_at_def split: option.splits)
    have one1: "one_thread aag (label d) s1" using only sv unfolding one_thread_def by (metis same_view_caps)
    have "pas_refined (for_state (running aag u) s) s1" by (rule use_valid[OF enter(3) save_registers_refined may_run_refined[OF run u(1)]])
    from refined_authority[OF this] have auth: "authority aag s1 \<subseteq> state_policy (running aag u) s" by (simp add: authority_running)
    have less: "w \<noteq> pasObjectAbs aag p \<and> (w, Types.Write, pasObjectAbs aag p) \<notin> authority aag s1" if "away p" "w \<noteq> label d" for p w
      using that auth state_policy_adds_no_write[of w "pasObjectAbs aag p" "running aag u" s] unfolding away_def by (auto simp: authority_running)
    have regs: "\<exists>r'. registers_in ?t s' = Some r' \<and> told_nothing r r'"
    proof (cases "cur_thread s = ?t")
      case False
      have "registers_in ?t s1 = Some r" using keep(1)[of ?t] r False by simp
      from others_tell_nothing[OF int _ now this awake(2)] show ?thesis using u(3) lab(1) by (auto simp: for_state_def)
    next
      case True
      then have "ct_idle s" using notme run by (auto simp: may_run_def)
      then have "cur_thread s = idle_thread s" using inv unfolding invs_def valid_state_def only_idle_def ct_in_state_def by blast
      then show ?thesis using True idle unfolding g by simp
    qed
    have "invs s1" using s1 by (simp add: may_run_def)
    then have objs: "valid_objs s1" by (rule invs_valid_objs)
    have "underlying_memory (machine_state s') p = underlying_memory (machine_state s) p \<and> device_state (machine_state s') p = device_state (machine_state s) p"
      if "away p" for p
      using apart_kept[OF int u(3) less[OF that] one1 at1 lab(1) objs now awake(2)] unfolding mach by (intro conjI)
    then show ?thesis unfolding after using regs by blast
  next
    case (compute ev)
    note m = machine_parts[OF compute(3)] running_machine[OF compute(3)]
    have cur: "cur_thread s \<noteq> ?t" using notme compute(1) by blast
    have "program_regs g' ?t = Some r" using m r cur unfolding program_regs_def g' by simp
    have int: "integrity (for_state (running aag u) s) {} s s'"
      by (rule program_step_integrity[OF run u(1) _ compute(2)]) (use u(2) compute(1) in blast)
    have "underlying_memory (machine_state s') p = underlying_memory (machine_state s) p \<and> device_state (machine_state s') p = device_state (machine_state s) p"
      if "away p" for p
    proof -
      have less: "w \<noteq> pasObjectAbs aag p \<and> (w, Types.Write, pasObjectAbs aag p) \<notin> authority aag s" if "w \<noteq> label d" for w
        using \<open>away p\<close> that unfolding away_def by blast
      show ?thesis by (intro conjI apart_kept[OF int u(3) less only at lab(1) invs_valid_objs[OF inv] y awake(2)])
    qed
    then show ?thesis using \<open>program_regs g' ?t = Some r\<close> told_nothing_refl by blast
  next
    case (look irq)
    note m = machine_parts[OF look(2)] running_machine[OF look(2)]
    have "program_regs g' ?t = Some r" using m r notme unfolding program_regs_def g' by auto
    moreover have "underlying_memory (machine_state s') = underlying_memory (machine_state s)" using irq_may_run[OF run look(1)] by blast
    moreover have "check_active_irq \<lbrace>\<lambda>s :: det_state. device_state (machine_state s) = D\<rbrace>" for D
      unfolding check_active_irq_def by (wpsimp wp: getActiveIRQ_wp simp: irq_state_independent_A_def)
    from use_valid[OF look(1) this refl] have "device_state (machine_state s') = device_state (machine_state s)" .
    ultimately show ?thesis by auto
  qed
  have "own_alike d s s'"
    unfolding own_alike_def maps
  proof (intro conjI ballI refl)
    fix pa assume pa: "pa \<in> reads_from ?t s"
    let ?p = "ptrFromPAddr pa"
    note f = readable_frame[OF pa inv] readable_frame[OF pa[folded reads] inv']
    have "device_state (machine_state s) ?p = device_state (machine_state s') ?p \<and> (\<not> on_shared d pa \<longrightarrow> underlying_memory (machine_state s) ?p = underlying_memory (machine_state s') ?p)"
    proof (cases "on_shared d pa")
      case False
      then have "away ?p" using apart pa unfolding own_apart_def away_def g by simp
      then show ?thesis using main by simp
    next
      case True
      then obtain x where x: "(x, d) \<in> shared" "pa && ~~ mask pageBits = AARCH64.addrFromPPtr (page x)" unfolding on_shared_def by blast
      let ?i = "ucast pa :: 12 word"
      have "pa = AARCH64.addrFromPPtr (page x) + (pa && mask pageBits)" using x(2) by (metis word_plus_and_or_coroll2 add.commute)
      moreover have "pa && mask pageBits = ucast ?i" by (rule word_eqI) (auto simp: word_size nth_ucast pageBits_def word_ao_nth)
      ultimately have "pa = AARCH64.addrFromPPtr (page x) + ucast ?i" by simp
      then have p: "?p = page x + ucast ?i" unfolding AARCH64.addrFromPPtr_def ptrFromPAddr_def by (rule across)
      have "device_state (machine_state s) ?p = None" "device_state (machine_state s') ?p = None"
        unfolding p using frame_no_device[OF shared_frame[OF placed inv x(1)] inv] frame_no_device[OF shared_frame[OF placed' inv' x(1)] inv'] by blast+
      then show ?thesis using True by simp
    qed
    then show "device_state (machine_state s) ?p = device_state (machine_state s') ?p" "AARCH64_A.in_user_frame ?p s = AARCH64_A.in_user_frame ?p s'"
      "\<not> on_shared d pa \<longrightarrow> user_mem s ?p = user_mem s' ?p"
      using f unfolding AARCH64.user_mem_def by auto
  qed
  then show ?thesis unfolding alike_def using r1 main told_nothing_place by (auto simp: g g')
qed

end

end
