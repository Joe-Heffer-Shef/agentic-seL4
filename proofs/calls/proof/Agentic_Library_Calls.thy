(*
 * The part of seL4's library that the monitor uses passes on what it is asked: each function
 * enters the kernel once, with the registers and the message buffer that its call stands for.
 *)

theory Agentic_Library_Calls
  imports Agentic_seL4_Platform_C.Agentic_Library_C
begin

text \<open>Small facts about memory.\<close>

lemma h_val_same: 
  fixes p :: "'a :: mem_type ptr"
  shows "(\<And>a. a \<in> ptr_span p \<Longrightarrow> m a = m' a) \<Longrightarrow> h_val m p = h_val m' p"
  unfolding h_val_def by (rule arg_cong[where f=from_bytes], rule heap_list_h_eq2) auto

lemma places: "(\<forall>i < n. Q i) = (\<forall>i \<in> set [0..<n]. Q i)" by auto

lemma carried:
  assumes "\<forall>a. a \<notin> A \<longrightarrow> m' a = m a" "A \<inter> B = {}" "\<forall>a \<in> B. m a = m0 a"
  shows "\<forall>a \<in> B. m' a = m0 a"
  using assms by (metis IntI emptyE)

context libsel4_global_addresses begin

section \<open>What an entry leaves behind\<close>

text \<open>\<open>after s e t\<close>: from \<open>s\<close> to \<open>t\<close> there was one entry, \<open>e\<close>, and the message buffer is where it was.\<close>

definition after :: "globals \<Rightarrow> kernel_entry \<Rightarrow> globals \<Rightarrow> bool" where
  "after s e t \<longleftrightarrow> phantom_machine_state_' t = phantom_machine_state_' s @ [e] \<and> sel4_ipc_buffer_' t = sel4_ipc_buffer_' s"

lemma after_memory [simp]: "after s e (t_hrs_'_update h t) = after s e t" "after (t_hrs_'_update h s) e t = after s e t"
  unfolding after_def by simp_all

section \<open>Local variables on the stack\<close>

text \<open>
  The library passes the addresses of its local variables. AutoCorres2 gives each a free place on
  the stack. These rules name what a proof needs to know about that place.
\<close>

lemma with_local:
  fixes f :: "'a :: {mem_type, stack_type} ptr \<Rightarrow> _"
  assumes f: "\<And>p m d v. [v] \<in> init s \<Longrightarrow> c_guard p \<Longrightarrow> h_val m p = v
      \<Longrightarrow> (\<forall>a. a \<notin> ptr_span p \<longrightarrow> m a = hrs_mem (t_hrs_' s) a)
      \<Longrightarrow> ptr_span p \<subseteq> stack_free (hrs_htd (t_hrs_' s))
      \<Longrightarrow> stack_free d = stack_free (hrs_htd (t_hrs_' s)) - ptr_span p
      \<Longrightarrow> f p \<bullet> (t_hrs_'_update (\<lambda>_. (m, d)) s) \<lbrace>Q\<rbrace>"
    and Q: "\<And>r t h. Q r t \<Longrightarrow> Q r (t_hrs_'_update h t)"
  shows "globals.with_fresh_stack_ptr 1 init f \<bullet> s \<lbrace>Q\<rbrace>"
  unfolding globals.with_fresh_stack_ptr_def on_exit_def
  apply runs_to_vcg
  subgoal premises p for v d vs bs
  proof -
    obtain w where w: "vs = [w]" "[w] \<in> init s" using p(2,3) by (cases vs) auto
    let ?m = "heap_update_padding v w (take (size_of TYPE('a)) bs) (hrs_mem (t_hrs_' s))"
    have "t_hrs_'_update (hrs_mem_update (heap_update_padding v (vs ! 0) (take (size_of TYPE('a)) bs)) \<circ> hrs_htd_update (\<lambda>_. d)) s
        = t_hrs_'_update (\<lambda>_. (?m, d)) s"
      by (simp add: w hrs_mem_update_def hrs_htd_update_def hrs_mem_def comp_def split_def)
    moreover have "f v \<bullet> (t_hrs_'_update (\<lambda>_. (?m, d)) s) \<lbrace>Q\<rbrace>"
    proof (rule f[OF w(2)])
      show "c_guard v" using p(1) by (rule stack_allocs_cases) simp
      show "h_val ?m v = w" by (rule h_val_heap_update_padding) (simp add: p(4))
      show "\<forall>a. a \<notin> ptr_span v \<longrightarrow> ?m a = hrs_mem (t_hrs_' s) a"
        unfolding heap_update_padding_def using p(4) by (simp add: heap_update_nmem_same)
      show "ptr_span v \<subseteq> stack_free (hrs_htd (t_hrs_' s))"
        using stack_allocs_stack_subset_stack_free[OF p(1)] by simp
      show "stack_free d = stack_free (hrs_htd (t_hrs_' s)) - ptr_span v"
        using stack_free_stack_allocs[OF p(1)] by simp
    qed
    ultimately show ?thesis
      apply simp
      apply (erule runs_to_weaken)
      apply (auto simp: runs_to_iff split: exception_or_result_splits intro!: Q Ex_list_of_length)
      done
  qed
  done

section \<open>The functions that enter the kernel\<close>

lemma kernel [runs_to_vcg]:
  "enter_kernel' n a b c d e f \<bullet> s \<lbrace>\<lambda>Res _ t. \<exists>mem. t = t_hrs_'_update (hrs_mem_update (\<lambda>_. mem))
     (phantom_machine_state_'_update (\<lambda>es. es @ [Entry n [a, b, c, d, e, f] (hrs_mem (t_hrs_' s))]) s)\<rbrace>"
  "any_register' \<bullet> s \<lbrace>\<lambda>Res r t. t = s\<rbrace>"
  "returned_register' \<bullet> s \<lbrace>\<lambda>Res r t. t = s\<rbrace>"
  unfolding enter_kernel'_def any_register'_def returned_register'_def by (auto simp: runs_to_iff)

lemma send_null [runs_to_vcg]:
  "arm_sys_send_null' n a b \<bullet> s \<lbrace>\<lambda>Res r t. \<exists>c d e f. after s (Entry n [a, b, c, d, e, f] (hrs_mem (t_hrs_' s))) t\<rbrace>"
  unfolding arm_sys_send_null'_def after_def by (runs_to_vcg; auto)

lemma send_nothing [runs_to_vcg]:
  "arm_sys_null' n \<bullet> s \<lbrace>\<lambda>Res r t. \<exists>a b c d e f. after s (Entry n [a, b, c, d, e, f] (hrs_mem (t_hrs_' s))) t\<rbrace>"
  unfolding arm_sys_null'_def after_def by (runs_to_vcg; auto)

lemma receive [runs_to_vcg]:
  "c_guard p0 \<Longrightarrow> c_guard p1 \<Longrightarrow> c_guard p2 \<Longrightarrow> c_guard p3 \<Longrightarrow> c_guard p4 \<Longrightarrow> c_guard p5
   \<Longrightarrow> arm_sys_recv' n a p0 p1 p2 p3 p4 p5 r \<bullet> s
     \<lbrace>\<lambda>Res r t. \<exists>b c d e f. after s (Entry n [a, b, c, d, e, f] (hrs_mem (t_hrs_' s))) t\<rbrace>"
  unfolding arm_sys_recv'_def by (runs_to_vcg; auto simp: after_def)

lemma send_and_receive [runs_to_vcg]:
  "c_guard p0 \<Longrightarrow> c_guard p1 \<Longrightarrow> c_guard p2 \<Longrightarrow> c_guard p3 \<Longrightarrow> c_guard p4 \<Longrightarrow> c_guard p5
   \<Longrightarrow> arm_sys_send_recv' n a p0 b p1 p2 p3 p4 p5 r \<bullet> s
     \<lbrace>\<lambda>Res r t. after s (Entry n [a, b, h_val (hrs_mem (t_hrs_' s)) p2, h_val (hrs_mem (t_hrs_' s)) p3,
         h_val (hrs_mem (t_hrs_' s)) p4, h_val (hrs_mem (t_hrs_' s)) p5] (hrs_mem (t_hrs_' s))) t\<rbrace>"
  unfolding arm_sys_send_recv'_def by (runs_to_vcg; auto simp: after_def)

text \<open>
  \<open>ready s\<close> is what each result assumes: the library's pointer to the message buffer is valid, and
  the buffer is not in the free part of the stack.
\<close>

definition ready :: "globals \<Rightarrow> bool" where
  "ready s \<longleftrightarrow> c_guard (sel4_ipc_buffer_' s) \<and> ptr_span (sel4_ipc_buffer_' s) \<inter> stack_free (hrs_htd (t_hrs_' s)) = {}"

lemma set_mr [runs_to_vcg]:
  "0 \<le> i \<Longrightarrow> i < 120 \<Longrightarrow> c_guard (sel4_ipc_buffer_' s) \<Longrightarrow> seL4_SetMR' i v \<bullet> s \<lbrace>\<lambda>Res r t.
     t = t_hrs_'_update (\<lambda>a. hrs_mem_update (heap_update (sel4_ipc_buffer_' s)
        (msg_C_update (\<lambda>a. Arrays.update a (nat i) v) (h_val (hrs_mem a) (sel4_ipc_buffer_' s)))) a) s\<rbrace>"
  unfolding seL4_SetMR'_def seL4_GetIPCBuffer'_def by runs_to_vcg

lemma set_cap [runs_to_vcg]:
  "0 \<le> i \<Longrightarrow> i < 3 \<Longrightarrow> c_guard (sel4_ipc_buffer_' s) \<Longrightarrow> seL4_SetCap' i v \<bullet> s \<lbrace>\<lambda>Res r t.
     t = t_hrs_'_update (\<lambda>a. hrs_mem_update (heap_update (sel4_ipc_buffer_' s)
        (caps_or_badges_C_update (\<lambda>a. Arrays.update a (nat i) v) (h_val (hrs_mem a) (sel4_ipc_buffer_' s)))) a) s\<rbrace>"
  unfolding seL4_SetCap'_def seL4_GetIPCBuffer'_def by runs_to_vcg

lemma get_mr [runs_to_vcg]:
  "0 \<le> i \<Longrightarrow> i < 120 \<Longrightarrow> c_guard (sel4_ipc_buffer_' s) \<Longrightarrow> seL4_GetMR' i \<bullet> s \<lbrace>\<lambda>Res r t. t = s\<rbrace>"
  unfolding seL4_GetMR'_def seL4_GetIPCBuffer'_def by runs_to_vcg

lemma info [runs_to_vcg]:
  "seL4_MessageInfo_new' a b c d \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> seL4_MessageInfo_C.words_C r.[0] =
     ((a && 0xFFFFFFFFFFFFF) << 12) || ((b && 7) << 9) || ((c && 3) << 7) || (d && 0x7F)\<rbrace>"
  "seL4_MessageInfo_get_label' i \<bullet> s \<lbrace>\<lambda>Res r t. t = s\<rbrace>"
  "seL4_MessageInfo_get_length' i \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> r = (seL4_MessageInfo_C.words_C i.[0] && 0x7F)\<rbrace>"
  unfolding seL4_MessageInfo_new'_def seL4_MessageInfo_get_label'_def seL4_MessageInfo_get_length'_def
  by (auto simp: runs_to_iff fupdate_def word_bw_assocs)

text \<open>The words of the message buffer, as C and as the kernel see them.\<close>

lemma h_val_word: "h_val m (p :: 64 word ptr) = word_in m (ptr_val p)"
proof -
  have "rev (heap_list m 8 (ptr_val p)) = map (\<lambda>i. m (ptr_val p + (7 - word_of_int i))) [0..7]"
    by (simp add: upto_rec1 numeral_eq_Suc add.assoc)
  then show ?thesis by (simp add: h_val_def word_in_def from_bytes_def typ_info_word)
qed

lemma buffer_words:
  fixes b :: "seL4_IPCBuffer__C ptr"
  shows "i < 120 \<Longrightarrow> nth_word m (ptr_val b) (i + 1) = msg_C (h_val m b).[i]"
    and "i < 3 \<Longrightarrow> nth_word m (ptr_val b) (122 + i) = caps_or_badges_C (h_val m b).[i]"
proof -
  have msg: "msg_C (h_val m b) = h_val m (PTR(64 word[120]) &(b\<rightarrow>[''msg_C'']))"
    by (rule h_val_field_from_root[symmetric, OF seL4_IPCBuffer__C_msg_C_fl]) (simp add: fg_cons_def)
  have caps: "caps_or_badges_C (h_val m b) = h_val m (PTR(64 word[3]) &(b\<rightarrow>[''caps_or_badges_C'']))"
    by (rule h_val_field_from_root[symmetric, OF seL4_IPCBuffer__C_caps_or_badges_C_fl]) (simp add: fg_cons_def)
  show "i < 120 \<Longrightarrow> nth_word m (ptr_val b) (i + 1) = msg_C (h_val m b).[i]"
    unfolding msg by (simp add: heap_access_Array_element h_val_word nth_word_def field_lvalue_def field_offset_def ptr_add_def algebra_simps)
  show "i < 3 \<Longrightarrow> nth_word m (ptr_val b) (122 + i) = caps_or_badges_C (h_val m b).[i]"
    unfolding caps by (simp add: heap_access_Array_element h_val_word nth_word_def field_lvalue_def field_offset_def ptr_add_def algebra_simps)
qed

abbreviation mem :: "globals \<Rightarrow> 64 word \<Rightarrow> 8 word" where "mem s \<equiv> hrs_mem (t_hrs_' s)"
abbreviation unused :: "globals \<Rightarrow> 64 word set" where "unused s \<equiv> stack_free (hrs_htd (t_hrs_' s))"

lemma new_local:
  fixes f :: "'a :: {mem_type, stack_type} ptr \<Rightarrow> _"
  assumes R: "R \<inter> unused s = {}"
    and Q: "\<And>r t h. Q r t \<Longrightarrow> Q r (t_hrs_'_update h t)"
    and f: "\<And>p u. c_guard p \<Longrightarrow> [h_val (mem u) p] \<in> init s \<Longrightarrow> ptr_span p \<inter> R = {}
      \<Longrightarrow> (ptr_span p \<union> R) \<inter> unused u = {} \<Longrightarrow> \<forall>a \<in> R. mem u a = mem s a
      \<Longrightarrow> phantom_machine_state_' u = phantom_machine_state_' s \<Longrightarrow> sel4_ipc_buffer_' u = sel4_ipc_buffer_' s
      \<Longrightarrow> f p \<bullet> u \<lbrace>Q\<rbrace>"
  shows "globals.with_fresh_stack_ptr 1 init f \<bullet> s \<lbrace>Q\<rbrace>"
  apply (rule with_local)
   apply (rule f)
         apply (use R in \<open>auto simp: hrs_mem_def hrs_htd_def\<close>)[7]
  apply (rule Q, assumption)
  done

text \<open>One step of \<open>seL4_CallWithMRs\<close>: it reads an argument if the message has that many.\<close>

lemma load_then:
  assumes "c_guard (p :: 64 word ptr)" "c_guard (q :: 64 word ptr)"
    and rest: "\<And>u. (k < seL4_MessageInfo_C.words_C i.[0] && 0x7F \<Longrightarrow> h_val (mem u) q = h_val (mem s) p)
      \<Longrightarrow> (\<forall>a. a \<notin> ptr_span q \<longrightarrow> mem u a = mem s a) \<Longrightarrow> unused u = unused s
      \<Longrightarrow> phantom_machine_state_' u = phantom_machine_state_' s \<Longrightarrow> sel4_ipc_buffer_' u = sel4_ipc_buffer_' s
      \<Longrightarrow> rest () \<bullet> u \<lbrace>Q\<rbrace>"
  shows "do {
      r \<leftarrow> condition (\<lambda>_. p \<noteq> NULL) (do { n \<leftarrow> seL4_MessageInfo_get_length' i; return (if k < n then 1 else 0) }) (return 0);
      x \<leftarrow> unless (r = (0 :: int)) (do {
        _ \<leftarrow> guard (\<lambda>_. c_guard q); _ \<leftarrow> guard (\<lambda>_. c_guard p);
        modify (t_hrs_'_update (\<lambda>a. hrs_mem_update (heap_update q (h_val (hrs_mem a) p)) a)) });
      rest x } \<bullet> s \<lbrace>Q\<rbrace>"
proof -
  have other: "heap_update q v m a = m a" if "a \<notin> ptr_span q" for v m a
    using that by (simp add: heap_update_def heap_update_nmem_same)
  show ?thesis
    apply runs_to_vcg
    subgoal by (rule assms(2))
    subgoal by (rule assms(1))
    subgoal by (rule rest) (auto simp: hrs_mem_update h_val_heap_update other)
    subgoal by (rule rest) auto
    subgoal using assms(1) by simp
    done
qed

lemma words_guard: "c_guard (q :: seL4_MessageInfo_C ptr) \<Longrightarrow> c_guard (PTR(64 word) &(q\<rightarrow>[''words_C'', []]))"
proof -
  have "&(q\<rightarrow>[''words_C''] @ [replicate 0 CHR ''1'']) = &(PTR(64 word[1]) &(q\<rightarrow>[''words_C''])\<rightarrow>[replicate 0 CHR ''1''])"
    apply (rule field_lvalue_append[symmetric])
     apply (rule seL4_MessageInfo_C_words_C_fl_ti)
     apply (simp add: typ_uinfo_t_def export_tag_adjust_ti fg_cons_def)
    apply (rule field_ti_array, simp)
    done
  also have "\<dots> = &(q\<rightarrow>[''words_C''])" by (subst field_lvalue_array_index) simp_all
  finally have "&(q\<rightarrow>[''words_C'', []]) = &(q\<rightarrow>[''words_C''])" by simp
  moreover assume "c_guard q"
  then have "c_guard (PTR(64 word) &(q\<rightarrow>[''words_C'']))"
    apply -
    apply (rule c_guard_array_field[where 'c=1])
    apply assumption
    apply (rule seL4_MessageInfo_C_words_C_fl_ti)
    apply (simp add: typ_uinfo_t_def export_tag_adjust_ti fg_cons_def)
    done
  ultimately show ?thesis by simp
qed

text \<open>The function behind most calls passes on the registers that it is given, and the buffer.\<close>

lemma call_passes [runs_to_vcg]:
  assumes guards: "c_guard p0" "c_guard p1" "c_guard p2" "c_guard p3"
    and out: "(ptr_span p0 \<union> ptr_span p1 \<union> ptr_span p2 \<union> ptr_span p3 \<union> ptr_span (sel4_ipc_buffer_' s)) \<inter> unused s = {}"
  shows "seL4_CallWithMRs' a i p0 p1 p2 p3 \<bullet> s \<lbrace>\<lambda>Res r t. \<exists>x0 x1 x2 x3 m.
     after s (Entry (- 1) [a, seL4_MessageInfo_C.words_C i.[0], x0, x1, x2, x3] m) t
     \<and> (let len = seL4_MessageInfo_C.words_C i.[0] && 0x7F in
        (0 < len \<longrightarrow> x0 = h_val (mem s) p0) \<and> (1 < len \<longrightarrow> x1 = h_val (mem s) p1)
      \<and> (2 < len \<longrightarrow> x2 = h_val (mem s) p2) \<and> (3 < len \<longrightarrow> x3 = h_val (mem s) p3))
     \<and> h_val m (sel4_ipc_buffer_' s) = h_val (mem s) (sel4_ipc_buffer_' s)\<rbrace>"
  (is "_ \<bullet> _ \<lbrace>?Q\<rbrace>")
proof -
  have there: "p0 \<noteq> NULL" "p1 \<noteq> NULL" "p2 \<noteq> NULL" "p3 \<noteq> NULL" using guards by auto
  let ?len = "seL4_MessageInfo_C.words_C i.[0] && 0x7F"
  show ?thesis
  unfolding seL4_CallWithMRs'_def
proof (rule new_local[OF out], goal_cases M0 L0)
  case (L0 q0 s0)
  show ?case
  proof (rule new_local[OF L0(4)], goal_cases M1 L1)
    case (L1 q1 s1)
    show ?case
    proof (rule new_local[OF L1(4)], goal_cases M2 L2)
      case (L2 q2 s2)
      show ?case
      proof (rule new_local[OF L2(4)], goal_cases M3 L3)
        case (L3 q3 s3)
        show ?case
        proof (rule new_local[OF L3(4)], goal_cases M4 L4)
          case (L4 q4 s4)
          show ?case
          proof (rule new_local[OF L4(4)], goal_cases M5 L5)
            case (L5 q5 s5)
            show ?case
              apply (rule load_then[OF guards(1) L2(1)])
              apply (rule load_then[OF guards(2) L3(1)])
              apply (rule load_then[OF guards(3) L4(1)])
              apply (rule load_then[OF guards(4) L5(1)])
              subgoal premises p for u1 u2 u3 u4
              proof -
                let ?R = "ptr_span p0 \<union> ptr_span p1 \<union> ptr_span p2 \<union> ptr_span p3 \<union> ptr_span (sel4_ipc_buffer_' s)"
                note apart = L0(3) L1(3) L2(3) L3(3) L4(3) L5(3)
                have apart': "ptr_span q2 \<inter> ?R = {}" "ptr_span q3 \<inter> ?R = {}" "ptr_span q4 \<inter> ?R = {}" "ptr_span q5 \<inter> ?R = {}"
                    "ptr_span q2 \<inter> ptr_span q0 = {}" "ptr_span q3 \<inter> ptr_span q0 = {}" "ptr_span q4 \<inter> ptr_span q0 = {}" "ptr_span q5 \<inter> ptr_span q0 = {}"
                    "ptr_span q3 \<inter> ptr_span q2 = {}" "ptr_span q4 \<inter> ptr_span q2 = {}" "ptr_span q5 \<inter> ptr_span q2 = {}"
                    "ptr_span q4 \<inter> ptr_span q3 = {}" "ptr_span q5 \<inter> ptr_span q3 = {}" "ptr_span q5 \<inter> ptr_span q4 = {}"
                  using apart unfolding Int_Un_distrib Un_empty by simp_all
                have start: "\<forall>a \<in> ?R. mem s5 a = mem s a" "\<forall>a \<in> ptr_span q0. mem s5 a = mem s0 a"
                  using L0(5) L1(5) L2(5) L3(5) L4(5) L5(5) by simp_all
                note on1 = carried[OF p(2) apart'(1) start(1)]
                note on2 = carried[OF p(7) apart'(2) on1]
                note on3 = carried[OF p(12) apart'(3) on2]
                note on4 = carried[OF p(17) apart'(4) on3]
                note own0 = carried[OF p(17) apart'(8) carried[OF p(12) apart'(7) carried[OF p(7) apart'(6)
                      carried[OF p(2) apart'(5) start(2)]]]]
                have own2: "\<forall>a \<in> ptr_span q2. mem u4 a = mem u1 a"
                  by (rule carried[OF p(17) apart'(11) carried[OF p(12) apart'(10) carried[OF p(7) apart'(9)]]]) simp
                have own3: "\<forall>a \<in> ptr_span q3. mem u4 a = mem u2 a"
                  by (rule carried[OF p(17) apart'(13) carried[OF p(12) apart'(12)]]) simp
                have own4: "\<forall>a \<in> ptr_span q4. mem u4 a = mem u3 a"
                  by (rule carried[OF p(17) apart'(14)]) simp
                have dest: "h_val (mem u4) q0 = a"
                  using h_val_same[of q0 "mem u4" "mem s0"] own0 L0(2) by simp
                have regs: "0 < ?len \<Longrightarrow> h_val (mem u4) q2 = h_val (mem s) p0" "1 < ?len \<Longrightarrow> h_val (mem u4) q3 = h_val (mem s) p1"
                    "2 < ?len \<Longrightarrow> h_val (mem u4) q4 = h_val (mem s) p2" "3 < ?len \<Longrightarrow> h_val (mem u4) q5 = h_val (mem s) p3"
                  using h_val_same[of q2 "mem u4" "mem u1"] h_val_same[of q3 "mem u4" "mem u2"] h_val_same[of q4 "mem u4" "mem u3"]
                    h_val_same[of p0 "mem s5" "mem s"] h_val_same[of p1 "mem u1" "mem s"]
                    h_val_same[of p2 "mem u2" "mem s"] h_val_same[of p3 "mem u3" "mem s"]
                    own2 own3 own4 start on1 on2 on3 p(1,6,11,16) by simp_all
                have buf: "h_val (mem u4) (sel4_ipc_buffer_' s) = h_val (mem s) (sel4_ipc_buffer_' s)"
                  using on4 by (intro h_val_same) simp
                have same: "after u4 e t = after s e t" for e t
                  using p(4,5,9,10,14,15,19,20) L0(6,7) L1(6,7) L2(6,7) L3(6,7) L4(6,7) L5(6,7) by (simp add: after_def)
                show ?thesis
                  apply (simp add: there)
                  apply runs_to_vcg
                  using L0(1) L1(1) L2(1) L3(1) L4(1) L5(1) guards
                                  apply (simp_all add: words_guard)
                  using dest regs buf by (auto simp: same Let_def seL4_SysCall_def intro!: exI)
              qed
              done
          qed simp
        qed simp
      qed simp
    qed simp
  qed simp
qed simp
qed

lemma four_locals:
  fixes f :: "64 word ptr \<Rightarrow> 64 word ptr \<Rightarrow> 64 word ptr \<Rightarrow> 64 word ptr \<Rightarrow> _"
  assumes ready: "ready s" and Q: "\<And>r t h. Q r t \<Longrightarrow> Q r (t_hrs_'_update h t)"
    and f: "\<And>p0 p1 p2 p3 u. c_guard p0 \<Longrightarrow> c_guard p1 \<Longrightarrow> c_guard p2 \<Longrightarrow> c_guard p3
      \<Longrightarrow> (ptr_span p0 \<union> ptr_span p1 \<union> ptr_span p2 \<union> ptr_span p3 \<union> ptr_span (sel4_ipc_buffer_' s)) \<inter> unused u = {}
      \<Longrightarrow> ptr_span p1 \<inter> ptr_span p0 = {} \<Longrightarrow> ptr_span p2 \<inter> ptr_span p0 = {} \<Longrightarrow> ptr_span p2 \<inter> ptr_span p1 = {}
      \<Longrightarrow> ptr_span p3 \<inter> ptr_span p0 = {} \<Longrightarrow> ptr_span p3 \<inter> ptr_span p1 = {} \<Longrightarrow> ptr_span p3 \<inter> ptr_span p2 = {}
      \<Longrightarrow> ptr_span p0 \<inter> ptr_span (sel4_ipc_buffer_' s) = {} \<Longrightarrow> ptr_span p1 \<inter> ptr_span (sel4_ipc_buffer_' s) = {}
      \<Longrightarrow> ptr_span p2 \<inter> ptr_span (sel4_ipc_buffer_' s) = {} \<Longrightarrow> ptr_span p3 \<inter> ptr_span (sel4_ipc_buffer_' s) = {}
      \<Longrightarrow> phantom_machine_state_' u = phantom_machine_state_' s \<Longrightarrow> sel4_ipc_buffer_' u = sel4_ipc_buffer_' s
      \<Longrightarrow> f p0 p1 p2 p3 \<bullet> u \<lbrace>Q\<rbrace>"
  shows "globals.with_fresh_stack_ptr 1 (\<lambda>_. UNIV) (\<lambda>p0. globals.with_fresh_stack_ptr 1 (\<lambda>_. UNIV)
    (\<lambda>p1. globals.with_fresh_stack_ptr 1 (\<lambda>_. UNIV) (\<lambda>p2. globals.with_fresh_stack_ptr 1 (\<lambda>_. UNIV)
      (\<lambda>p3. f p0 p1 p2 p3)))) \<bullet> s \<lbrace>Q\<rbrace>"
proof (rule new_local[OF ready[unfolded ready_def, THEN conjunct2]], goal_cases M0 L0)
  case (L0 p0 s0)
  show ?case
  proof (rule new_local[OF L0(4)], goal_cases M1 L1)
    case (L1 p1 s1)
    show ?case
    proof (rule new_local[OF L1(4)], goal_cases M2 L2)
      case (L2 p2 s2)
      show ?case
      proof (rule new_local[OF L2(4)], goal_cases M3 L3)
        case (L3 p3 s3)
        note apart = L0(3) L1(3) L2(3) L3(3)
        show ?case
        proof (rule f[OF L0(1) L1(1) L2(1) L3(1)])
          show "(ptr_span p0 \<union> ptr_span p1 \<union> ptr_span p2 \<union> ptr_span p3 \<union> ptr_span (sel4_ipc_buffer_' s)) \<inter> unused s3 = {}"
            using L3(4) by (simp add: Int_Un_distrib2)
        qed (use apart L0(6,7) L1(6,7) L2(6,7) L3(6,7) in \<open>simp_all add: Int_Un_distrib\<close>)
      qed (rule Q)
    qed (rule Q)
  qed (rule Q)
qed (rule Q)

section \<open>Each call of the monitor\<close>

text \<open>
  \<open>enters_with c s t\<close>: from \<open>s\<close> to \<open>t\<close> the code entered the kernel exactly once, and handed over the
  call \<open>c\<close>. Each result also says that the function does nothing undefined in C.
\<close>

definition enters_with :: "kernel_call \<Rightarrow> globals \<Rightarrow> globals \<Rightarrow> bool" where
  "enters_with c s t \<longleftrightarrow> (\<exists>e. after s e t \<and> passes_on c (ptr_val (sel4_ipc_buffer_' s)) e)"

lemma enters_memory [simp]: "enters_with c s t \<Longrightarrow> enters_with c s (t_hrs_'_update h t)"
  by (auto simp: enters_with_def)

lemma buffer_places:
  fixes b :: "seL4_IPCBuffer__C ptr"
  shows "nth_word m (ptr_val b) (Suc (Suc (Suc (Suc (Suc 0))))) = msg_C (h_val m b).[4]"
    "nth_word m (ptr_val b) (Suc (Suc (Suc (Suc (Suc (Suc 0)))))) = msg_C (h_val m b).[5]"
    "nth_word m (ptr_val b) 122 = caps_or_badges_C (h_val m b).[0]"
  using buffer_words(1)[of 4 m b] buffer_words(1)[of 5 m b] buffer_words(2)[of 0 m b] by (simp_all add: eval_nat_numeral)

lemma byte_mask [simp]: "UCAST(8 \<rightarrow> 64) x && 0xFF = UCAST(8 \<rightarrow> 64) x"
  using and_mask_eq_iff_le_mask[of "UCAST(8 \<rightarrow> 64) x" 8] by (simp add: mask_eq_exp_minus_1 word_le_nat_alt unat_ucast_upcast is_up less_Suc_eq_le[symmetric] unsigned_less[of x, simplified])

lemmas message = passes_on_def message_word_def places upt_rec_numeral buffer_places
  h_val_heap_update h_val_update_regions_disjoint Int_commute

theorem signal_passes: "seL4_Signal' n \<bullet> s \<lbrace>\<lambda>_ t. enters_with (Signal n) s t\<rbrace>"
  unfolding seL4_Signal'_def
  apply runs_to_vcg
  by (auto simp: enters_with_def after_def passes_on_def message_word_def seL4_SysSend_def)

theorem yield_passes: "seL4_Yield' \<bullet> s \<lbrace>\<lambda>_ t. enters_with Yield s t\<rbrace>"
  unfolding seL4_Yield'_def
  apply runs_to_vcg
  by (auto simp: enters_with_def after_def passes_on_def seL4_SysYield_def)

theorem mint_passes:
  assumes "ready s"
  shows "seL4_CNode_Mint' root i depth from j d rights badge \<bullet> s \<lbrace>\<lambda>_ t. enters_with (Mint root i depth from j d (seL4_CapRights_C.words_C rights.[0]) badge) s t\<rbrace>"
  unfolding seL4_CNode_Mint'_def
  apply runs_to_vcg
  apply (rule four_locals[OF assms])
  apply simp
  apply runs_to_vcg
  using assms
  apply (simp_all add: ready_def enters_with_def after_def hrs_mem_update CNodeMint_def)
  apply (simp_all add: message del: set_upt)?
  done

theorem copy_passes:
  assumes "ready s"
  shows "seL4_CNode_Copy' root i depth from j d rights \<bullet> s \<lbrace>\<lambda>_ t. enters_with (Copy root i depth from j d (seL4_CapRights_C.words_C rights.[0])) s t\<rbrace>"
  unfolding seL4_CNode_Copy'_def
  apply runs_to_vcg
  apply (rule four_locals[OF assms])
  apply simp
  apply runs_to_vcg
  using assms
  apply (simp_all add: ready_def enters_with_def after_def hrs_mem_update CNodeCopy_def)
  apply (simp_all add: message del: set_upt)?
  done

theorem revoke_passes:
  assumes "ready s"
  shows "seL4_CNode_Revoke' root i depth \<bullet> s \<lbrace>\<lambda>_ t. enters_with (Revoke root i depth) s t\<rbrace>"
  unfolding seL4_CNode_Revoke'_def
  apply runs_to_vcg
  apply (rule four_locals[OF assms])
  apply simp
  apply runs_to_vcg
  using assms
  apply (simp_all add: ready_def enters_with_def after_def hrs_mem_update CNodeRevoke_def)
  apply (simp_all add: message del: set_upt)?
  done

theorem delete_passes:
  assumes "ready s"
  shows "seL4_CNode_Delete' root i depth \<bullet> s \<lbrace>\<lambda>_ t. enters_with (Delete root i depth) s t\<rbrace>"
  unfolding seL4_CNode_Delete'_def
  apply runs_to_vcg
  apply (rule four_locals[OF assms])
  apply simp
  apply runs_to_vcg
  using assms
  apply (simp_all add: ready_def enters_with_def after_def hrs_mem_update CNodeDelete_def)
  apply (simp_all add: message del: set_upt)?
  done

theorem suspend_passes:
  assumes "ready s"
  shows "seL4_TCB_Suspend' thread \<bullet> s \<lbrace>\<lambda>_ t. enters_with (Suspend thread) s t\<rbrace>"
  unfolding seL4_TCB_Suspend'_def
  apply runs_to_vcg
  apply (rule four_locals[OF assms])
  apply simp
  apply runs_to_vcg
  using assms
  apply (simp_all add: ready_def enters_with_def after_def hrs_mem_update TCBSuspend_def)
  apply (simp_all add: message del: set_upt)?
  done

theorem resume_passes:
  assumes "ready s"
  shows "seL4_TCB_Resume' thread \<bullet> s \<lbrace>\<lambda>_ t. enters_with (Resume thread) s t\<rbrace>"
  unfolding seL4_TCB_Resume'_def
  apply runs_to_vcg
  apply (rule four_locals[OF assms])
  apply simp
  apply runs_to_vcg
  using assms
  apply (simp_all add: ready_def enters_with_def after_def hrs_mem_update TCBResume_def)
  apply (simp_all add: message del: set_upt)?
  done

theorem set_priority_passes:
  assumes "ready s"
  shows "seL4_TCB_SetPriority' thread a p \<bullet> s \<lbrace>\<lambda>_ t. enters_with (SetPriority thread a p) s t\<rbrace>"
  unfolding seL4_TCB_SetPriority'_def
  apply runs_to_vcg
  apply (rule four_locals[OF assms])
  apply simp
  apply runs_to_vcg
  using assms
  apply (simp_all add: ready_def enters_with_def after_def hrs_mem_update TCBSetPriority_def)
  apply (simp_all add: message del: set_upt)?
  done

theorem map_passes:
  assumes "ready s"
  shows "seL4_ARM_Page_Map' frame space vaddr rights attributes \<bullet> s \<lbrace>\<lambda>_ t. enters_with (Map frame space vaddr (seL4_CapRights_C.words_C rights.[0]) attributes) s t\<rbrace>"
  unfolding seL4_ARM_Page_Map'_def
  apply runs_to_vcg
  apply (rule four_locals[OF assms])
  apply simp
  apply runs_to_vcg
  using assms
  apply (simp_all add: ready_def enters_with_def after_def hrs_mem_update ARMPageMap_def)
  apply (simp_all add: message del: set_upt)?
  done

theorem unmap_passes:
  assumes "ready s"
  shows "seL4_ARM_Page_Unmap' frame \<bullet> s \<lbrace>\<lambda>_ t. enters_with (Unmap frame) s t\<rbrace>"
  unfolding seL4_ARM_Page_Unmap'_def
  apply runs_to_vcg
  apply (rule four_locals[OF assms])
  apply simp
  apply runs_to_vcg
  using assms
  apply (simp_all add: ready_def enters_with_def after_def hrs_mem_update ARMPageUnmap_def)
  apply (simp_all add: message del: set_upt)?
  done


lemma any_local:
  fixes f :: "'a :: {mem_type, stack_type} ptr \<Rightarrow> _" and s :: globals
  assumes "\<And>r t h. Q r t \<Longrightarrow> Q r (t_hrs_'_update h t)"
    and f: "\<And>p u. c_guard p \<Longrightarrow> phantom_machine_state_' u = phantom_machine_state_' s
      \<Longrightarrow> sel4_ipc_buffer_' u = sel4_ipc_buffer_' s \<Longrightarrow> f p \<bullet> u \<lbrace>Q\<rbrace>"
  shows "globals.with_fresh_stack_ptr 1 init f \<bullet> s \<lbrace>Q\<rbrace>"
  by (rule new_local[where R="{}"]) (use assms in auto)

text \<open>The address for the sender's badge may be NULL, as in the monitor.\<close>

theorem recv_passes:
  assumes "ready s" "sender = NULL \<or> c_guard sender"
  shows "seL4_Recv' e sender \<bullet> s \<lbrace>\<lambda>_ t. enters_with (Recv e) s t\<rbrace>"
  unfolding seL4_Recv'_def
  apply (rule any_local, simp)+
  apply runs_to_vcg
  using assms
  apply (simp_all add: ready_def words_guard enters_with_def after_def)
  apply (auto simp: passes_on_def seL4_SysRecv_def)
  done

theorem reply_recv_passes:
  assumes "ready s" "sender = NULL \<or> c_guard sender"
  shows "seL4_ReplyRecv' e info sender \<bullet> s
    \<lbrace>\<lambda>_ t. enters_with (ReplyRecv e (seL4_MessageInfo_C.words_C info.[0])) s t\<rbrace>"
  unfolding seL4_ReplyRecv'_def
  apply (rule any_local, simp)+
  apply runs_to_vcg
  using assms
  apply (simp_all add: ready_def words_guard enters_with_def after_def)
  apply (auto simp: passes_on_def seL4_SysReplyRecv_def)
  done

text \<open>With four registers or fewer, nothing is read from the buffer. \<open>start.c\<close> asks for one.\<close>

theorem read_registers_passes:
  assumes "ready s" "c_guard regs" "suspend = 0 \<or> suspend = 1" "n \<le> 4"
  shows "seL4_TCB_ReadRegisters' thread suspend 0 n regs \<bullet> s
    \<lbrace>\<lambda>_ t. enters_with (ReadRegisters thread (of_int suspend) n) s t\<rbrace>"
  unfolding seL4_TCB_ReadRegisters'_def
  apply runs_to_vcg
  apply (rule four_locals[OF assms(1)])
   apply simp
  apply (subst whileLoop_unroll)
  apply (simp add: leD[OF assms(4)])
  apply runs_to_vcg
  using assms
  apply (simp_all add: ready_def enters_with_def after_def hrs_mem_update TCBReadRegisters_def)
  apply (simp_all add: message del: set_upt)
   apply (elim disjE; simp)+
  done
text \<open>The condition can hold, with space left for local variables.\<close>

lemma library_witness: "\<exists>s. ready s \<and> {0x100000 ..< 0x101000} \<subseteq> unused s"
proof -
  let ?S = "{0x100000 ..< 0x101000} :: 64 word set"
  let ?d = "\<lambda>a. (a \<in> ?S, if a \<in> ?S then list_map (typ_slice_t (typ_uinfo_t TYPE(stack_byte)) 0) else Map.empty)"
  define s :: globals where "s = sel4_ipc_buffer_'_update (\<lambda>_. PTR(seL4_IPCBuffer__C) 0x1000)
    (t_hrs_'_update (\<lambda>_. (\<lambda>_. 0, ?d)) undefined)"
  have low: "0x1000 \<le> a \<and> a < 0x2000" if "a \<in> {0x1000 ..+ 1024}" for a :: "64 word"
  proof -
    from that obtain k where "a = 0x1000 + of_nat k" "k < 1024" by (auto dest: intvlD)
    then show ?thesis by (simp add: word_less_nat_alt word_le_nat_alt unat_word_ariths unat_of_nat)
  qed
  have free: "unused s = ?S"
    unfolding stack_free_def root_ptr_valid_def valid_root_footprint_def s_def
    by (auto simp: hrs_htd_def Let_def c_guard_def c_null_guard_def ptr_aligned_def intvl_def)
  have "ready s" unfolding ready_def free
    apply (auto simp: s_def c_guard_def c_null_guard_def ptr_aligned_def dest!: low)
    apply unat_arith
    done
  then show ?thesis using free by blast
qed

end
end
