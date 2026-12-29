(*
 * What the C code of credential-store does with each request (sandbox/tools/credential-store/tool.c).
 *)

theory Agentic_Credentials
  imports
    Agentic_seL4_Platform_C.Agentic_Credentials_C
    Agentic_seL4_Platform_C.Agentic_Tool_Contracts
    Agentic_seL4_Platform_C.Agentic_Tool_Memory
begin

section \<open>Memory that a function may change\<close>

abbreviation mem :: "globals \<Rightarrow> 64 word \<Rightarrow> 8 word" where "mem s \<equiv> hrs_mem (t_hrs_' s)"

abbreviation unused :: "globals \<Rightarrow> 64 word set" where "unused s \<equiv> stack_free (hrs_htd (t_hrs_' s))"

section \<open>What a client is told\<close>

definition answered :: "wish \<Rightarrow> bool \<Rightarrow> agentic_tool_reply_C \<Rightarrow> agentic_tool_reply_C" where
  "answered w ok old = (case w of
     Give d \<Rightarrow> if ok then agentic_tool_reply_C AGENTIC_TOOL_OK (of_nat (length d)) 1 0 else status_C_update (\<lambda>_. AGENTIC_TOOL_REFUSED) old
   | Hold \<Rightarrow> status_C_update (\<lambda>_. AGENTIC_TOOL_HELD) old
   | Refuse \<Rightarrow> status_C_update (\<lambda>_. AGENTIC_TOOL_REFUSED) old)"

text \<open>So the reply says nothing about the secrets, or about how many other clients wait.\<close>

theorem reply_says_nothing:
  assumes "\<And>i. length (secret i) = length (secret' i)"
  shows "answered (wishes request waiting secret) ok old = answered (wishes request waiting' secret') ok old"
  using assms by (simp add: answered_def wishes_def Let_def)

text \<open>The number of clients that wait, in one byte.\<close>

definition count_held :: "8 word[256] \<Rightarrow> nat \<Rightarrow> 8 word" where
  "count_held held n = (\<Sum>b < n. held.[b])"

context credential_store_global_addresses begin

text \<open>A local variable: a place in the part of the stack that is not in use.\<close>

lemma with_local:
  fixes f :: "'a :: {mem_type, stack_type} ptr \<Rightarrow> _"
  assumes f: "\<And>p u. c_guard p \<Longrightarrow> [h_val (mem u) p] \<in> init s \<Longrightarrow> ptr_span p \<subseteq> unused s
      \<Longrightarrow> (\<forall>a. a \<notin> ptr_span p \<longrightarrow> mem u a = mem s a) \<Longrightarrow> unused u = unused s - ptr_span p
      \<Longrightarrow> held_active_' u = held_active_' s \<Longrightarrow> phantom_machine_state_' u = phantom_machine_state_' s
      \<Longrightarrow> f p \<bullet> u \<lbrace>\<lambda>r t. unused t = unused u \<and> (\<forall>h. (\<forall>a. a \<notin> ptr_span p \<longrightarrow> hrs_mem h a = mem t a) \<longrightarrow>
        stack_free (hrs_htd h) = unused s \<longrightarrow> Q r (t_hrs_'_update (\<lambda>_. h) t))\<rbrace>"
  shows "globals.with_fresh_stack_ptr 1 init f \<bullet> s \<lbrace>Q\<rbrace>"
  unfolding globals.with_fresh_stack_ptr_def on_exit_def
  apply runs_to_vcg
  subgoal premises p for v d vs bs
  proof -
    obtain w where w: "vs = [w]" "[w] \<in> init s" using p(2,3) by (cases vs) auto
    let ?m = "heap_update_padding v w (take (size_of TYPE('a)) bs) (hrs_mem (t_hrs_' s))"
    have to: "t_hrs_'_update (hrs_mem_update (heap_update_padding v (vs ! 0) (take (size_of TYPE('a)) bs)) \<circ> hrs_htd_update (\<lambda>_. d)) s
        = t_hrs_'_update (\<lambda>_. (?m, d)) s"
      by (simp add: w hrs_mem_update_def hrs_htd_update_def hrs_mem_def comp_def split_def)
    have g: "c_guard v" using p(1) by (rule stack_allocs_cases) simp
    have free: "ptr_span v \<subseteq> unused s" "stack_free d = unused s - ptr_span v"
      using stack_allocs_stack_subset_stack_free[OF p(1)] stack_free_stack_allocs[OF p(1)] by simp_all
    have content: "h_val ?m v = w" by (rule h_val_heap_update_padding) (simp add: p(4))
    have outside: "a \<notin> ptr_span v \<Longrightarrow> ?m a = mem s a" for a
      unfolding heap_update_padding_def using p(4) by (simp add: heap_update_nmem_same)
    note run = f[of v "t_hrs_'_update (\<lambda>_. (?m, d)) s", OF g]
    have "f v \<bullet> (t_hrs_'_update (\<lambda>_. (?m, d)) s) \<lbrace>\<lambda>r t. unused t = unused s - ptr_span v \<and> (\<forall>h. (\<forall>a. a \<notin> ptr_span v \<longrightarrow> hrs_mem h a = mem t a) \<longrightarrow>
        stack_free (hrs_htd h) = unused s \<longrightarrow> Q r (t_hrs_'_update (\<lambda>_. h) t))\<rbrace>"
      apply (rule runs_to_weaken[OF run])
      using w(2) free content outside by (auto simp: hrs_mem_def hrs_htd_def)
    moreover have leave: "Q r (t_hrs_'_update (hrs_mem_update (heap_update_list (ptr_val v) b) \<circ> hrs_htd_update (stack_releases (Suc 0) v)) t)"
      if "unused t = unused s - ptr_span v" "\<forall>a b. (\<forall>x. x \<notin> ptr_span v \<longrightarrow> hrs_mem (a, b) x = mem t x) \<longrightarrow>
          stack_free (hrs_htd (a, b)) = unused s \<longrightarrow> Q r (t\<lparr>t_hrs_' := (a, b)\<rparr>)" "length b = size_of TYPE('a)" for r t b
    proof -
      have "t_hrs_'_update (hrs_mem_update (heap_update_list (ptr_val v) b) \<circ> hrs_htd_update (stack_releases (Suc 0) v)) t
          = t\<lparr>t_hrs_' := (heap_update_list (ptr_val v) b (mem t), stack_releases (Suc 0) v (hrs_htd (t_hrs_' t)))\<rparr>"
        by (simp add: hrs_mem_update_def hrs_htd_update_def hrs_mem_def hrs_htd_def split_def)
      moreover have "stack_free (stack_releases (Suc 0) v (hrs_htd (t_hrs_' t))) = unused s"
        using free(1) that(1) g by (subst stack_free_stack_releases) (auto simp: c_guard_def)
      ultimately show ?thesis
        using that(2)[rule_format, of "heap_update_list (ptr_val v) b (mem t)"] that(3)
        by (simp add: hrs_mem_def hrs_htd_def heap_update_nmem_same)
    qed
    ultimately show ?thesis
      unfolding to
      apply simp
      apply (erule runs_to_weaken)
      apply (auto simp: runs_to_iff leave intro: Ex_list_of_length split: exception_or_result_splits)
      done
  qed
  done

lemma put_c [runs_to_vcg]:
  "agentic_tool_put' badge from n area \<bullet> s \<lbrace>\<lambda>Res r t. r = 0 \<and> t = s \<or> r = 1 \<and>
    (\<exists>m. (\<forall>a. a \<notin> buffer (phantom_machine_state_' s) badge \<longrightarrow> m a = mem s a) \<and>
      t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) (phantom_machine_state_'_update
        (given_update (\<lambda>l. l @ [(badge, heap_list (mem s) (unat n) (ptr_val from))])) s))\<rbrace>"
  unfolding agentic_tool_put'_def by (auto simp: runs_to_iff)

definition secret_at :: "nat \<Rightarrow> 64 word" where
  "secret_at i = ptr_val credentials_' + of_nat (20 * i)"

definition secret :: "globals \<Rightarrow> nat \<Rightarrow> message" where
  "secret s i = heap_list (mem s) 20 (secret_at i)"

definition placed :: "globals \<Rightarrow> 64 word \<Rightarrow> agentic_tool_reply_C ptr \<Rightarrow> bool" where
  "placed s badge reply \<longleftrightarrow> c_guard reply \<and> c_guard credentials_' \<and> ptr_span reply \<inter> unused s = {} \<and>
     ptr_span reply \<inter> buffer (phantom_machine_state_' s) badge = {} \<and> ptr_span reply \<inter> ptr_span credentials_' = {}"

definition handled :: "64 word \<Rightarrow> 64 word \<Rightarrow> agentic_tool_reply_C ptr \<Rightarrow> bool \<Rightarrow> globals \<Rightarrow> globals \<Rightarrow> bool" where
  "handled badge request reply ok s t \<longleftrightarrow> (
     let w = wishes request (count_held (held_active_' s) 256) (secret s) in
     h_val (mem t) reply = answered w ok (h_val (mem s) reply) \<and>
     phantom_machine_state_' t = given_update (\<lambda>l. case w of Give d \<Rightarrow> if ok then l @ [(badge, d)] else l | _ \<Rightarrow> l) (phantom_machine_state_' s) \<and>
     held_active_' t = (if w = Hold then Arrays.update (held_active_' s) (unat badge) 1 else held_active_' s) \<and>
     unused t = unused s \<and>
     (\<forall>a. a \<notin> unused s \<longrightarrow> a \<notin> ptr_span reply \<longrightarrow> a \<notin> buffer (phantom_machine_state_' s) badge \<longrightarrow> mem t a = mem s a))"

lemma secret_field:
  "id < 2 \<Longrightarrow> &(credentials_'\<rightarrow>[replicate (unat id) CHR ''1'']) = secret_at (unat id)" for id :: "64 word"
  by (subst field_lvalue_array_index) (simp_all add: secret_at_def ptr_add_def word_less_nat_alt)

lemma deliver_c [runs_to_vcg]:
  assumes "c_guard reply"
  shows "deliver' badge from n reply \<bullet> s \<lbrace>\<lambda>Res _ t. t = s \<or>
    (\<exists>m. (\<forall>a. a \<notin> buffer (phantom_machine_state_' s) badge \<longrightarrow> m a = mem s a) \<and>
      t = t_hrs_'_update (hrs_mem_update (\<lambda>_. heap_update reply (agentic_tool_reply_C AGENTIC_TOOL_OK n 1 0) m)) (phantom_machine_state_'_update
        (given_update (\<lambda>l. l @ [(badge, heap_list (mem s) (unat n) (ptr_val from))])) s))\<rbrace>"
  unfolding deliver'_def
  using assms
  apply -
  apply runs_to_vcg
  apply (auto simp: hrs_mem_update_def split_def comp_def)
  done

theorem credentials_abort:
  "badge < 256 \<Longrightarrow> abort_client' badge \<bullet> s \<lbrace>\<lambda>Res r t. r = 1 \<and> t = s\<lparr>held_active_' := Arrays.update (held_active_' s) (unat badge) 0\<rparr>\<rbrace>"
  "drain' badge \<bullet> s \<lbrace>\<lambda>Res r t. r = 1 \<and> t = s\<rbrace>"
  unfolding abort_client'_def drain'_def by (runs_to_vcg, auto simp: runs_to_iff)

theorem credentials_handle:
  assumes placed: "placed s badge reply" and badge: "badge < 256"
  shows "handle' badge request reply \<bullet> s \<lbrace>\<lambda>Res _ t. \<exists>ok. handled badge request reply ok s t\<rbrace>"
proof -
  define s1 where "s1 = t_hrs_'_update (hrs_mem_update (heap_update reply (status_C_update (\<lambda>_. AGENTIC_TOOL_REFUSED) (h_val (mem s) reply)))) s"
  have s1_there: "t_hrs_'_update (\<lambda>a. hrs_mem_update (heap_update reply (status_C_update (\<lambda>a. AGENTIC_TOOL_REFUSED) (h_val (hrs_mem a) reply))) a) s = s1"
    by (cases s) (simp add: s1_def)
  have apart: "ptr_span reply \<inter> buffer (phantom_machine_state_' s) badge = {}" "ptr_span reply \<inter> unused s = {}" "c_guard reply" "c_guard credentials_'"
      "ptr_span reply \<inter> ptr_span credentials_' = {}"
    using placed by (simp_all add: placed_def)
  have s1: "phantom_machine_state_' s1 = phantom_machine_state_' s" "held_active_' s1 = held_active_' s" "unused s1 = unused s"
      "h_val (mem s1) reply = status_C_update (\<lambda>_. AGENTIC_TOOL_REFUSED) (h_val (mem s) reply)" "a \<notin> ptr_span reply \<Longrightarrow> mem s1 a = mem s a" for a
    using apart(3) by (simp_all add: s1_def hrs_mem_update h_val_heap_update other_byte)
  have secret: "secret s1 i = secret s i" if "i < 2" for i
    unfolding secret_def
  proof (rule heap_list_h_eq2)
    fix a assume a: "a \<in> {secret_at i ..+ 20}"
    have "{secret_at i ..+ 20} \<subseteq> ptr_span credentials_'"
      using that by (auto simp: secret_at_def intvl_def less_2_cases_iff intro: exI[of _ "20 + _"])
    then show "mem s1 a = mem s a" using a apart(5) by (intro s1(5)) blast
  qed
  have given: "\<exists>ok. handled badge request reply ok s t"
    if d: "wishes request (count_held (held_active_' s) 256) (secret s) = Give d" and n: "n = of_nat (length d)"
      and t: "t = v \<or> (\<exists>m. (\<forall>a. a \<notin> buffer (phantom_machine_state_' s) badge \<longrightarrow> m a = mem v a) \<and>
        t = t_hrs_'_update (hrs_mem_update (\<lambda>_. heap_update reply (agentic_tool_reply_C AGENTIC_TOOL_OK n 1 0) m)) (phantom_machine_state_'_update
        (given_update (\<lambda>l. l @ [(badge, d)])) v))"
      and left: "phantom_machine_state_' v = phantom_machine_state_' s" "held_active_' v = held_active_' s" "unused v = unused s"
        "\<forall>a. a \<notin> unused s \<longrightarrow> mem v a = mem s1 a" "h_val (mem v) reply = h_val (mem s1) reply" for d n t v
    using t
  proof (elim disjE exE conjE)
    assume "t = v"
    then have "handled badge request reply False s t"
      using d left s1 by (simp add: handled_def answered_def)
    then show ?thesis ..
  next
    fix m assume m: "\<forall>a. a \<notin> buffer (phantom_machine_state_' s) badge \<longrightarrow> m a = mem v a"
      and t: "t = t_hrs_'_update (hrs_mem_update (\<lambda>_. heap_update reply (agentic_tool_reply_C AGENTIC_TOOL_OK n 1 0) m)) (phantom_machine_state_'_update
        (given_update (\<lambda>l. l @ [(badge, d)])) v)"
    have "handled badge request reply True s t"
      using d left s1 m apart(3) n by (simp add: handled_def answered_def t hrs_mem_update h_val_heap_update other_byte)
    then show ?thesis ..
  qed
  have copied: "heap_list (mem s1) 20 (secret_at (unat (request div 256))) = secret s (unat (request div 256))" if "request div 256 < 2"
    using secret[of "unat (request div 256)"] that by (simp add: secret_def word_less_nat_alt)
  have byte: "0 \<le> uint x" "uint x < 256" for x :: "8 word" using uint_lt2p[of x] by simp_all
  have after: "\<exists>ok. handled badge request reply ok s (t_hrs_'_update (hrs_mem_update (\<lambda>_. heap_update reply (agentic_tool_reply_C AGENTIC_TOOL_OK 20 1 0) m) \<circ>
        (\<lambda>a. hrs_mem_update (heap_update reply (status_C_update (\<lambda>a. AGENTIC_TOOL_REFUSED) (h_val (hrs_mem a) reply))) a))
      (phantom_machine_state_'_update (given_update (\<lambda>l. l @ [(badge, heap_list (mem s1) 20 (secret_at (unat (request div 256))))])) s))"
    if "request mod 256 = 1" "request div 256 < 2" "\<forall>a. a \<notin> buffer (phantom_machine_state_' s) badge \<longrightarrow> m a = mem s1 a" for m
    apply (rule given[where v=s1 and n=20 and d="secret s (unat (request div 256))"])
    subgoal using that(1,2) by (simp add: wishes_def)
    subgoal by (simp add: secret_def)
    subgoal
      apply (rule disjI2, rule exI[of _ m])
      using that(3) copied[OF that(2)] by (cases s) (simp add: s1_def hrs_mem_update_def split_def)
    subgoal by (simp add: s1)
    subgoal by (simp add: s1)
    subgoal by (simp add: s1)
    subgoal by simp
    subgoal by simp
    done
  have mem_s1: "hrs_mem (hrs_mem_update (heap_update reply (status_C_update (\<lambda>a. AGENTIC_TOOL_REFUSED) (h_val (mem s) reply))) (t_hrs_' s)) = mem s1"
    by (simp add: s1_def)
  note [simp] = AGENTIC_CRED_GET_def AGENTIC_CRED_HOLD_def AGENTIC_CRED_WAITING_def
  show ?thesis
    unfolding handle'_def request_parts
    apply runs_to_vcg
    apply (simp_all only: s1_there)
    using apart badge
    apply (simp_all add: secret_field mem_s1)
    subgoal by (rule given[where v=s1 and n=20 and d="secret s (unat (request div 256))"]) (simp_all add: wishes_def secret_def s1)
    subgoal for m by (rule after) simp_all
    subgoal
      by (rule exI[of _ True]) (simp add: handled_def answered_def wishes_def hrs_mem_update h_val_heap_update other_byte)
    subgoal
    proof (rule with_local[unfolded One_nat_def], goal_cases)
      case (1 q u)
      have own: "ptr_span reply \<inter> ptr_span q = {}" using apart(2) 1(10) s1(3) by blast
      have same: "h_val (mem u) reply = h_val (mem s1) reply" by (rule h_val_same) (use own 1(11) in blast)
      define upto where "upto i t \<longleftrightarrow> i \<le> 256 \<and> phantom_machine_state_' t = phantom_machine_state_' s \<and> held_active_' t = held_active_' s \<and> unused t = unused u \<and>
          (\<forall>a. a \<notin> ptr_span q \<longrightarrow> mem t a = mem u a) \<and> h_val (mem t) q = count_held (held_active_' s) i" for i t
      let ?d = "[count_held (held_active_' s) 256]"
      have wish: "wishes request (count_held (held_active_' s) 256) (secret s) = Give ?d" using 1(1) by (simp add: wishes_def)
      have refused: "\<exists>ok. handled badge request reply ok s t"
        if "phantom_machine_state_' t = phantom_machine_state_' s" "held_active_' t = held_active_' s" "unused t = unused s"
          "\<forall>a. a \<notin> unused s \<longrightarrow> mem t a = mem s1 a" for t
      proof -
        have "h_val (mem t) reply = h_val (mem s1) reply" by (rule h_val_same) (use that(4) apart(2) in blast)
        then have "handled badge request reply False s t" using wish that s1 by (simp add: handled_def answered_def)
        then show ?thesis ..
      qed
      have sent: "\<exists>ok. handled badge request reply ok s t"
        if "phantom_machine_state_' t = given_update (\<lambda>l. l @ [(badge, ?d)]) (phantom_machine_state_' s)" "held_active_' t = held_active_' s" "unused t = unused s"
          "\<forall>a. a \<notin> unused s \<longrightarrow> mem t a = heap_update reply (agentic_tool_reply_C AGENTIC_TOOL_OK 1 1 0) m a"
          "\<forall>a. a \<notin> unused s \<longrightarrow> a \<notin> buffer (phantom_machine_state_' s) badge \<longrightarrow> m a = mem s1 a" for t m
      proof -
        have "h_val (mem t) reply = h_val (heap_update reply (agentic_tool_reply_C AGENTIC_TOOL_OK 1 1 0) m) reply"
          by (rule h_val_same) (use that(4) apart(2) in blast)
        then have "handled badge request reply True s t"
          using wish that s1 apart(3) by (simp add: handled_def answered_def h_val_heap_update other_byte)
        then show ?thesis ..
      qed
      show ?case
        apply runs_to_vcg
        apply (rule runs_to_whileLoop_res'[where R="measure (\<lambda>(i, _). 256 - unat i)" and I="\<lambda>i t. upto (unat i) t"])
        subgoal by simp
        subgoal using 1(9,13,14) s1 by (simp add: upto_def count_held_def)
        subgoal for i t
          apply (subgoal_tac "unat i = 256")
          subgoal
            using 1(8) apart(3)
            apply simp
            apply runs_to_vcg
            subgoal by (simp add: upto_def)
            subgoal for a b
              using 1(10,11) s1(1,2,3)
              by (intro refused) (auto simp: upto_def dest!: subsetD[OF 1(10)])
            subgoal by (simp add: upto_def)
            subgoal premises p for m a b
              using p(2,6,7,8) 1(10,11) s1(1,2,3)
              by (intro sent[where m=m]) (auto simp: upto_def h_val_byte hrs_mem_update dest!: subsetD[OF 1(10)])
            done
          subgoal by (simp add: upto_def word_less_nat_alt)
          done
        subgoal for i t
          using 1(8) byte[of "h_val (mem t) q"] byte[of "held_active_' t.[unat i]"]
          apply runs_to_vcg
          apply (simp_all add: INT_MAX_def upto_def unat_step[of i 256] word_less_nat_alt hrs_mem_update h_val_heap_update other_byte count_held_def)
          apply (rule order_trans[of _ 0]; simp)
          done
        done
    qed
    subgoal
      by (rule exI[of _ False], cases "phantom_machine_state_' s") (auto simp: handled_def answered_def wishes_def Let_def s1)
    done
qed

end

end
