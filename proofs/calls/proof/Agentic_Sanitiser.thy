(*
 * What the C code of the sanitiser lets through (sandbox/tools/sanitiser/tool.c).
 *)

theory Agentic_Sanitiser
  imports
    Agentic_seL4_Platform_C.Agentic_Sanitiser_C
    Agentic_seL4_Platform_C.Agentic_Tool_Contracts
    Agentic_seL4_Platform_C.Agentic_Tool_Memory
begin

section \<open>Bytes in memory\<close>

lemma byte_at: "h_val m (p +\<^sub>p uint i) = m (ptr_val p + (i :: 64 word))"
  for p :: "8 word ptr"
  by (simp add: h_val_byte ptr_add_def)

definition text_at :: "(64 word \<Rightarrow> 8 word) \<Rightarrow> 8 word ptr \<Rightarrow> nat \<Rightarrow> message" where
  "text_at m p n = map (\<lambda>i. m (ptr_val p + of_nat i)) [0..<n]"

lemma text_at_length [simp]: "length (text_at m p n) = n"
  by (simp add: text_at_def)

lemma text_at_nth: "i < n \<Longrightarrow> text_at m p n ! i = m (ptr_val p + of_nat i)"
  by (simp add: text_at_def)

lemma text_at_word: "i < n \<Longrightarrow> text_at m p (unat n) ! unat i = m (ptr_val p + i)"
  by (simp add: text_at_nth word_less_nat_alt)

definition readable :: "8 word ptr \<Rightarrow> nat \<Rightarrow> bool" where
  "readable p n \<longleftrightarrow> (\<forall>i < n. c_guard (p +\<^sub>p int i))"

lemma readable_word: "readable p (unat n) \<Longrightarrow> i < n \<Longrightarrow> c_guard (p +\<^sub>p uint i)"
  by (simp add: readable_def word_less_nat_alt flip: uint_nat) (metis uint_nat)

abbreviation mem :: "globals \<Rightarrow> 64 word \<Rightarrow> 8 word" where "mem s \<equiv> hrs_mem (t_hrs_' s)"

section \<open>The start of a secret\<close>

text \<open>\<open>follows w t\<close>: every byte of the pattern, up to its first 0, is there in the text.\<close>

definition follows :: "pattern_C \<Rightarrow> message \<Rightarrow> bool" where
  "follows w t \<longleftrightarrow> (\<forall>j < 12. (\<forall>k \<le> j. text_C w.[k] \<noteq> 0) \<longrightarrow>
     j < length t \<and> (if any_case_C w \<noteq> 0 then lower (t ! j) else t ! j) = text_C w.[j])"

lemma follows_step:
  assumes "\<forall>k < i. text_C w.[k] \<noteq> 0 \<and> k < length t \<and> (if any_case_C w \<noteq> 0 then lower (t ! k) else t ! k) = text_C w.[k]"
    "i < 12"
  shows "text_C w.[i] = 0 \<Longrightarrow> follows w t"
    "text_C w.[i] \<noteq> 0 \<Longrightarrow> \<not> i < length t \<Longrightarrow> \<not> follows w t"
    "text_C w.[i] \<noteq> 0 \<Longrightarrow> (if any_case_C w \<noteq> 0 then lower (t ! i) else t ! i) \<noteq> text_C w.[i] \<Longrightarrow> \<not> follows w t"
proof -
  show "follows w t" if "text_C w.[i] = 0"
    unfolding follows_def using assms(1) that by (metis nat_le_linear not_less)
  have all: "\<forall>k \<le> i. text_C w.[k] \<noteq> 0" if "text_C w.[i] \<noteq> 0"
    using assms(1) that by (metis le_neq_implies_less)
  show "\<not> follows w t" if "text_C w.[i] \<noteq> 0" "\<not> i < length t"
    unfolding follows_def using all that assms(2) by blast
  show "\<not> follows w t" if "text_C w.[i] \<noteq> 0"
      "(if any_case_C w \<noteq> 0 then lower (t ! i) else t ! i) \<noteq> text_C w.[i]"
    unfolding follows_def using all that assms(2) by blast
qed

lemma uint_0_iff8: "uint (c :: 8 word) = 0 \<longleftrightarrow> c = 0"
  by (rule uint_0_iff)

lemma less_12: "i < (12 :: 64 word) \<longleftrightarrow> unat i < 12"
  by (simp add: word_less_nat_alt)

text \<open>A loop that looks at each place in turn, and stops with \<open>e\<close> at the first that fails.\<close>

lemma search_loop:
  fixes m :: "64 word"
  assumes body: "\<And>i. i < m \<Longrightarrow>
    B i \<bullet> s \<lbrace>\<lambda>r t. t = s \<and> r = (if pass (unat i) then Result (i + 1) else Exn e)\<rbrace>"
  shows "whileLoop (\<lambda>i s. i < m) B 0 \<bullet> s
    \<lbrace>\<lambda>r t. t = s \<and> r = (if \<forall>k < unat m. pass k then Result m else Exn e)\<rbrace>"
proof (rule runs_to_whileLoop_exn'[where R="measure (\<lambda>(i, _). unat m - unat i)"
      and I="\<lambda>r t. t = s \<and> (case r of Result i \<Rightarrow> i \<le> m \<and> (\<forall>k < unat i. pass k)
        | Exn d \<Rightarrow> d = e \<and> \<not> (\<forall>k < unat m. pass k))"])
  fix i t assume i: "t = s \<and> (case Result i of Result i \<Rightarrow> i \<le> m \<and> (\<forall>k < unat i. pass k)
        | Exn d \<Rightarrow> d = e \<and> \<not> (\<forall>k < unat m. pass k))" and less: "i < m"
  have "i + 1 \<le> m" using less by (rule inc_le)
  moreover have "unat i < unat m" using less by (simp add: word_less_nat_alt)
  ultimately show "B i \<bullet> t \<lbrace>\<lambda>r t'. (t' = s \<and> (case r of Result i \<Rightarrow> i \<le> m \<and> (\<forall>k < unat i. pass k)
        | Exn d \<Rightarrow> d = e \<and> \<not> (\<forall>k < unat m. pass k))) \<and>
      (\<forall>b. r = Result b \<longrightarrow> ((b, t'), i, t) \<in> measure (\<lambda>(i, _). unat m - unat i))\<rbrace>"
    using i less by (auto intro!: runs_to_weaken[OF body[OF less]] simp: unat_step[OF less] less_Suc_eq not_less split: if_splits)
qed (auto simp: not_less)

context sanitiser_global_addresses begin

lemma printable_c [runs_to_vcg]:
  "is_printable_or_nl' c \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> r = (if printable c then 1 else 0)\<rbrace>"
  unfolding is_printable_or_nl'_def
  apply runs_to_vcg
  apply (simp_all add: printable_def word_le_def word_less_def word_uint_eq_iff uint_up_ucast is_up)
  done

lemma upper_or_digit_c [runs_to_vcg]:
  "is_upper_alnum' c \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> r = (if upper_or_digit c then 1 else 0)\<rbrace>"
  unfolding is_upper_alnum'_def
  apply runs_to_vcg
  apply (simp_all add: upper_or_digit_def word_le_def)
  done

lemma lower_c [runs_to_vcg]:
  "to_lower' c \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> r = lower c\<rbrace>"
  unfolding to_lower'_def
  apply runs_to_vcg
  using uint_lt2p[of c]
  apply (simp_all add: lower_def word_le_def scast_ucast_down_same is_down)
  done

lemma starts_with_text [runs_to_vcg]:
  assumes readable: "readable p (unat n)" and ends: "\<exists>j < 12. text_C w.[j] = 0"
  shows "starts_with' p n w \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> r = (if follows w (text_at (mem s) p (unat n)) then 1 else 0)\<rbrace>"
proof -
  let ?t = "text_at (mem s) p (unat n)"
  let ?same = "\<lambda>k. (if any_case_C w \<noteq> 0 then lower (?t ! k) else ?t ! k) = text_C w.[k]"
  define so_far where "so_far i \<longleftrightarrow> unat i < 12 \<and> (\<forall>k < unat i. text_C w.[k] \<noteq> 0 \<and> k < length ?t \<and> ?same k)" for i :: "64 word"
  have step: "so_far (i + 1) \<and> i + 1 < 12 \<and> 12 - unat (i + 1) < 12 - unat i"
    if "so_far i" "text_C w.[unat i] \<noteq> 0" "i < n" "?same (unat i)" for i
  proof -
    have i: "unat i < 12" "\<forall>k < unat i. text_C w.[k] \<noteq> 0 \<and> k < length ?t \<and> ?same k"
      using that by (auto simp: so_far_def)
    have "\<forall>k < Suc (unat i). text_C w.[k] \<noteq> 0 \<and> k < length ?t \<and> ?same k"
      using i that by (auto simp: less_Suc_eq word_less_nat_alt)
    moreover from this have "Suc (unat i) \<noteq> 12" using ends by auto
    ultimately show ?thesis
      using i(1) that(3) by (simp add: so_far_def unat_step less_12)
  qed
  have in_pattern: "i < 12" if "so_far i" for i
    using that by (simp add: so_far_def less_12)
  have stop: "so_far i \<Longrightarrow> text_C w.[unat i] = 0 \<Longrightarrow> follows w ?t"
    "so_far i \<Longrightarrow> text_C w.[unat i] \<noteq> 0 \<Longrightarrow> n \<le> i \<Longrightarrow> \<not> follows w ?t"
    "so_far i \<Longrightarrow> text_C w.[unat i] \<noteq> 0 \<Longrightarrow> \<not> ?same (unat i) \<Longrightarrow> \<not> follows w ?t" for i
    using follows_step[of "unat i" w ?t] by (auto simp: so_far_def word_le_nat_alt)
  have body: "(if any_case_C w \<noteq> 0 then lower (?t ! unat i) else ?t ! unat i) =
      (if any_case_C w \<noteq> 0 then lower (mem s (ptr_val p + i)) else mem s (ptr_val p + i))" if "i < n" for i
    using that by (simp add: text_at_word)
  define found where "found \<longleftrightarrow> follows w ?t"
  note stop = stop[folded found_def]
  show ?thesis
    unfolding starts_with'_def found_def[symmetric]
    apply runs_to_vcg
    apply (all \<open>rule runs_to_whileLoop_exn'[where R="measure (\<lambda>(i, _). 12 - unat i)"
        and I="\<lambda>r t. t = s \<and> (case r of Result i \<Rightarrow> so_far i | Exn e \<Rightarrow> e = 0 \<and> \<not> found)"]\<close>)
             apply (all \<open>(runs_to_vcg; fail)?\<close>)
         apply (all \<open>runs_to_vcg?\<close>)
                        apply (simp_all add: uint_0_iff8 word_uint_eq_iff[symmetric] in_pattern so_far_def[of 0]
          stop step readable_word[OF readable] not_le text_at_word)
                        apply (simp_all add: byte_at in_pattern stop step text_at_word)
    done
qed

section \<open>The secrets\<close>

lemma nth_text_drop: "i \<le> n \<Longrightarrow> text_at m (p +\<^sub>p int i) (n - i) = drop i (text_at m p n)"
  by (rule nth_equalityI) (simp_all add: text_at_nth ptr_add_def algebra_simps)

lemma readable_drop: "readable p n \<Longrightarrow> readable (p +\<^sub>p int i) (n - i)"
  by (simp add: readable_def ptr_add_def algebra_simps) (metis add.commute less_diff_conv of_nat_add)

lemma follows_begins:
  assumes "length v \<le> 12" "\<forall>i < length v. v ! i \<noteq> 0 \<and> text_C w.[i] = v ! i"
    "length v < 12 \<Longrightarrow> text_C w.[length v] = 0"
  shows "follows w t \<longleftrightarrow> begins (any_case_C w \<noteq> 0) v t"
proof -
  let ?u = "if any_case_C w \<noteq> 0 then map lower t else t"
  have "follows w t \<longleftrightarrow> (\<forall>i < length v. i < length t \<and> ?u ! i = v ! i)"
  proof (intro iffI allI impI)
    fix i assume f: "follows w t" and i: "i < length v"
    then have "\<forall>k \<le> i. text_C w.[k] \<noteq> 0" "i < 12" using assms by auto
    then have "i < length t \<and> (if any_case_C w \<noteq> 0 then lower (t ! i) else t ! i) = v ! i"
      using f i assms(2) unfolding follows_def by auto
    then show "i < length t \<and> ?u ! i = v ! i" by auto
  next
    assume a: "\<forall>i < length v. i < length t \<and> ?u ! i = v ! i"
    have "j < length v" if "j < 12" "\<forall>k \<le> j. text_C w.[k] \<noteq> 0" for j
      using that assms(1,3) by (metis linorder_not_less order_le_less_trans)
    note short = this
    show "follows w t"
      unfolding follows_def
    proof (intro allI impI)
      fix j :: nat
      assume "j < 12" "\<forall>k \<le> j. text_C w.[k] \<noteq> 0"
      then have j: "j < length v" by (rule short)
      then have "j < length t" "?u ! j = v ! j" "text_C w.[j] = v ! j" using a assms(2) by simp_all
      then show "j < length t \<and> (if any_case_C w \<noteq> 0 then lower (t ! j) else t ! j) = text_C w.[j]"
        by (cases "any_case_C w = 0") simp_all
    qed
  qed
  also have "\<dots> \<longleftrightarrow> begins (any_case_C w \<noteq> 0) v t"
    unfolding begins_def by (cases "length v \<le> length t") (auto simp: list_eq_iff_nth_eq not_le)
  finally show ?thesis .
qed

lemma fupdate_at:
  "j < CARD('n) \<Longrightarrow> (fupdate i f a).[j] = (if j = i then f (a.[i]) else a.[j])" for a :: "'a['n :: finite]"
  by (cases "j = i") (simp_all add: fupdate_def)

lemmas patterns = fupdate_at blocked_def aws_key_start_def

lemma aws_start: "follows aws_key_start t \<longleftrightarrow> begins False (bytes ''AKIA'') t"
  by (subst follows_begins[where v="bytes ''AKIA''"]) (auto simp: patterns bytes_def less_Suc_eq)

lemma blocked_starts:
  "follows (blocked.[0]) t \<longleftrightarrow> begins False (bytes ''sk-'') t"
  "follows (blocked.[1]) t \<longleftrightarrow> begins False (bytes ''ghp_'') t"
  "follows (blocked.[2]) t \<longleftrightarrow> begins False (bytes ''gho_'') t"
  "follows (blocked.[3]) t \<longleftrightarrow> begins False (bytes ''-----BEGIN '') t"
  "follows (blocked.[4]) t \<longleftrightarrow> begins True (bytes ''5ec4e7'') t"
  subgoal by (subst follows_begins[where v="bytes ''sk-''"]) (auto simp: patterns bytes_def less_Suc_eq)
  subgoal by (subst follows_begins[where v="bytes ''ghp_''"]) (auto simp: patterns bytes_def less_Suc_eq)
  subgoal by (subst follows_begins[where v="bytes ''gho_''"]) (auto simp: patterns bytes_def less_Suc_eq)
  subgoal by (subst follows_begins[where v="bytes ''-----BEGIN ''"]) (auto simp: patterns bytes_def less_Suc_eq)
  subgoal by (subst follows_begins[where v="bytes ''5ec4e7''"]) (auto simp: patterns bytes_def less_Suc_eq)
  done

lemma patterns_end:
  "\<exists>j < 12. text_C aws_key_start.[j] = 0"
  "i < 5 \<Longrightarrow> \<exists>j < 12. text_C (blocked.[i]).[j] = 0"
  subgoal by (rule exI[of _ 11]) (simp add: patterns)
  subgoal by (rule exI[of _ 11]) (auto simp: patterns less_Suc_eq numeral_eq_Suc)
  done

lemma readable_drop_word:
  "readable p (unat n) \<Longrightarrow> i < n \<Longrightarrow> readable (p +\<^sub>p uint i) (unat (n - i))" for n :: "64 word"
  using readable_drop[of p "unat n" "unat i"] by (simp add: unat_sub order_less_imp_le)

lemma text_drop_word:
  "i < n \<Longrightarrow> text_at m (p +\<^sub>p uint i) (unat (n - i)) = drop (unat i) (text_at m p (unat n))" for n :: "64 word"
  using nth_text_drop[of "unat i" "unat n" m p] by (simp add: unat_sub order_less_imp_le word_less_nat_alt)

lemma aws_key_c [runs_to_vcg]:
  assumes "readable p (unat n)"
  shows "starts_with_aws_key' p n \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> r = (if aws_key (text_at (mem s) p (unat n)) then 1 else 0)\<rbrace>"
proof -
  define t where "t = text_at (mem s) p (unat n)"
  define found where "found \<longleftrightarrow> aws_key t"
  have found: "found \<longleftrightarrow> follows aws_key_start t \<and> \<not> n < 20 \<and> (\<forall>k < unat (20 :: 64 word). upper_or_digit (t ! k))"
    by (auto simp: found_def aws_key_def aws_start word_less_nat_alt t_def list_all_length)
  note search_loop[where m=20 and s=s and e=0 and pass="\<lambda>k. upper_or_digit (t ! k)", runs_to_vcg]
  show ?thesis
    unfolding starts_with_aws_key'_def t_def[symmetric] found_def[symmetric]
    supply patterns_end[simp] assms[simp]
    apply (runs_to_vcg)
    apply (simp_all add: found byte_at t_def text_at_word split: if_splits)
    apply (auto intro!: readable_word[OF assms])
    done
qed

lemma secret_c [runs_to_vcg]:
  assumes "readable p (unat n)"
  shows "starts_with_secret' p n \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> r = (if starts_secret (text_at (mem s) p (unat n)) then 1 else 0)\<rbrace>"
proof -
  define t where "t = text_at (mem s) p (unat n)"
  define found where "found \<longleftrightarrow> starts_secret t"
  have five: "i < unat (5 :: 64 word) \<longleftrightarrow> i = 0 \<or> i = 1 \<or> i = 2 \<or> i = 3 \<or> i = 4" for i :: nat by auto
  have found: "found \<longleftrightarrow> \<not> (\<forall>i < unat (5 :: 64 word). \<not> follows (blocked.[i]) t) \<or> aws_key t"
    unfolding found_def starts_secret_def five blocked_starts[symmetric] by blast
  note search_loop[where m=5 and s=s and e=1 and pass="\<lambda>k. \<not> follows (blocked.[k]) t", runs_to_vcg]
  show ?thesis
    unfolding starts_with_secret'_def t_def[symmetric] found_def[symmetric]
    supply patterns_end[simp] assms[simp]
    apply runs_to_vcg
    apply (simp_all add: found t_def word_less_nat_alt split: if_splits)
    apply blast
    done
qed

lemma text_allowed_c [runs_to_vcg]:
  assumes "readable p (unat n)"
  shows "text_allowed' p n \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> r = (if text_ok (text_at (mem s) p (unat n)) then 1 else 0)\<rbrace>"
proof -
  define t where "t = text_at (mem s) p (unat n)"
  define found where "found \<longleftrightarrow> text_ok t"
  have found: "found \<longleftrightarrow> (\<forall>k < unat n. printable (t ! k) \<and> \<not> starts_secret (drop k t))"
    by (auto simp: found_def text_ok_def t_def list_all_length)
  note search_loop[where m=n and s=s and e=0 and pass="\<lambda>k. printable (t ! k) \<and> \<not> starts_secret (drop k t)", runs_to_vcg]
  show ?thesis
    unfolding text_allowed'_def t_def[symmetric] found_def[symmetric]
    supply assms[simp]
    apply runs_to_vcg
    apply (simp_all add: found byte_at t_def text_at_word readable_word[OF assms] readable_drop_word text_drop_word split: if_splits)
    done
qed

end

section \<open>Memory that a function may change\<close>

lemma text_at_list: "text_at m p n = heap_list m n (ptr_val p)"
  by (rule nth_equalityI) (simp_all add: text_at_nth heap_list_nth)

lemma text_at_same: "(\<And>a. a \<in> {ptr_val p ..+ n} \<Longrightarrow> m a = m' a) \<Longrightarrow> text_at m p n = text_at m' p n"
  unfolding text_at_list by (rule heap_list_h_eq2) auto

abbreviation unused :: "globals \<Rightarrow> 64 word set" where "unused s \<equiv> stack_free (hrs_htd (t_hrs_' s))"

text \<open>\<open>moved A s t\<close>: from \<open>s\<close> to \<open>t\<close> nothing changed but the bytes in \<open>A\<close>.\<close>

definition moved :: "64 word set \<Rightarrow> globals \<Rightarrow> globals \<Rightarrow> bool" where
  "moved A s t \<longleftrightarrow> sent_count_' t = sent_count_' s \<and> phantom_machine_state_' t = phantom_machine_state_' s \<and>
     unused t = unused s \<and> (\<forall>a. a \<notin> A \<longrightarrow> mem t a = mem s a)"

lemma moved_refl [simp]: "moved A s s" by (simp add: moved_def)

lemma moved_trans: "moved A s t \<Longrightarrow> moved A t u \<Longrightarrow> moved A s u" by (simp add: moved_def)

lemma moved_write:
  "moved A s t \<Longrightarrow> ptr_span p \<subseteq> A \<Longrightarrow> moved A s (t_hrs_'_update (\<lambda>a. hrs_mem_update (heap_update p (v a)) a) t)"
  for p :: "'a :: mem_type ptr"
  unfolding moved_def by (simp add: hrs_mem_update) (metis other_byte subsetD)

lemma moved_write_twice:
  "moved A s t \<Longrightarrow> ptr_span p \<subseteq> A \<Longrightarrow> moved A s (t_hrs_'_update ((\<lambda>a. hrs_mem_update (heap_update p (v a)) a) \<circ>
     (\<lambda>a. hrs_mem_update (heap_update p (w a)) a)) t)"
  for p :: "'a :: mem_type ptr"
  unfolding moved_def by (simp add: hrs_mem_update) (metis other_byte subsetD)

section \<open>The page for output\<close>

definition shown :: "message \<Rightarrow> agentic_sanitiser_sink_C \<Rightarrow> agentic_sanitiser_sink_C" where
  "shown d old = agentic_sanitiser_sink_C (count_C old + 1) (of_nat (length d)) (ARRAY i. if i < length d then d ! i else 0)"

abbreviation sink_of :: "globals \<Rightarrow> agentic_sanitiser_sink_C ptr" where
  "sink_of s \<equiv> PTR_COERCE(unit \<rightarrow> agentic_sanitiser_sink_C) (sink_page (phantom_machine_state_' s))"

context sanitiser_global_addresses begin

lemma sink_c [runs_to_vcg]: "agentic_tool_sink' \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> r = sink_page (phantom_machine_state_' s)\<rbrace>"
  unfolding agentic_tool_sink'_def by (auto simp: runs_to_iff)

lemma write_sink_c:
  assumes readable: "readable p (unat n)" "n \<le> 256" and sink: "sink_of s = k"
    and k: "k \<noteq> NULL \<Longrightarrow> c_guard k \<and> {ptr_val p ..+ unat n} \<inter> ptr_span k = {}"
  shows "write_sink' p n \<bullet> s \<lbrace>\<lambda>Res _ t. if k = NULL then t = s
    else moved (ptr_span k) s t \<and> h_val (mem t) k = shown (text_at (mem s) p (unat n)) (h_val (mem s) k)\<rbrace>"
proof (cases "k = NULL")
  case True
  then show ?thesis
    unfolding write_sink'_def using sink by - (runs_to_vcg, simp_all)
next
  case False
  define byte where "byte i = (if i < unat n then text_at (mem s) p (unat n) ! i else 0)" for i
  define upto where "upto i t \<longleftrightarrow> i \<le> 256 \<and> moved (ptr_span k) s t \<and>
    h_val (mem t) k = data_C_update (\<lambda>a. ARRAY j. if j < i then byte j else a.[j]) (h_val (mem s) k)" for i t
  have guard: "c_guard k" and apart: "{ptr_val p ..+ unat n} \<inter> ptr_span k = {}" using k False by auto
  have read: "mem t (ptr_val p + i) = byte (unat i)" if "upto j t" "i < n" for i :: "64 word" and j t
  proof -
    have "ptr_val p + i \<in> {ptr_val p ..+ unat n}"
      using that(2) by (metis intvlI unat_mono word_unat.Rep_inverse)
    then show ?thesis using that apart
      by (auto simp: upto_def moved_def byte_def text_at_word word_less_nat_alt)
  qed
  have step: "upto (unat (i + 1)) (t_hrs_'_update (\<lambda>b. hrs_mem_update (heap_update k
      (data_C_update (\<lambda>a. Arrays.update a (unat i) (byte (unat i))) (h_val (hrs_mem b) k))) b) t) \<and> 256 - unat (i + 1) < 256 - unat i"
    if "upto (unat i) t" "i < 256" for i :: "64 word" and t
  proof -
    have i: "unat (i + 1) = Suc (unat i)" "unat i < 256" using unat_step[OF that(2)] that(2) by (simp_all add: word_less_nat_alt)
    show ?thesis
      using that(1) i(2) unfolding upto_def i(1)
      by (cases "h_val (mem s) k") (auto simp: moved_write hrs_mem_update h_val_heap_update less_Suc_eq intro!: array_ext)
  qed
  have there: "sink_page (phantom_machine_state_' s) \<noteq> NULL" using sink False by auto
  have start: "upto 0 s"
    by (cases "h_val (mem s) k") (auto simp: upto_def intro!: array_ext)
  have none: "\<not> a < n \<Longrightarrow> byte (unat a) = 0" for a :: "64 word"
    by (simp add: byte_def word_less_nat_alt)
  have cast: "SCAST(32 signed \<rightarrow> 8) (word_of_int (uint (c :: 8 word))) = c" for c
    by (simp add: ucast_eq[symmetric] scast_ucast_down_same is_down)
  show ?thesis
    unfolding write_sink'_def
    supply if_split[split del]
    apply (simp only: False if_False)
    apply runs_to_vcg
    apply (simp_all only: sink there False)
    apply (rule runs_to_whileLoop_res'[where R="measure (\<lambda>(i, _). 256 - unat i)" and I="\<lambda>i t. upto (unat i) t"])
    subgoal by simp
    subgoal by (simp add: start)
    subgoal for a t
      apply (subgoal_tac "unat a = 256")
      subgoal
        apply (use readable(2) in \<open>cases "h_val (mem s) k"; auto simp: runs_to_iff guard upto_def byte_def shown_def moved_write moved_write_twice
          hrs_mem_update h_val_heap_update intro!: array_ext\<close>)
        done
      subgoal by (simp add: upto_def word_less_nat_alt)
      done
    subgoal for a t
      apply runs_to_vcg
      apply (simp_all add: guard readable_word[OF readable(1)] byte_at read cast step)
      apply (use step[of a t] none[of a] in simp_all)
      done
    done
qed

section \<open>Text on the stack\<close>

lemma bytes_in_array:
  "c_guard (q :: (8 word[256]) ptr) \<Longrightarrow> n \<le> 256 \<Longrightarrow> readable (PTR_COERCE(8 word[256] \<rightarrow> 8 word) q) n"
  unfolding readable_def
proof (intro allI impI)
  fix i assume q: "c_guard q" and i: "n \<le> 256" "i < n"
  have "ptr_val q + of_nat i \<in> ptr_span q" using i by (intro intvlI) simp
  moreover have "0 \<notin> ptr_span q" using q by (simp add: c_guard_def c_null_guard_def)
  ultimately show "c_guard (PTR_COERCE(8 word[256] \<rightarrow> 8 word) q +\<^sub>p int i)"
    by (auto simp: c_guard_def c_null_guard_def ptr_aligned_def ptr_add_def intvl_def)
qed

lemma array_span: "n \<le> 256 \<Longrightarrow> {ptr_val q ..+ n} \<subseteq> ptr_span (q :: (8 word[256]) ptr)"
  by (simp add: intvl_start_le)

lemma taken_text:
  "length b = n \<Longrightarrow> n \<le> 256 \<Longrightarrow> text_at (heap_update_list (ptr_val p) b m) p n = b"
  unfolding text_at_list using heap_list_update[of b "ptr_val p" m] by (simp add: addr_card)

lemma list_elsewhere: "length b \<le> 256 \<Longrightarrow> a \<notin> {ptr_val p ..+ length b} \<Longrightarrow> heap_update_list (ptr_val p) b m a = m a"
  by (rule heap_update_nmem_same)

lemma take_c [runs_to_vcg]:
  "agentic_tool_take' badge to n \<bullet> s \<lbrace>\<lambda>Res r t. r = 0 \<and> t = s \<or> r = 1 \<and> (\<exists>b. length b = unat n \<and>
     t = t_hrs_'_update (hrs_mem_update (heap_update_list (ptr_val to) b)) (phantom_machine_state_'_update (taken_update (\<lambda>l. l @ [(badge, b)])) s))\<rbrace>"
  unfolding agentic_tool_take'_def by (auto simp: runs_to_iff)

lemma wipe_c [runs_to_vcg]:
  "agentic_tool_wipe' p n \<bullet> s \<lbrace>\<lambda>Res _ t. t = t_hrs_'_update (hrs_mem_update (heap_update_list (ptr_val p) (replicate (unat n) 0))) s\<rbrace>"
  unfolding agentic_tool_wipe'_def by (auto simp: runs_to_iff)

text \<open>A local variable: a place in the part of the stack that is not in use.\<close>

lemma with_local:
  fixes f :: "'a :: {mem_type, stack_type} ptr \<Rightarrow> _"
  assumes f: "\<And>p u. c_guard p \<Longrightarrow> [h_val (mem u) p] \<in> init s \<Longrightarrow> ptr_span p \<subseteq> unused s
      \<Longrightarrow> (\<forall>a. a \<notin> ptr_span p \<longrightarrow> mem u a = mem s a) \<Longrightarrow> unused u = unused s - ptr_span p
      \<Longrightarrow> sent_count_' u = sent_count_' s \<Longrightarrow> phantom_machine_state_' u = phantom_machine_state_' s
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

end

section \<open>What a request leaves behind\<close>

definition placed :: "globals \<Rightarrow> agentic_tool_reply_C ptr \<Rightarrow> bool" where
  "placed s reply \<longleftrightarrow> c_guard reply \<and> ptr_span reply \<inter> unused s = {} \<and>
     (sink_of s \<noteq> NULL \<longrightarrow> c_guard (sink_of s) \<and> ptr_span (sink_of s) \<inter> (unused s \<union> ptr_span reply) = {})"

definition replied :: "64 word \<Rightarrow> sanitised \<Rightarrow> agentic_tool_reply_C \<Rightarrow> agentic_tool_reply_C" where
  "replied request out old = (case answer out of
     None \<Rightarrow> status_C_update (\<lambda>_. AGENTIC_TOOL_REFUSED) old
   | Some v \<Rightarrow> value_C_update (\<lambda>_. v) (status_C_update (\<lambda>_. AGENTIC_TOOL_OK)
       (if request mod 256 = 2 then agentic_tool_reply_C.length_C_update (\<lambda>_. v) old else old)))"

definition handled :: "64 word \<Rightarrow> 64 word \<Rightarrow> agentic_tool_reply_C ptr \<Rightarrow> message option \<Rightarrow> globals \<Rightarrow> globals \<Rightarrow> bool" where
  "handled badge request reply shared s t \<longleftrightarrow> (
     let used = sent_count_' s.[unat badge]; out = sanitises (unat used) request shared in
     sent_count_' t = (if released out = None then sent_count_' s else Arrays.update (sent_count_' s) (unat badge) (used + 1)) \<and>
     phantom_machine_state_' t = taken_update (\<lambda>l. case shared of None \<Rightarrow> l | Some d \<Rightarrow> l @ [(badge, d)]) (phantom_machine_state_' s) \<and>
     h_val (mem t) reply = replied request out (h_val (mem s) reply) \<and>
     (sink_of s \<noteq> NULL \<longrightarrow> h_val (mem t) (sink_of s) =
       (case released out of None \<Rightarrow> h_val (mem s) (sink_of s) | Some d \<Rightarrow> shown d (h_val (mem s) (sink_of s)))) \<and>
     unused t = unused s \<and>
     (\<forall>a. a \<notin> unused s \<longrightarrow> a \<notin> ptr_span reply \<longrightarrow> (sink_of s \<noteq> NULL \<longrightarrow> a \<notin> ptr_span (sink_of s)) \<longrightarrow> mem t a = mem s a))"

context sanitiser_global_addresses begin

lemma remaining_c [runs_to_vcg]:
  "badge < 256 \<Longrightarrow> remaining' badge \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> r = 8 - sent_count_' s.[unat badge]\<rbrace>"
  unfolding remaining'_def by runs_to_vcg

lemma write_sink_c':
  assumes "readable p (unat n)" "n \<le> 256" "sink_of s = k"
    and "k \<noteq> NULL \<Longrightarrow> c_guard k \<and> {ptr_val p ..+ unat n} \<inter> ptr_span k = {}"
  shows "write_sink' p n \<bullet> s \<lbrace>\<lambda>Res _ t. moved {a. k \<noteq> NULL \<and> a \<in> ptr_span k} s t \<and>
    (k \<noteq> NULL \<longrightarrow> h_val (mem t) k = shown (text_at (mem s) p (unat n)) (h_val (mem s) k))\<rbrace>"
  by (rule runs_to_weaken[OF write_sink_c[OF assms]]) (auto split: if_splits)

lemma send_text_c:
  assumes placed: "placed s reply" and badge: "badge < 256" and used: "unat (sent_count_' s.[unat badge]) < 8"
    and request: "request mod 256 = 2" "len = request div 256" and refused: "status_C (h_val (mem s) reply) = AGENTIC_TOOL_REFUSED"
  shows "handle_send_text' badge len reply \<bullet> s \<lbrace>\<lambda>Res _ t. \<exists>shared. handled badge request reply shared s t\<rbrace>"
  unfolding handle_send_text'_def
proof (rule with_local, goal_cases)
  case (1 q u)
  let ?p = "PTR_COERCE(8 word[256] \<rightarrow> 8 word) q"
  have apart: "ptr_span reply \<inter> ptr_span q = {}" "sink_of s \<noteq> NULL \<Longrightarrow> ptr_span (sink_of s) \<inter> ptr_span q = {}"
      "sink_of s \<noteq> NULL \<Longrightarrow> ptr_span (sink_of s) \<inter> ptr_span reply = {}" "c_guard reply"
    using 1 placed unfolding placed_def by auto
  have same: "h_val (mem u) reply = h_val (mem s) reply"
    by (rule h_val_same) (use 1(4) apart(1) in blast)
  have same': "sink_of s \<noteq> NULL \<Longrightarrow> h_val (mem u) (sink_of s) = h_val (mem s) (sink_of s)"
    by (rule h_val_same) (use 1(4) apart(2) in blast)
  have same_phantom: "phantom_machine_state_' u = phantom_machine_state_' s" "sent_count_' u = sent_count_' s" using 1 by simp_all
  have keep: "h_val m reply = h_val m' reply" "sink_of s \<noteq> NULL \<Longrightarrow> h_val m (sink_of s) = h_val m' (sink_of s)"
    if "\<forall>a. a \<notin> ptr_span q \<longrightarrow> m a = m' a" for m m'
    by (rule h_val_same; use that apart in blast)+
  have own: "a \<notin> ptr_span q" if "a \<notin> unused s" for a using that 1(3) by blast
  have text_there: "text_at (heap_update_list (ptr_val q) b m) ?p (unat len) = b" if "length b = unat len" "\<not> 256 < len" for b m
    using taken_text[of b "unat len" ?p m] that by (simp add: word_less_nat_alt)
  have listed: "ptr_span p \<inter> ptr_span q = {} \<Longrightarrow> h_val (heap_update_list (ptr_val q) b m) p = h_val m p" "x \<notin> ptr_span q \<Longrightarrow> heap_update_list (ptr_val q) b m x = m x"
    if "length b = unat len" "\<not> 256 < len" for b m x and p :: "'x :: mem_type ptr"
    using array_span[of "length b" q] that by (auto simp: word_less_nat_alt intro!: h_val_apart(2) heap_update_nmem_same)
  note write_sink_c'[where k="sink_of s", runs_to_vcg]
  note [simp] = hrs_mem_update text_there same_phantom badge apart(4)
  have refuse: "\<exists>shared. handled badge request reply shared s (u\<lparr>t_hrs_' := h\<rparr>)"
    if "\<forall>a. a \<notin> ptr_span q \<longrightarrow> hrs_mem h a = mem u a" "stack_free (hrs_htd h) = unused s" for h
  proof
    show "handled badge request reply None s (u\<lparr>t_hrs_' := h\<rparr>)"
      using that keep[OF that(1)] same same' request refused used own 1(4)
      by (cases "h_val (mem s) reply") (auto simp: handled_def Let_def sanitises_def replied_def)
  qed
  have refuse_text: "\<exists>shared. handled badge request reply shared s
       (phantom_machine_state_'_update (taken_update (\<lambda>l. l @ [(badge, b)])) u\<lparr>t_hrs_' := h\<rparr>)"
    if "length b = unat len" "\<not> 256 < unat len" "\<not> text_ok b" "stack_free (hrs_htd h) = unused s"
      "\<forall>a. a \<notin> ptr_span q \<longrightarrow> hrs_mem h a = heap_update_list (ptr_val q) (replicate (unat len) 0) (heap_update_list (ptr_val q) b (mem u)) a" for b h
  proof
    have small: "\<not> 256 < len" using that(2) by (simp add: word_less_nat_alt)
    show "handled badge request reply (Some b) s (phantom_machine_state_'_update (taken_update (\<lambda>l. l @ [(badge, b)])) u\<lparr>t_hrs_' := h\<rparr>)"
      using that(3-5) keep[OF that(5)] same same' request refused used own 1(4) apart small that(1)
      by (cases "h_val (mem s) reply") (auto simp: handled_def Let_def sanitises_def replied_def listed)
  qed
  have accept_text: "\<exists>shared. handled badge request reply shared s
       (sent_count_'_update (fupdate (unat badge) (\<lambda>v. v + 1)) t\<lparr>t_hrs_' := h\<rparr>)"
    if "len \<noteq> 0" "length b = unat len" "\<not> 256 < unat len" "text_ok b" "stack_free (hrs_htd h) = unused s"
      and there: "\<forall>a. a \<notin> ptr_span q \<longrightarrow> hrs_mem h a = heap_update_list (ptr_val q) (replicate (unat len) 0)
         (heap_update reply v (heap_update reply v' (heap_update reply v'' (mem t)))) a"
      and v: "v = value_C_update (\<lambda>a. len) (agentic_tool_reply_C.length_C_update (\<lambda>a. len) (status_C_update (\<lambda>a. AGENTIC_TOOL_OK) (h_val (mem t) reply)))"
      and t: "moved {a. sink_page (phantom_machine_state_' s) \<noteq> NULL \<and> a \<in> ptr_span (sink_of s)} (t_hrs_'_update (hrs_mem_update (heap_update_list (ptr_val q) b))
         (phantom_machine_state_'_update (taken_update (\<lambda>l. l @ [(badge, b)])) u)) t"
      and out: "sink_page (phantom_machine_state_' s) \<noteq> NULL \<longrightarrow> h_val (mem t) (sink_of s) = shown b (h_val (heap_update_list (ptr_val q) b (mem u)) (sink_of s))" for b h t v v' v''
  proof
    have small: "\<not> 256 < len" using that(3) by (simp add: word_less_nat_alt)
    have "h_val (mem t) reply = h_val (heap_update_list (ptr_val q) b (mem u)) reply"
      by (rule h_val_same) (use t apart(3) in \<open>auto simp: moved_def\<close>)
    then have reply: "h_val (mem t) reply = h_val (mem s) reply" using apart(1) small that(2) same by (simp add: listed)
    have elsewhere: "mem t a = mem s a" if "a \<notin> unused s" "sink_of s \<noteq> NULL \<longrightarrow> a \<notin> ptr_span (sink_of s)" for a
      using t that own 1(4) small \<open>length b = unat len\<close> by (auto simp: moved_def listed)
    have sink: "h_val (hrs_mem h) (sink_of s) = shown b (h_val (mem s) (sink_of s))" if "sink_of s \<noteq> NULL"
      using keep(2)[OF there that] out same' apart(2,3)[OF that] that small \<open>length b = unat len\<close>
      by (simp add: listed h_val_apart(1))
    have some_byte: "b \<noteq> []" using that(1,2) by (auto simp: unat_eq_zero)
    have sent: "sanitises (unat (sent_count_' s.[unat badge])) request (Some b) = \<lparr>answer = Some len, released = Some b\<rparr>"
      using that(1-4) used request some_byte by (auto simp: sanitises_def Let_def)
    have told: "h_val (hrs_mem h) reply = v"
      using keep(1)[OF there] apart(1) small that(2) by (simp add: listed h_val_heap_update)
    have rest: "hrs_mem h a = mem s a" if "a \<notin> unused s" "a \<notin> ptr_span reply" "sink_of s \<noteq> NULL \<longrightarrow> a \<notin> ptr_span (sink_of s)" for a
      using there[rule_format, of a] own[OF that(1)] that elsewhere[of a] small \<open>length b = unat len\<close> by (auto simp: listed other_byte)
    show "handled badge request reply (Some b) s (sent_count_'_update (fupdate (unat badge) (\<lambda>v. v + 1)) t\<lparr>t_hrs_' := h\<rparr>)"
      using t that(5) told sink rest request
      by (cases "h_val (mem s) reply") (simp add: handled_def Let_def sent replied_def v reply moved_def fupdate_def)
  qed
  show ?case
    using 1(1)
    apply runs_to_vcg
    subgoal by (simp add: refuse)
    subgoal by (simp add: refuse)
    subgoal by (simp add: refuse)
    apply (simp_all add: bytes_in_array word_less_nat_alt refuse_text word_le_nat_alt)
    subgoal using placed by (auto simp: placed_def)
    subgoal for b using array_span[of "unat len" q] apart(2) by auto
    subgoal by (simp add: moved_def)
    subgoal premises p for b t h h' by (rule accept_text[OF _ _ _ _ _ _ refl, simplified, OF p(2,4,3,5,9,8,6,7)[simplified]])
    done
qed

lemma handled_after:
  assumes "placed s reply"
    and "handled badge request reply shared (t_hrs_'_update (hrs_mem_update (heap_update reply (status_C_update (\<lambda>_. x) (h_val (mem s) reply)))) s) t"
  shows "handled badge request reply shared s t"
proof -
  have "h_val (heap_update reply v (mem s)) (sink_of s) = h_val (mem s) (sink_of s)" if "sink_of s \<noteq> NULL" for v
    using assms(1) that unfolding placed_def by (intro h_val_apart(1)) blast
  then show ?thesis
    using assms(2) by (cases "h_val (mem s) reply")
      (auto simp: handled_def Let_def hrs_mem_update h_val_heap_update other_byte replied_def split: option.splits)
qed

lemma send_byte_c:
  assumes placed: "placed s reply" and badge: "badge < 256" and used: "unat (sent_count_' s.[unat badge]) < 8"
    and request: "request mod 256 = 1" "v = request div 256" "v \<le> 255" and ptr: "f = (\<lambda>q. do {
        _ \<leftarrow> modify (\<lambda>s. s\<lparr>sent_count_' := Arrays.update (sent_count_' s) (unat badge) (sent_count_' s.[unat badge] + 1)\<rparr>);
        _ \<leftarrow> guard (\<lambda>_. c_guard q);
        ret \<leftarrow> write_sink' q 1;
        _ \<leftarrow> modify (\<lambda>s. t_hrs_'_update (hrs_mem_update (heap_update reply (status_C_update (\<lambda>_. AGENTIC_TOOL_OK) (h_val (hrs_mem (t_hrs_' s)) reply)))) s);
        modify (\<lambda>s. t_hrs_'_update (hrs_mem_update (heap_update reply (value_C_update (\<lambda>_. v) (h_val (hrs_mem (t_hrs_' s)) reply)))) s) })"
  shows "globals.with_fresh_stack_ptr (Suc 0) (\<lambda>_. {[UCAST(64 \<rightarrow> 8) v]}) f \<bullet> s \<lbrace>\<lambda>Res _ t. \<exists>shared. handled badge request reply shared s t\<rbrace>"
  unfolding ptr
proof (rule with_local[unfolded One_nat_def], goal_cases)
  case (1 q u)
  have apart: "ptr_span reply \<inter> ptr_span q = {}" "sink_of s \<noteq> NULL \<Longrightarrow> ptr_span (sink_of s) \<inter> ptr_span q = {}"
      "sink_of s \<noteq> NULL \<Longrightarrow> ptr_span (sink_of s) \<inter> ptr_span reply = {}" "c_guard reply"
    using 1 placed unfolding placed_def by auto
  have same: "h_val (mem u) reply = h_val (mem s) reply"
    by (rule h_val_same) (use 1(4) apart(1) in blast)
  have same': "sink_of s \<noteq> NULL \<Longrightarrow> h_val (mem u) (sink_of s) = h_val (mem s) (sink_of s)"
    by (rule h_val_same) (use 1(4) apart(2) in blast)
  have same_phantom: "phantom_machine_state_' u = phantom_machine_state_' s" "sent_count_' u = sent_count_' s" using 1 by simp_all
  have keep: "h_val m reply = h_val m' reply" "sink_of s \<noteq> NULL \<Longrightarrow> h_val m (sink_of s) = h_val m' (sink_of s)"
    if "\<forall>a. a \<notin> ptr_span q \<longrightarrow> m a = m' a" for m m'
    by (rule h_val_same; use that apart in blast)+
  have own: "a \<notin> ptr_span q" if "a \<notin> unused s" for a using that 1(3) by blast
  have one: "readable q (Suc 0)" "text_at (mem u) q (Suc 0) = [ucast v]"
    using 1(1,2) by (simp_all add: readable_def text_at_def h_val_byte)
  have sent: "sanitises (unat (sent_count_' s.[unat badge])) request None = \<lparr>answer = Some v, released = Some [ucast v]\<rparr>"
    using request used by (simp add: sanitises_def Let_def)
  note write_sink_c'[where k="sink_of s", runs_to_vcg]
  note [simp] = hrs_mem_update same_phantom badge apart(4)
  have sends: "\<exists>shared. handled badge request reply shared s (t\<lparr>t_hrs_' := h\<rparr>)"
    if "stack_free (hrs_htd h) = unused s"
      and there: "\<forall>a. a \<notin> ptr_span q \<longrightarrow> hrs_mem h a = heap_update reply w (heap_update reply w' (mem t)) a"
      and w: "w = value_C_update (\<lambda>_. v) (status_C_update (\<lambda>a. AGENTIC_TOOL_OK) (h_val (mem t) reply))"
      and t: "moved {a. sink_page (phantom_machine_state_' s) \<noteq> NULL \<and> a \<in> ptr_span (sink_of s)} (u\<lparr>sent_count_' := Arrays.update (sent_count_' s) (unat badge) (sent_count_' s.[unat badge] + 1)\<rparr>) t"
      and out: "sink_page (phantom_machine_state_' s) \<noteq> NULL \<longrightarrow> h_val (mem t) (sink_of s) = shown [ucast v] (h_val (mem u) (sink_of s))" for h t w w'
  proof
    have "h_val (mem t) reply = h_val (mem u) reply"
      by (rule h_val_same) (use t apart(3) in \<open>auto simp: moved_def\<close>)
    then have reply: "h_val (mem t) reply = h_val (mem s) reply" using same by simp
    have sink: "h_val (hrs_mem h) (sink_of s) = shown [ucast v] (h_val (mem s) (sink_of s))" if "sink_of s \<noteq> NULL"
      using keep(2)[OF there that] out same' apart(2,3)[OF that] that by (simp add: h_val_apart(1))
    have told: "h_val (hrs_mem h) reply = w"
      using keep(1)[OF there] by (simp add: h_val_heap_update)
    have rest: "hrs_mem h a = mem s a" if "a \<notin> unused s" "a \<notin> ptr_span reply" "sink_of s \<noteq> NULL \<longrightarrow> a \<notin> ptr_span (sink_of s)" for a
      using there[rule_format, of a] own[OF that(1)] that t 1(4) by (auto simp: other_byte moved_def)
    show "handled badge request reply None s (t\<lparr>t_hrs_' := h\<rparr>)"
      using t that(1) told sink rest request
      by (cases "h_val (mem s) reply") (simp add: handled_def Let_def sent replied_def w reply moved_def)
  qed
  show ?case
    using 1(1)
    apply runs_to_vcg
    apply (simp_all add: one)
    subgoal using placed by (auto simp: placed_def)
    subgoal using apart(2) by auto
    subgoal by (simp add: moved_def 1)
    subgoal premises p for t h h' by (rule sends[OF _ _ refl, simplified, OF p(5,4,2,3)[simplified]])
    done
qed

lemma left: "unat c \<le> 8 \<Longrightarrow> UCAST(32 \<rightarrow> 64) (8 - c) = of_nat (8 - unat c)" "unat c \<le> 8 \<Longrightarrow> 8 - c = 0 \<longleftrightarrow> 8 \<le> unat c"
  for c :: "32 word"
proof -
  assume "unat c \<le> 8"
  then have "c = of_nat (unat c)" "unat c \<in> {0, 1, 2, 3, 4, 5, 6, 7, 8}" by auto
  then obtain k where c: "c = of_nat k" "k \<in> {0, 1, 2, 3, 4, 5, 6, 7, 8}" by blast
  show "UCAST(32 \<rightarrow> 64) (8 - c) = of_nat (8 - unat c)" using c(2) unfolding c(1) by auto
  show "8 - c = 0 \<longleftrightarrow> 8 \<le> unat c" using c(2) unfolding c(1) by auto
qed

lemma below: "c \<noteq> 8 \<Longrightarrow> unat c \<le> 8 \<Longrightarrow> unat c < 8" for c :: "32 word"
  by (cases "unat c = 8") (auto simp: word_unat_eq_iff)

theorem sanitiser_handle:
  assumes placed: "placed s reply" and badge: "badge < 256" and used: "unat (sent_count_' s.[unat badge]) \<le> 8"
  shows "handle' badge request reply \<bullet> s \<lbrace>\<lambda>Res _ t. \<exists>shared. handled badge request reply shared s t\<rbrace>"
proof -
  define s1 where "s1 = t_hrs_'_update (hrs_mem_update (heap_update reply (status_C_update (\<lambda>_. AGENTIC_TOOL_REFUSED) (h_val (mem s) reply)))) s"
  have s1: "placed s1 reply" "sent_count_' s1 = sent_count_' s" "status_C (h_val (mem s1) reply) = AGENTIC_TOOL_REFUSED"
    using placed by (simp_all add: placed_def s1_def hrs_mem_update h_val_heap_update)
  have after: "handled badge request reply shared s t" if "handled badge request reply shared s1 t" for shared t
    using handled_after[OF placed that[unfolded s1_def]] .
  have refuse: "\<exists>shared. handled badge request reply shared s s1"
    if "request mod 256 \<noteq> 3" "8 \<le> unat (sent_count_' s.[unat badge]) \<or> \<not> (request mod 256 = 1 \<and> request div 256 \<le> 255) \<and> request mod 256 \<noteq> 2"
    using that s1(3) by (intro exI[of _ None] after) (cases "h_val (mem s1) reply", auto simp: handled_def Let_def sanitises_def replied_def s1(2))
  have s1_there: "t_hrs_'_update (\<lambda>a. hrs_mem_update (heap_update reply (status_C_update (\<lambda>a. AGENTIC_TOOL_REFUSED) (h_val (hrs_mem a) reply))) a) s = s1"
    by (cases s) (simp add: s1_def)
  have count: "handled badge request reply None s t"
    if "request mod 256 = 3" "t = t_hrs_'_update h s" "unused t = unused s"
      "\<forall>a. a \<notin> ptr_span reply \<longrightarrow> mem t a = mem s a"
      "h_val (mem t) reply = value_C_update (\<lambda>_. of_nat (8 - unat (sent_count_' s.[unat badge]))) (status_C_update (\<lambda>_. AGENTIC_TOOL_OK) (h_val (mem s) reply))" for t h
  proof -
    have "h_val (mem t) (sink_of s) = h_val (mem s) (sink_of s)" if "sink_of s \<noteq> NULL"
      using that placed \<open>\<forall>a. _ \<longrightarrow> mem t a = mem s a\<close> unfolding placed_def by (intro h_val_same) blast
    then show ?thesis using that by (simp add: handled_def Let_def sanitises_def replied_def)
  qed
  note [simp] = AGENTIC_SANITISER_REMAINING_def AGENTIC_SANITISER_SEND_def AGENTIC_SANITISER_SEND_TEXT_def
  show ?thesis
    unfolding handle'_def request_parts
    apply runs_to_vcg
    apply (simp_all only: s1_there)
    using placed badge used
    apply (simp_all add: left placed_def[of s reply])
    subgoal
      by (rule exI[of _ None], rule count) (auto simp: hrs_mem_update h_val_heap_update other_byte left)
    subgoal
      by (rule runs_to_weaken[OF send_byte_c[where v="request div 256", OF s1(1) badge _ _ refl _ refl]])
        (auto simp: s1(2) intro: after below)
    subgoal
      by (rule runs_to_weaken[OF send_text_c[OF s1(1) badge _ _ refl s1(3)]]) (auto simp: s1(2) intro: after below)
    subgoal by (rule refuse) auto
    subgoal by (rule refuse) (auto simp: left)
    done
qed

theorem sanitiser_close:
  "badge < 256 \<Longrightarrow> close_badge' badge \<bullet> s \<lbrace>\<lambda>Res r t. r = 1 \<and> t = s\<lparr>sent_count_' := Arrays.update (sent_count_' s) (unat badge) 8\<rparr>\<rbrace>"
  unfolding close_badge'_def by runs_to_vcg

end

text \<open>What is needed before a request still holds after it, so the theorem covers any run of requests.\<close>

lemma handled_again:
  assumes "handled badge request reply shared s t" "badge < 256" "\<forall>b < 256. unat (sent_count_' s.[b]) \<le> 8" "placed s reply'"
  shows "\<forall>b < 256. unat (sent_count_' t.[b]) \<le> 8" "placed t reply'"
proof -
  let ?c = "sent_count_' s.[unat badge]"
  have "unat (?c + 1) \<le> 8" if "unat ?c < 8"
    using that by (simp add: unat_word_ariths)
  moreover have "unat ?c < 8" if "released (sanitises (unat ?c) request shared) \<noteq> None"
    using released_accepted that by blast
  moreover have "sent_count_' t = (if released (sanitises (unat ?c) request shared) = None then sent_count_' s
      else Arrays.update (sent_count_' s) (unat badge) (?c + 1))"
    using assms(1) by (simp add: handled_def Let_def)
  ultimately have "unat (sent_count_' t.[b]) \<le> 8" if "b < 256" for b
    using assms(2,3) that by (cases "b = unat badge") (auto split: if_splits)
  then show "\<forall>b < 256. unat (sent_count_' t.[b]) \<le> 8"
    by blast
  show "placed t reply'" using assms(1,4) by (simp add: handled_def Let_def placed_def)
qed

section \<open>A run of requests\<close>

text \<open>
  \<open>serves s out t\<close>: from \<open>s\<close> to \<open>t\<close> the server took any requests and clean-ups, for any clients in any
  order, and released the messages \<open>out\<close>. In between, everything but its own counters may change.
\<close>

inductive serves :: "globals \<Rightarrow> (64 word \<times> message) list \<Rightarrow> globals \<Rightarrow> bool" for s where
  start: "serves s [] s"
| request: "serves s out t \<Longrightarrow> badge < 256 \<Longrightarrow> handled badge request reply shared t u \<Longrightarrow>
    serves s (out @ (case released (sanitises (unat (sent_count_' t.[unat badge])) request shared) of
      None \<Rightarrow> [] | Some m \<Rightarrow> [(badge, m)])) u"
| close: "serves s out t \<Longrightarrow> badge < (256 :: 64 word) \<Longrightarrow>
    serves s out (t\<lparr>sent_count_' := Arrays.update (sent_count_' t) (unat badge) 8\<rparr>)"
| other: "serves s out t \<Longrightarrow> sent_count_' u = sent_count_' t \<Longrightarrow> serves s out u"

definition released_for :: "64 word \<Rightarrow> (64 word \<times> message) list \<Rightarrow> nat" where
  "released_for b out = length (filter (\<lambda>(c, _). c = b) out)"

lemma update_at: "i < 256 \<Longrightarrow> j < 256 \<Longrightarrow> (Arrays.update a i v).[j] = (if j = i then v else a.[j])" for a :: "'a[256]"
  by (cases "j = i") simp_all

text \<open>
  So each client gets at most eight messages through, all of which pass the filter, and none after a
  clean-up, which sets its counter to 8.
\<close>

theorem at_most_eight:
  assumes "serves s out t" "\<forall>b < 256. unat (sent_count_' s.[b]) \<le> 8"
  shows "list_all (\<lambda>(_, m). accepts m) out" "\<forall>b < 256. unat (sent_count_' t.[b]) \<le> 8"
    "b < 256 \<Longrightarrow> released_for b out + unat (sent_count_' s.[unat b]) \<le> unat (sent_count_' t.[unat b])"
proof -
  have "list_all (\<lambda>(_, m). accepts m) out \<and> (\<forall>b < 256. unat (sent_count_' t.[b]) \<le> 8) \<and>
    (\<forall>b < 256. released_for b out + unat (sent_count_' s.[unat b]) \<le> unat (sent_count_' t.[unat b]))"
    using assms
  proof induction
    case start
    then show ?case by (simp add: released_for_def)
  next
    case (request out t badge request reply shared u)
    let ?c = "sent_count_' t.[unat badge]" and ?m = "released (sanitises (unat (sent_count_' t.[unat badge])) request shared)"
    have counts: "sent_count_' u = (if ?m = None then sent_count_' t else Arrays.update (sent_count_' t) (unat badge) (?c + 1))"
      using request(3) by (simp add: handled_def Let_def)
    have badge: "unat badge < 256" using request(2) by (simp add: word_less_nat_alt)
    show ?case
    proof (cases ?m)
      case None
      then show ?thesis using request(4)[OF request(5)] counts by simp
    next
      case (Some m)
      then have m: "accepts m" "unat ?c < 8" using released_accepted by blast+
      have one: "unat (?c + 1) = unat ?c + 1" using m(2) by (simp add: unat_word_ariths)
      have same: "sent_count_' u.[j] = (if j = unat badge then ?c + 1 else sent_count_' t.[j])" if "j < 256" for j
        using counts Some that badge by (simp add: update_at)
      have IH: "list_all (\<lambda>(_, m). accepts m) out" "\<And>b. b < 256 \<Longrightarrow> unat (sent_count_' t.[b]) \<le> 8"
        "\<And>b. b < 256 \<Longrightarrow> released_for b out + unat (sent_count_' s.[unat b]) \<le> unat (sent_count_' t.[unat b])"
        using request(4)[OF request(5)] by blast+
      have more: "released_for b (out @ [(badge, m)]) = (if b = badge then Suc (released_for b out) else released_for b out)" for b
        by (simp add: released_for_def)
      have less: "unat b < 256" if "b < 256" for b :: "64 word" using that by (simp add: word_less_nat_alt)
      have now: "unat (sent_count_' u.[j]) = (if j = unat badge then unat ?c + 1 else unat (sent_count_' t.[j]))" if "j < 256" for j
        unfolding same[OF that] using one by (simp only: split: if_split) simp
      have eight: "n \<le> 8 \<Longrightarrow> k < 8 \<Longrightarrow> (if P then k + 1 else n) \<le> 8" for n k :: nat and P by simp
      have grows: "r + k \<le> unat (sent_count_' t.[unat b]) \<Longrightarrow>
          (if b = badge then Suc r else r) + k \<le> (if unat b = unat badge then unat ?c + 1 else unat (sent_count_' t.[unat b]))" for r k b
        by (cases "b = badge") (simp_all add: word_unat_eq_iff[symmetric])
      show ?thesis
        unfolding Some option.case more
      proof (intro conjI allI impI)
        show "list_all (\<lambda>(_, m). accepts m) (out @ [(badge, m)])" using IH(1) m by simp
        show "unat (sent_count_' u.[b]) \<le> 8" if "b < 256" for b
          unfolding now[OF that] using IH(2)[OF that] m(2) by (rule eight)
        show "(if b = badge then Suc (released_for b out) else released_for b out) + unat (sent_count_' s.[unat b]) \<le> unat (sent_count_' u.[unat b])"
          if "b < 256" for b
          unfolding now[OF less[OF that]] using IH(3)[OF that] by (rule grows)
      qed
    qed
  next
    case (close out t badge)
    then have "unat badge < 256" by (simp add: word_less_nat_alt)
    then have now: "Arrays.update (sent_count_' t) (unat badge) 8.[j] = (if j = unat badge then 8 else sent_count_' t.[j])" if "j < 256" for j
      using that by (simp add: update_at)
    have IH: "list_all (\<lambda>(_, m). accepts m) out" "\<And>b. b < 256 \<Longrightarrow> unat (sent_count_' t.[b]) \<le> 8"
      "\<And>b. b < 256 \<Longrightarrow> released_for b out + unat (sent_count_' s.[unat b]) \<le> unat (sent_count_' t.[unat b])"
      using close(3)[OF close(4)] by blast+
    have less: "unat b < 256" if "b < 256" for b :: "64 word" using that by (simp add: word_less_nat_alt)
    show ?case
    proof (intro conjI allI impI)
      show "list_all (\<lambda>(_, m). accepts m) out" by (rule IH(1))
      show "unat (sent_count_' (t\<lparr>sent_count_' := Arrays.update (sent_count_' t) (unat badge) 8\<rparr>).[b]) \<le> 8" if "b < 256" for b
        using IH(2)[OF that] now[OF that] by simp
      show "released_for b out + unat (sent_count_' s.[unat b])
          \<le> unat (sent_count_' (t\<lparr>sent_count_' := Arrays.update (sent_count_' t) (unat badge) 8\<rparr>).[unat b])" if "b < 256" for b
        using IH(3)[OF that] order_trans[OF IH(3)[OF that] IH(2)[OF less[OF that]]] now[OF less[OF that]] by (cases "b = badge") auto
    qed
  next
    case other
    then show ?case by simp
  qed
  then show "list_all (\<lambda>(_, m). accepts m) out" "\<forall>b < 256. unat (sent_count_' t.[b]) \<le> 8"
    "b < 256 \<Longrightarrow> released_for b out + unat (sent_count_' s.[unat b]) \<le> unat (sent_count_' t.[unat b])"
    by blast+
qed

end
