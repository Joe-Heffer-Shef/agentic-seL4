(*
 * What a clean-up of code-exec leaves (sandbox/tools/code-exec/tool.c). code-exec can hold the code of up
 * to four calls. A clean-up with an abort drops all that a client left there, and clears it.
 *)

theory Agentic_Held_Code
  imports Agentic_seL4_Platform_C.Agentic_Code_Exec_C Agentic_seL4_Platform_C.Agentic_Tool_Memory
begin

context code_exec_global_addresses begin

abbreviation mem :: "globals \<Rightarrow> 64 word \<Rightarrow> 8 word" where "mem s \<equiv> hrs_mem (t_hrs_' s)"

text \<open>The place for the code of one call, and what is in it.\<close>

abbreviation place :: "nat \<Rightarrow> held_exec_C ptr" where
  "place i \<equiv> PTR(held_exec_C) &(held_pool_'\<rightarrow>[replicate i CHR ''1''])"

abbreviation kept :: "globals \<Rightarrow> nat \<Rightarrow> held_exec_C" where
  "kept s i \<equiv> h_val (mem s) (place i)"

lemma place_is: "i < 4 \<Longrightarrow> place i = PTR_COERCE(held_exec_C[4] \<rightarrow> held_exec_C) held_pool_' +\<^sub>p int i"
  by (rule field_lvalue_array_index') simp

lemma place_guard: "i < 4 \<Longrightarrow> c_guard held_pool_' \<Longrightarrow> c_guard (place i)"
  by (subst place_is) (auto intro!: c_guard_array)

lemma place_holds: "i < 4 \<Longrightarrow> h_val (mem s) held_pool_'.[i] = kept s i"
  by (subst place_is) (auto simp: heap_access_Array_element' array_ptr_index_def)

lemma place_byte:
  assumes "i < 4" "a \<in> ptr_span (place i)"
  obtains k where "k < 536" "a = ptr_val held_pool_' + of_nat (i * 536 + k)"
  using assms(2) unfolding place_is[OF assms(1)] by (auto simp: intvl_def ptr_add_def)

lemma places_apart:
  assumes "i < 4" "j < 4" "i \<noteq> j"
  shows "ptr_span (place i) \<inter> ptr_span (place j) = {}"
proof (rule ccontr)
  assume "\<not> ?thesis"
  then obtain a where a: "a \<in> ptr_span (place i)" "a \<in> ptr_span (place j)" by blast
  obtain k where k: "k < 536" "a = ptr_val held_pool_' + of_nat (i * 536 + k)" using place_byte[OF assms(1) a(1)] .
  obtain l where l: "l < 536" "a = ptr_val held_pool_' + of_nat (j * 536 + l)" using place_byte[OF assms(2) a(2)] .
  have "(of_nat (i * 536 + k) :: 64 word) = of_nat (j * 536 + l)" using k(2) l(2) by (metis add_left_cancel)
  then have "i * 536 + k = j * 536 + l" using assms k(1) l(1) by (subst (asm) of_nat_inj) simp_all
  then show False using assms k(1) l(1) by arith
qed

lemma place_in: assumes "i < 4" shows "ptr_span (place i) \<subseteq> ptr_span held_pool_'"
proof
  fix a assume "a \<in> ptr_span (place i)"
  then obtain k where k: "k < 536" "a = ptr_val held_pool_' + of_nat (i * 536 + k)" by (rule place_byte[OF assms])
  then show "a \<in> ptr_span held_pool_'" unfolding k(2) using assms by (intro intvlI) simp
qed

text \<open>One place is cleared: the first bytes of the code become 0, and it counts as free.\<close>

definition cleared :: "held_exec_C \<Rightarrow> held_exec_C \<Rightarrow> bool" where
  "cleared old new \<longleftrightarrow> active_C new = 0 \<and> badge_C new = 0 \<and> len_C new = 0 \<and> (\<forall>k < unat (len_C old). code_C new.[k] = 0)"

lemma mem_only:
  "hrs_htd (F (t_hrs_' s)) = hrs_htd (t_hrs_' s) \<Longrightarrow>
    t_hrs_'_update F s = t_hrs_'_update (hrs_mem_update (\<lambda>_. hrs_mem (F (t_hrs_' s)))) s"
  by (cases "F (t_hrs_' s)", cases "t_hrs_' s", cases s) (simp add: hrs_mem_update_def hrs_mem_def hrs_htd_def)

lemma code_at: "&(h\<rightarrow>[''code_C'']) = ptr_val h + 24" for h :: "held_exec_C ptr"
  by (simp add: field_lvalue_def field_offset_def)

lemma code_byte: "k < 512 \<Longrightarrow> code_C (h_val m h).[k] = m (ptr_val h + 24 + of_nat k)"
  by (simp add: held_exec_C_h_val_fields(4)[symmetric] heap_access_Array_element h_val_byte code_at ptr_add_def)

lemma release_c:
  assumes guard: "c_guard h" and len: "len_C (h_val (mem s) h) \<le> 512"
  shows "release' h \<bullet> s \<lbrace>\<lambda>Res _ t. \<exists>m. t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) s \<and> cleared (h_val (mem s) h) (h_val m h)
    \<and> (\<forall>a. a \<notin> ptr_span h \<longrightarrow> m a = mem s a)\<rbrace>"
proof -
  define n where "n = unat (len_C (h_val (mem s) h))"
  have n: "n \<le> 512" using len unfolding n_def by (simp add: word_le_nat_alt)
  define W where "W = heap_update_list (ptr_val h + 24) (replicate n 0) (mem s)"
  have zero: "code_C (h_val W h).[k] = 0" if "k < n" for k
  proof -
    have "heap_list W n (ptr_val h + 24) = replicate n 0"
      using heap_list_update[of "replicate n (0 :: 8 word)" "ptr_val h + 24" "mem s"] n unfolding W_def by (simp add: addr_card)
    then have "heap_list W n (ptr_val h + 24) ! k = 0" using that by simp
    then show ?thesis using that n by (simp add: code_byte heap_list_nth)
  qed
  have out: "W a = mem s a" if "a \<notin> ptr_span h" for a
  proof -
    have "{ptr_val h + 24 ..+ n} \<subseteq> ptr_span h"
      using intvl_sub_offset[of 24 n 536 "ptr_val h"] n by simp
    then show ?thesis unfolding W_def using that by (intro heap_update_nmem_same) auto
  qed
  show ?thesis
    unfolding release'_def agentic_tool_wipe'_def
    apply runs_to_vcg
    subgoal by (rule guard)
    apply (subst mem_only)
     apply (simp add: hrs_mem_update_def hrs_htd_def split_def)
    apply (rule exI, rule conjI, rule refl)
    apply (simp add: hrs_mem_update code_at n_def[symmetric] W_def[symmetric] h_val_heap_update cleared_def zero other_byte out)
    done
qed

text \<open>A client has nothing there: no place that is in use carries its badge.\<close>

definition nothing_of :: "64 word \<Rightarrow> globals \<Rightarrow> bool" where
  "nothing_of badge s \<longleftrightarrow> (\<forall>i < 4. active_C (kept s i) \<noteq> 0 \<longrightarrow> badge_C (kept s i) \<noteq> badge)"

definition mine :: "64 word \<Rightarrow> globals \<Rightarrow> nat \<Rightarrow> bool" where
  "mine badge s i \<longleftrightarrow> active_C (kept s i) \<noteq> 0 \<and> badge_C (kept s i) = badge"

text \<open>What the clean-up has done when it has looked at the first \<open>n\<close> places.\<close>

definition dropped :: "64 word \<Rightarrow> globals \<Rightarrow> nat \<Rightarrow> globals \<Rightarrow> bool" where
  "dropped badge s n t \<longleftrightarrow> (\<exists>m. t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) s)
    \<and> (\<forall>i < 4. if i < n \<and> mine badge s i then cleared (kept s i) (kept t i) else kept t i = kept s i)
    \<and> (\<forall>a. a \<notin> ptr_span held_pool_' \<longrightarrow> mem t a = mem s a)"

lemma drop_next:
  assumes d: "dropped badge s n t" and n: "n < 4" and mine: "mine badge s n"
    and m: "cleared (kept t n) (h_val m (place n))" "\<forall>a. a \<notin> ptr_span (place n) \<longrightarrow> m a = mem t a"
  shows "dropped badge s (Suc n) (t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) t)"
proof -
  let ?u = "t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) t"
  have mem: "mem ?u = m" by (simp add: hrs_mem_update)
  have same: "kept ?u i = kept t i" if "i < 4" "i \<noteq> n" for i
    unfolding mem by (rule h_val_same) (use m(2) places_apart[OF that(1) n that(2)] in blast)
  have old: "kept t n = kept s n" using d n unfolding dropped_def by auto
  obtain k where k: "t = t_hrs_'_update (hrs_mem_update (\<lambda>_. k)) s" using d unfolding dropped_def by blast
  have one: "\<exists>m. ?u = t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) s"
    by (rule exI[of _ m]) (simp add: k hrs_mem_update_def split_def comp_def)
  have each: "if i < Suc n \<and> mine badge s i then cleared (kept s i) (kept ?u i) else kept ?u i = kept s i" if i: "i < 4" for i
  proof (cases "i = n")
    case True then show ?thesis using mine m(1) old mem by simp
  next
    case False
    have "if i < n \<and> mine badge s i then cleared (kept s i) (kept t i) else kept t i = kept s i" using d i unfolding dropped_def by blast
    then show ?thesis unfolding same[OF i False] using False by (simp add: less_Suc_eq)
  qed
  have outside: "mem ?u a = mem s a" if "a \<notin> ptr_span held_pool_'" for a
  proof -
    have "a \<notin> ptr_span (place n)" using that place_in[OF n] by blast
    then have "m a = mem t a" using m(2) by blast
    then show ?thesis using d that unfolding dropped_def mem by simp
  qed
  show ?thesis unfolding dropped_def using one each outside by blast
qed

lemma skip_next:
  assumes d: "dropped badge s n t" and "\<not> mine badge s n"
  shows "dropped badge s (Suc n) t"
  using assms unfolding dropped_def by (auto simp: less_Suc_eq split: if_splits)

theorem run_drain: "drain' badge = return 1"
  by (simp add: ts.drain'_def)

lemma all_dropped: "dropped badge s 4 t \<Longrightarrow> nothing_of badge t"
  unfolding dropped_def nothing_of_def mine_def cleared_def by metis

theorem run_abort:
  assumes guard: "c_guard held_pool_'" and lens: "\<And>i. i < 4 \<Longrightarrow> len_C (kept s i) \<le> 512"
  shows "abort_client' badge \<bullet> s \<lbrace>\<lambda>Res r t. r = 1 \<and> nothing_of badge t \<and> dropped badge s 4 t\<rbrace>"
proof -
  have release [runs_to_vcg]: "release' (place (unat i)) \<bullet> t \<lbrace>\<lambda>Res _ u. dropped badge s (Suc (unat i)) u\<rbrace>"
    if d: "dropped badge s (unat i) t" and i: "i < 4" and m: "mine badge s (unat i)" for i :: "64 word" and t
  proof -
    have n: "unat i < 4" using i by (simp add: word_less_nat_alt)
    have "kept t (unat i) = kept s (unat i)" using d n unfolding dropped_def by auto
    then have len: "len_C (kept t (unat i)) \<le> 512" using lens[OF n] by simp
    show ?thesis
      by (rule runs_to_weaken[OF release_c[OF place_guard[OF n guard] len]]) (auto intro: drop_next[OF d n m])
  qed
  have now: "mine badge s (unat i) \<longleftrightarrow> active_C (h_val (mem t) held_pool_'.[unat i]) \<noteq> 0 \<and> badge_C (h_val (mem t) held_pool_'.[unat i]) = badge"
    if d: "dropped badge s (unat i) t" and i: "i < 4" for i :: "64 word" and t
  proof -
    have n: "unat i < 4" using i by (simp add: word_less_nat_alt)
    have "kept t (unat i) = kept s (unat i)" using d n unfolding dropped_def by auto
    then show ?thesis unfolding place_holds[OF n] mine_def by simp
  qed
  have start: "dropped badge s 0 s"
    unfolding dropped_def by (auto intro!: exI[of _ "mem s"] simp: hrs_mem_update_def hrs_mem_def split_def)
  have step: "a + 1 \<le> 4 \<and> 4 - unat (a + 1) < 4 - unat a" if "a < 4" for a :: "64 word"
    using that unat_step[OF that] by (simp add: word_less_nat_alt word_le_nat_alt)
  have on: "4 - unat (a + 1) < 4 - unat a" "a + 1 \<le> 4" if "a < 4" for a :: "64 word" using step[OF that] by simp_all
  have last: "a = 4" if "a \<le> 4" "\<not> a < 4" for a :: "64 word" using that by simp
  show ?thesis
    unfolding ts.abort_client'_def
    supply runs_to_whileLoop_res[where R="measure (\<lambda>(i, _). 4 - unat i)" and I="\<lambda>i t. i \<le> 4 \<and> dropped badge s (unat i) t", runs_to_vcg]
    apply runs_to_vcg
    apply (simp_all add: start guard)
              apply (auto simp: now unat_step dest: last intro: on skip_next all_dropped)
    by (simp_all add: word_less_nat_alt)
qed

end

end
