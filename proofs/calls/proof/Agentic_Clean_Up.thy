(*
 * What the code that all tool servers share does (sandbox/tools/common/dispatch.c), for a tool of
 * which nothing is known: a clean-up, answers to calls that were held, and copies to and from
 * the clients' buffers.
 *)

theory Agentic_Clean_Up
  imports
    Agentic_seL4_Platform_C.Agentic_Dispatch_C
    Agentic_seL4_Platform_C.Agentic_Tool_Memory
begin

abbreviation mem :: "globals \<Rightarrow> 64 word \<Rightarrow> 8 word" where "mem s \<equiv> hrs_mem (t_hrs_' s)"

lemma badge_below [simp]: "b < 256 \<Longrightarrow> unat b < 256" for b :: "64 word"
  by (simp add: word_less_nat_alt)

definition drains :: "64 word \<Rightarrow> bool" where "drains steps \<longleftrightarrow> steps = 1 \<or> steps = 3"
definition aborts :: "64 word \<Rightarrow> bool" where "aborts steps \<longleftrightarrow> steps = 2 \<or> steps = 3"

lemma steps_known:
  fixes steps :: "64 word"
  shows "steps = 0 \<or> steps AND NOT 3 \<noteq> 0 \<longleftrightarrow> \<not> drains steps \<and> \<not> aborts steps"
    and "drains steps \<or> aborts steps \<Longrightarrow> steps AND 1 \<noteq> 0 \<longleftrightarrow> drains steps"
    and "drains steps \<or> aborts steps \<Longrightarrow> steps AND 2 \<noteq> 0 \<longleftrightarrow> aborts steps"
proof -
  have "steps AND NOT 3 = 0 \<longleftrightarrow> steps \<le> 3" by (word_bitwise, blast)
  also have "\<dots> \<longleftrightarrow> steps \<in> {0, 1, 2, 3}"
    using word_le_nat_alt[of steps 3] by (auto simp: word_unat_eq_iff)
  finally show "steps = 0 \<or> steps AND NOT 3 \<noteq> 0 \<longleftrightarrow> \<not> drains steps \<and> \<not> aborts steps"
    by (auto simp: drains_def aborts_def)
qed (auto simp: drains_def aborts_def)

context any_tool_global_addresses begin

definition session :: "globals \<Rightarrow> 64 word \<Rightarrow> session_C" where
  "session s badge = h_val (mem s) sessions_'.[unat badge]"

text \<open>The table of functions that a server passes: each is missing, or one of which nothing is known.\<close>

definition table :: "globals \<Rightarrow> agentic_tool_C ptr \<Rightarrow> bool" where
  "table s tool \<longleftrightarrow> c_guard tool \<and> c_guard sessions_' \<and> ptr_span tool \<subseteq> fixed (phantom_machine_state_' s) \<and>
     drain_C (h_val (mem s) tool) \<in> {NULL, any_tool.any_drain} \<and> abort_C (h_val (mem s) tool) \<in> {NULL, any_tool.any_abort}"

lemma is_client_c [runs_to_vcg]:
  "is_client' badge \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> r = (if badge \<noteq> 0 \<and> badge < 256 then 1 else 0)\<rbrace>"
  unfolding is_client'_def by runs_to_vcg

text \<open>\<open>after a m s\<close>: the tool made the call \<open>a\<close> in \<open>s\<close> and left the memory \<open>m\<close>.\<close>

definition after :: "asked \<Rightarrow> (64 word \<Rightarrow> 8 word) \<Rightarrow> globals \<Rightarrow> globals" where
  "after a m s = t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) (phantom_machine_state_'_update (\<lambda>p. p\<lparr>asked := asked p @ [a], left := m\<rparr>) s)"

lemma after_simps [simp]:
  "mem (after a m s) = m" "asked (phantom_machine_state_' (after a m s)) = asked (phantom_machine_state_' s) @ [a]"
  "left (phantom_machine_state_' (after a m s)) = m" "fixed (phantom_machine_state_' (after a m s)) = fixed (phantom_machine_state_' s)"
  by (simp_all add: after_def hrs_mem_update)

lemma any_after:
  assumes "table s tool" "t \<in> does_anything a s"
  shows "\<exists>m. t = after a m s \<and> table t tool \<and> h_val m tool = h_val (mem s) tool"
proof -
  obtain m where m: "\<forall>x \<in> fixed (phantom_machine_state_' s). m x = mem s x" "t = after a m s"
    using assms(2) by (auto simp: does_anything_def after_def)
  have "h_val m tool = h_val (mem s) tool"
    by (rule h_val_same) (use assms(1) m(1) in \<open>auto simp: table_def\<close>)
  then show ?thesis using assms(1) m(2) by (auto simp: table_def)
qed

lemma any_c:
  assumes "table s tool"
  shows "any_drain' badge \<bullet> s \<lbrace>\<lambda>Res r t. \<exists>m. t = after (Drain badge (r \<noteq> 0)) m s \<and> table t tool \<and> h_val m tool = h_val (mem s) tool\<rbrace>"
    "any_abort' badge \<bullet> s \<lbrace>\<lambda>Res r t. \<exists>m. t = after (Abort badge (r \<noteq> 0)) m s \<and> table t tool \<and> h_val m tool = h_val (mem s) tool\<rbrace>"
  unfolding any_drain'_def any_abort'_def by (auto simp: runs_to_iff dest!: any_after[OF assms])

text \<open>
  What a clean-up has done. \<open>d\<close> and \<open>a\<close> are what the tool's two functions returned. The server's own
  record of each client is as the tool left it, but for the client that is cleaned up.
\<close>

definition cleaned :: "agentic_tool_C ptr \<Rightarrow> 64 word \<Rightarrow> 64 word \<Rightarrow> globals \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> globals \<Rightarrow> bool" where
  "cleaned tool steps badge s d a ok t \<longleftrightarrow> (
     let can_drain = drain_C (h_val (mem s) tool) \<noteq> NULL; can_abort = abort_C (h_val (mem s) tool) \<noteq> NULL;
       calls = (if drains steps \<and> can_drain then [Drain badge d] else []) @ (if aborts steps \<and> can_abort then [Abort badge a] else []);
       before = (if calls = [] then mem s else left (phantom_machine_state_' t)) in
     asked (phantom_machine_state_' t) = asked (phantom_machine_state_' s) @ calls \<and>
     (ok \<longleftrightarrow> (drains steps \<longrightarrow> can_drain \<and> d) \<and> (aborts steps \<longrightarrow> can_abort \<and> a)) \<and>
     (aborts steps \<and> can_abort \<and> a \<longrightarrow> state_C (session t badge) = ANSWERED) \<and>
     (\<forall>x. x \<notin> ptr_span sessions_' \<longrightarrow> mem t x = before x) \<and>
     (\<forall>b < 256. b \<noteq> badge \<longrightarrow> session t b = h_val before sessions_'.[unat b]))"

lemma only_status_c [runs_to_vcg]:
  "only_status' status \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> r = agentic_tool_reply_C (word_of_int status) 0 0 0\<rbrace>"
  unfolding only_status'_def by runs_to_vcg

lemma unat_other: "b < 256 \<Longrightarrow> badge < 256 \<Longrightarrow> b \<noteq> badge \<Longrightarrow> unat b \<noteq> unat badge" for b badge :: "64 word"
  by simp

theorem clean_up:
  assumes table: "table s tool"
  shows "agentic_tool_clean_up' tool steps badge \<bullet> s \<lbrace>\<lambda>Res r t.
    if badge = 0 \<or> 256 \<le> badge \<or> \<not> drains steps \<and> \<not> aborts steps then r = 0 \<and> t = s
    else \<exists>d a. cleaned tool steps badge s d a (r \<noteq> 0) t\<rbrace>"
proof -
  have guards: "c_guard tool" "c_guard sessions_'" using table by (simp_all add: table_def)
  have fields: "drain_C (h_val (mem s) tool) = NULL \<or> drain_C (h_val (mem s) tool) = any_tool.any_drain"
      "abort_C (h_val (mem s) tool) = NULL \<or> abort_C (h_val (mem s) tool) = any_tool.any_abort"
    using table by (simp_all add: table_def)
  note any_c[where tool=tool, runs_to_vcg]
  note [simp] = guards AGENTIC_TOOL_DRAIN_def AGENTIC_TOOL_ABORT_def
  consider "badge = 0 \<or> 256 \<le> badge" | "badge \<noteq> 0" "badge < 256" "\<not> drains steps \<and> \<not> aborts steps"
    | "badge \<noteq> 0" "badge < 256" "steps = 1" | "badge \<noteq> 0" "badge < 256" "steps = 2" | "badge \<noteq> 0" "badge < 256" "steps = 3"
    unfolding drains_def aborts_def by (metis not_le)
  then show ?thesis
  proof cases
    case 1
    then show ?thesis
      unfolding ts.agentic_tool_clean_up'_def by - (runs_to_vcg, auto)
  next
    case 2
    then show ?thesis
      unfolding ts.agentic_tool_clean_up'_def
      apply -
      apply runs_to_vcg
      using steps_known(1)[of steps]
      apply auto
      done
  next
    case 3
    then show ?thesis
      unfolding ts.agentic_tool_clean_up'_def 3(3)
      apply (simp add: drains_def[of 1] aborts_def[of 1] drains_def[of 2] aborts_def[of 2] drains_def[of 3] aborts_def[of 3] not_le)
      apply runs_to_vcg
      using fields
      apply (simp_all add: table cleaned_def Let_def session_def drains_def aborts_def hrs_mem_update h_val_heap_update other_byte fupdate_def)
      apply (runs_to_vcg, simp_all add: table cleaned_def Let_def session_def drains_def aborts_def hrs_mem_update h_val_heap_update other_byte fupdate_def)+
      done
  next
    case 4
    then show ?thesis
      unfolding ts.agentic_tool_clean_up'_def 4(3)
      apply (simp add: drains_def[of 1] aborts_def[of 1] drains_def[of 2] aborts_def[of 2] drains_def[of 3] aborts_def[of 3] not_le)
      apply runs_to_vcg
      using fields
      apply (simp_all add: table cleaned_def Let_def session_def drains_def aborts_def hrs_mem_update h_val_heap_update other_byte fupdate_def)
      apply (runs_to_vcg, simp_all add: table cleaned_def Let_def session_def drains_def aborts_def hrs_mem_update h_val_heap_update other_byte fupdate_def)+
      done
  next
    case 5
    then show ?thesis
      unfolding ts.agentic_tool_clean_up'_def 5(3)
      apply (simp add: drains_def[of 1] aborts_def[of 1] drains_def[of 2] aborts_def[of 2] drains_def[of 3] aborts_def[of 3] not_le)
      apply runs_to_vcg
      using fields
      apply (simp_all add: table cleaned_def Let_def session_def drains_def aborts_def hrs_mem_update h_val_heap_update other_byte fupdate_def)
      apply (runs_to_vcg, simp_all add: table cleaned_def Let_def session_def drains_def aborts_def hrs_mem_update h_val_heap_update other_byte fupdate_def)+
      done
  qed
qed

end

section \<open>Loops\<close>

lemma find_loop:
  fixes m :: "64 word"
  assumes body: "\<And>i. i < m \<Longrightarrow>
    B i \<bullet> s \<lbrace>\<lambda>r t. if pass (unat i) then t = s \<and> r = Result (i + 1) else \<exists>e. r = Exn e \<and> Q i e t\<rbrace>"
  shows "whileLoop (\<lambda>i s. i < m) B 0 \<bullet> s \<lbrace>\<lambda>r t. if \<forall>k < unat m. pass k then t = s \<and> r = Result m
      else \<exists>i < m. \<not> pass (unat i) \<and> (\<exists>e. r = Exn e \<and> Q i e t)\<rbrace>"
proof (rule runs_to_whileLoop_exn'[where R="measure (\<lambda>(i, _). unat m - unat i)"
      and I="\<lambda>r t. case r of Result i \<Rightarrow> t = s \<and> i \<le> m \<and> (\<forall>k < unat i. pass k)
        | Exn e \<Rightarrow> \<exists>i < m. \<not> pass (unat i) \<and> Q i e t"])
  fix i t assume i: "case Result i of Result i \<Rightarrow> t = s \<and> i \<le> m \<and> (\<forall>k < unat i. pass k)
        | Exn e \<Rightarrow> \<exists>i < m. \<not> pass (unat i) \<and> Q i e t" and less: "i < m"
  have "i + 1 \<le> m" using less by (rule inc_le)
  moreover have "unat i < unat m" using less by (simp add: word_less_nat_alt)
  ultimately show "B i \<bullet> t \<lbrace>\<lambda>r t'. (case r of Result i \<Rightarrow> t' = s \<and> i \<le> m \<and> (\<forall>k < unat i. pass k)
        | Exn e \<Rightarrow> \<exists>i < m. \<not> pass (unat i) \<and> Q i e t') \<and>
      (\<forall>b. r = Result b \<longrightarrow> ((b, t'), i, t) \<in> measure (\<lambda>(i, _). unat m - unat i))\<rbrace>"
    using i less body[OF less] by (auto elim!: runs_to_weaken simp: unat_step[OF less] less_Suc_eq split: if_splits)
qed (auto simp: not_less word_less_nat_alt)

lemma write_byte: "heap_update p v m = m(ptr_val p := v)" for p :: "8 word ptr"
  by (simp add: heap_update_def to_bytes_def typ_info_word word_rsplit_same)

lemma write_next:
  "length bs \<le> 2 ^ 64 \<Longrightarrow> i < length bs \<Longrightarrow> (heap_update_list x (take i bs) m)(x + of_nat i := bs ! i) = heap_update_list x (take (Suc i) bs) m"
  for x :: "64 word"
  by (simp add: take_Suc_conv_app_nth heap_update_list_append)

lemma same_update: "f (t_hrs_' s) = g (t_hrs_' s) \<Longrightarrow> t_hrs_'_update f s = t_hrs_'_update g s"
  by (cases s) simp

lemma mem_only:
  "hrs_htd (F (t_hrs_' s)) = hrs_htd (t_hrs_' s) \<Longrightarrow>
    t_hrs_'_update F s = t_hrs_'_update (hrs_mem_update (\<lambda>_. hrs_mem (F (t_hrs_' s)))) s"
  by (rule same_update) (cases "F (t_hrs_' s)", cases "t_hrs_' s", simp add: hrs_mem_update_def hrs_mem_def hrs_htd_def)

abbreviation written :: "8 word ptr \<Rightarrow> 8 word list \<Rightarrow> globals \<Rightarrow> globals" where
  "written p bs s \<equiv> t_hrs_'_update (hrs_mem_update (heap_update_list (ptr_val p) bs)) s"

lemma write_loop:
  fixes m :: "64 word"
  assumes body: "\<And>i. i < m \<Longrightarrow> B i \<bullet> (written p (take (unat i) bs) s)
     \<lbrace>\<lambda>Res r t. r = i + 1 \<and> t = t_hrs_'_update (hrs_mem_update (heap_update (p +\<^sub>p uint i) (bs ! unat i))) (written p (take (unat i) bs) s)\<rbrace>"
    and len: "length bs = unat m"
  shows "whileLoop (\<lambda>i s. i < m) B 0 \<bullet> s \<lbrace>\<lambda>Res r t. t = written p bs s\<rbrace>"
proof (rule runs_to_whileLoop_res[where R="measure (\<lambda>(i, _). unat m - unat i)" and I="\<lambda>i t. i \<le> m \<and> t = written p (take (unat i) bs) s"])
  fix i t assume less: "i < m" and i: "i \<le> m \<and> t = written p (take (unat i) bs) s"
  have "unat i < unat m" "i + 1 \<le> m" using less by (simp_all add: word_less_nat_alt inc_le)
  moreover have "t_hrs_'_update (hrs_mem_update (heap_update (p +\<^sub>p uint i) (bs ! unat i))) (written p (take (unat i) bs) s)
      = written p (take (unat (i + 1)) bs) s"
    using write_next[of bs "unat i" "ptr_val p"] less len unat_lt2p[of m]
    by (simp add: write_byte unat_step[OF less] hrs_mem_update_def split_def ptr_add_def word_less_nat_alt comp_def)
  ultimately show "B i \<bullet> t \<lbrace>\<lambda>Res r t'. (r \<le> m \<and> t' = written p (take (unat r) bs) s) \<and> ((r, t'), i, t) \<in> measure (\<lambda>(i, _). unat m - unat i)\<rbrace>"
    using i less by (auto intro!: runs_to_weaken[OF body[OF less]] simp: unat_step[OF less])
qed (use len in \<open>auto simp: not_less hrs_mem_update_def split_def\<close>)

context any_tool_global_addresses begin

section \<open>Which answers are sent\<close>

theorem shared_answer:
  assumes "c_guard sessions_'"
  shows "agentic_tool_answer' badge reply \<bullet> s \<lbrace>\<lambda>Res _ t.
    if badge < 256 \<and> state_C (session s badge) = HELD
    then session t badge = state_C_update (\<lambda>_. DUE) (last_C_update (\<lambda>_. reply) (session s badge)) \<and>
      (\<forall>b < 256. b \<noteq> badge \<longrightarrow> session t b = session s b) \<and> (\<forall>x. x \<notin> ptr_span sessions_' \<longrightarrow> mem t x = mem s x)
    else t = s\<rbrace>"
  unfolding agentic_tool_answer'_def agentic_tool_holds'_def
  using assms
  apply -
  apply runs_to_vcg
  apply (simp_all add: session_def hrs_mem_update h_val_heap_update other_byte fupdate_def)
  done

section \<open>What a tool gets from this file\<close>

definition buffer_of :: "globals \<Rightarrow> 64 word \<Rightarrow> 8 word ptr" where
  "buffer_of s badge = (if badge >> 6 < tool_buffer_count_' s then tool_buffers_' s +\<^sub>p uint ((badge >> 6) * 0x1000) else NULL)"

lemma client_buffer_c [runs_to_vcg]: "client_buffer' badge \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> r = buffer_of s badge\<rbrace>"
  unfolding client_buffer'_def buffer_of_def by (runs_to_vcg, simp_all)

theorem shared_sink: "agentic_tool_sink' \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> r = tool_sink_' s\<rbrace>"
  unfolding agentic_tool_sink'_def by runs_to_vcg

definition usable :: "8 word ptr \<Rightarrow> 64 word \<Rightarrow> bool" where
  "usable p n \<longleftrightarrow> (\<forall>i < n. c_guard (p +\<^sub>p uint i))"

  
definition there :: "globals \<Rightarrow> 8 word ptr \<Rightarrow> nat \<Rightarrow> 8 word list" where
  "there s p n = map (\<lambda>i. mem s (ptr_val p + of_nat i)) [0..<n]"

lemma there_length [simp]: "length (there s p n) = n" by (simp add: there_def)

lemma read_there:
  fixes i n :: "64 word"
  assumes "{ptr_val p ..+ unat n} \<inter> {ptr_val q ..+ k} = {}" "i < n" "length bs \<le> k"
  shows "h_val (heap_update_list (ptr_val q) bs (mem s)) (p +\<^sub>p uint i) = there s p (unat n) ! unat i"
proof -
  have i: "unat i < unat n" using assms(2) by (simp add: word_less_nat_alt)
  have "ptr_val p + i \<in> {ptr_val p ..+ unat n}" using intvlI[OF i, of "ptr_val p"] by simp
  moreover have "{ptr_val q ..+ length bs} \<subseteq> {ptr_val q ..+ k}" using assms(3) by (rule intvl_start_le)
  ultimately have "heap_update_list (ptr_val q) bs (mem s) (ptr_val p + i) = mem s (ptr_val p + i)"
    using assms(1) by (intro heap_update_nmem_same) blast
  then show ?thesis using i by (simp add: there_def h_val_def from_bytes_def typ_info_word word_rcat_bl ptr_add_def)
qed

theorem shared_take:
  assumes "usable to n" and buffer: "buffer_of s badge \<noteq> NULL \<Longrightarrow> n \<le> 0x1000 \<Longrightarrow> usable (buffer_of s badge) n \<and>
      {ptr_val (buffer_of s badge) ..+ unat n} \<inter> {ptr_val to ..+ unat n} = {}"
  shows "agentic_tool_take' badge to n \<bullet> s \<lbrace>\<lambda>Res r t.
    if buffer_of s badge = NULL \<or> 0x1000 < n then r = 0 \<and> t = s
    else r = 1 \<and> t = written to (there s (buffer_of s badge) (unat n)) s\<rbrace>"
proof (cases "buffer_of s badge = NULL \<or> 0x1000 < n")
  case True
  then show ?thesis unfolding agentic_tool_take'_def by - (runs_to_vcg, auto)
next
  case False
  note loop = write_loop[where bs="there s (buffer_of s badge) (unat n)" and p=to and s=s and m=n, runs_to_vcg]
  have b: "usable (buffer_of s badge) n" "{ptr_val (buffer_of s badge) ..+ unat n} \<inter> {ptr_val to ..+ unat n} = {}"
    using buffer False by (simp_all add: not_less)
  show ?thesis
    unfolding agentic_tool_take'_def
    using False
    apply -
    apply runs_to_vcg
    using assms(1) b(1)
    apply (simp_all add: usable_def)
    apply (rule same_update)
    apply (simp add: hrs_mem_update read_there[OF b(2)] word_less_nat_alt)
    done
qed

theorem shared_put:
  assumes "usable from n" and buffer: "buffer_of s badge \<noteq> NULL \<Longrightarrow> area \<le> 0x1000 \<Longrightarrow> usable (buffer_of s badge) area \<and>
      {ptr_val from ..+ unat n} \<inter> {ptr_val (buffer_of s badge) ..+ unat area} = {}"
  shows "agentic_tool_put' badge from n area \<bullet> s \<lbrace>\<lambda>Res r t.
    if buffer_of s badge = NULL \<or> area < n \<or> 0x1000 < area then r = 0 \<and> t = s
    else r = 1 \<and> t = written (buffer_of s badge) (there s from (unat n) @ replicate (unat area - unat n) 0) s\<rbrace>"
proof (cases "buffer_of s badge = NULL \<or> area < n \<or> 0x1000 < area")
  case True
  then show ?thesis unfolding agentic_tool_put'_def by - (runs_to_vcg, auto)
next
  case False
  let ?bs = "there s from (unat n) @ replicate (unat area - unat n) 0"
  have small: "unat n \<le> unat area" using False by (simp add: word_less_nat_alt)
  note loop = write_loop[where bs="?bs" and p="buffer_of s badge" and s=s and m=area, runs_to_vcg]
  have b: "usable (buffer_of s badge) area" "{ptr_val from ..+ unat n} \<inter> {ptr_val (buffer_of s badge) ..+ unat area} = {}"
    using buffer False by (simp_all add: not_less)
  have cast: "SCAST(32 signed \<rightarrow> 8) (word_of_int (uint (c :: 8 word))) = c" for c
    by (simp add: ucast_eq[symmetric] scast_ucast_down_same is_down)
  have first: "?bs ! unat i = there s from (unat n) ! unat i" if "i < n" for i
    using that by (simp add: nth_append there_def word_less_nat_alt)
  have rest: "?bs ! unat i = 0" if "\<not> i < n" "i < area" for i
    using that by (simp add: nth_append there_def word_less_nat_alt)
  show ?thesis
    unfolding agentic_tool_put'_def
    using False
    apply -
    apply runs_to_vcg
    using assms(1) b(1) small
    apply (simp_all add: usable_def cast first rest del: take_append)
    apply (simp_all add: hrs_mem_update read_there[OF b(2)] word_less_nat_alt del: take_append)
    done
qed

end

lemma all_below: "(\<forall>k < 256. P k) \<longleftrightarrow> (\<forall>b < (256 :: 64 word). P (unat b))"
proof (intro iffI allI impI)
  fix k :: nat assume P: "\<forall>b < (256 :: 64 word). P (unat b)" and k: "k < 256"
  then have "unat (of_nat k :: 64 word) = k" by (simp add: unat_of_nat_eq)
  then show "P k" using P[rule_format, of "of_nat k"] k by (simp add: word_less_nat_alt)
qed simp

context any_tool_global_addresses begin
theorem shared_next_answer:
  assumes guards: "c_guard sessions_'" "c_guard out" "c_guard reply"
    and apart: "ptr_span out \<inter> ptr_span sessions_' = {}" "ptr_span reply \<inter> ptr_span sessions_' = {}" "ptr_span out \<inter> ptr_span reply = {}"
  shows "agentic_tool_next_answer' out reply \<bullet> s \<lbrace>\<lambda>Res r t.
    if \<forall>b < 256. state_C (session s b) \<noteq> DUE then r = 0 \<and> t = s
    else r = 1 \<and> (\<exists>b < 256. state_C (session s b) = DUE \<and> h_val (mem t) out = b \<and> h_val (mem t) reply = last_C (session s b) \<and>
      state_C (session t b) = ANSWERED \<and> (\<forall>b' < 256. b' \<noteq> b \<longrightarrow> session t b' = session s b')) \<and>
      (\<exists>m. t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) s \<and>
        (\<forall>x. x \<notin> ptr_span sessions_' \<union> ptr_span out \<union> ptr_span reply \<longrightarrow> m x = mem s x))\<rbrace>"
proof -
  define Q where "Q b e t \<longleftrightarrow> e = (1 :: 8 word) \<and> h_val (mem t) out = b \<and> h_val (mem t) reply = last_C (session s b) \<and>
      state_C (session t b) = ANSWERED \<and> (\<forall>b' < 256. b' \<noteq> b \<longrightarrow> session t b' = session s b') \<and>
      (\<exists>m. t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) s \<and>
        (\<forall>x. x \<notin> ptr_span sessions_' \<union> ptr_span out \<union> ptr_span reply \<longrightarrow> m x = mem s x))" for b e t
  have flipped: "ptr_span sessions_' \<inter> ptr_span out = {}" "ptr_span sessions_' \<inter> ptr_span reply = {}" "ptr_span reply \<inter> ptr_span out = {}"
    using apart by blast+
  have other: "h_val (heap_update q v m) p = h_val m p" if "ptr_span p \<inter> ptr_span q = {}"
    for p :: "'a :: mem_type ptr" and q :: "'b :: mem_type ptr" and v m
    by (rule h_val_same, rule other_byte) (use that in blast)
  let ?pass = "\<lambda>b. state_C (h_val (mem s) sessions_'.[b]) \<noteq> DUE"
  show ?thesis
    unfolding agentic_tool_next_answer'_def
    apply runs_to_vcg
    apply (rule runs_to_weaken)
    apply (rule find_loop[where pass="?pass" and Q=Q])
    subgoal for b
      apply runs_to_vcg
      using apart flipped
       apply (simp_all add: guards Q_def session_def hrs_mem_update h_val_heap_update fupdate_def other)
      apply (rule exI, rule conjI, rule mem_only)
       apply (simp_all add: hrs_mem_update other_byte)
      done
    subgoal for r t
      by (auto simp: all_below[of ?pass] Q_def session_def split: if_splits)
    done
qed

theorem shared_wipe:
  assumes "usable p n"
  shows "agentic_tool_wipe' p n \<bullet> s \<lbrace>\<lambda>Res _ t. t = written p (replicate (unat n) 0) s\<rbrace>"
  unfolding agentic_tool_wipe'_def
  apply runs_to_vcg
  apply (rule write_loop[where bs="replicate (unat n) 0" and p=p and s=s, THEN runs_to_weaken])
  subgoal for i using assms by - (runs_to_vcg, (rule same_update)?, simp_all add: usable_def word_less_nat_alt)
  apply simp_all
  done

section \<open>After a clean-up\<close>

text \<open>
  Once a clean-up with an abort has reported success, no answer goes to that client: one that was due is
  not sent, and one that the tool gives later is ignored. This does not rest on what the tool did.
\<close>

theorem no_answer_after_abort:
  assumes cleaned: "cleaned tool steps badge s d a True t" "aborts steps" and badge: "badge < 256"
    and guards: "c_guard sessions_'" "c_guard out" "c_guard reply'"
    and apart: "ptr_span out \<inter> ptr_span sessions_' = {}" "ptr_span reply' \<inter> ptr_span sessions_' = {}" "ptr_span out \<inter> ptr_span reply' = {}"
  shows "agentic_tool_answer' badge reply \<bullet> t \<lbrace>\<lambda>Res _ u. u = t\<rbrace>"
    "agentic_tool_next_answer' out reply' \<bullet> t \<lbrace>\<lambda>Res r u. r = 0 \<or> h_val (mem u) out \<noteq> badge\<rbrace>"
proof -
  have answered: "state_C (session t badge) = ANSWERED"
    using cleaned by (auto simp: cleaned_def Let_def)
  show "agentic_tool_answer' badge reply \<bullet> t \<lbrace>\<lambda>Res _ u. u = t\<rbrace>"
    by (rule runs_to_weaken[OF shared_answer[OF guards(1)]]) (simp add: answered ANSWERED_def HELD_def)
  show "agentic_tool_next_answer' out reply' \<bullet> t \<lbrace>\<lambda>Res r u. r = 0 \<or> h_val (mem u) out \<noteq> badge\<rbrace>"
    by (rule runs_to_weaken[OF shared_next_answer[OF guards apart]]) (use answered in \<open>auto simp: ANSWERED_def DUE_def split: if_splits\<close>)
qed

end

end
