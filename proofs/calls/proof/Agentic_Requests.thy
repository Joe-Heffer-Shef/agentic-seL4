(*
 * What the shared code of the tool servers does with a request (agentic_tool_dispatch in
 * sandbox/tools/common/dispatch.c): the tool is asked at most once for each request, a repeated request gets
 * the answer of the first, and one that is refused changes nothing.
 *)

theory Agentic_Requests
  imports Agentic_Clean_Up
begin

context any_tool_global_addresses begin

section \<open>A request\<close>

abbreviation refused :: agentic_tool_reply_C where "refused \<equiv> agentic_tool_reply_C 1 0 0 0"
abbreviation unimplemented :: agentic_tool_reply_C where "unimplemented \<equiv> agentic_tool_reply_C 3 0 0 0"
abbreviation held_reply :: agentic_tool_reply_C where "held_reply \<equiv> agentic_tool_reply_C 4 0 0 0"

text \<open>Where the record of a client is.\<close>

abbreviation place :: "64 word \<Rightarrow> session_C ptr" where
  "place badge \<equiv> PTR(session_C) &(sessions_'\<rightarrow>[replicate (unat badge) CHR ''1''])"

lemma place_is: "badge < 256 \<Longrightarrow> place badge = PTR_COERCE(session_C[256] \<rightarrow> session_C) sessions_' +\<^sub>p int (unat badge)"
  by (rule field_lvalue_array_index') simp

lemma place_guard: "badge < 256 \<Longrightarrow> c_guard sessions_' \<Longrightarrow> c_guard (place badge)"
  using badge_below[of badge] by (subst place_is) (auto intro!: c_guard_array)

lemma place_holds: "badge < 256 \<Longrightarrow> h_val (mem s) (place badge) = session s badge"
  unfolding session_def by (subst place_is) (auto simp: heap_access_Array_element' array_ptr_index_def)

lemma place_byte:
  assumes "badge < 256" "a \<in> ptr_span (place badge)"
  obtains k where "k < size_of TYPE(session_C)" "a = ptr_val sessions_' + of_nat (unat badge * size_of TYPE(session_C) + k)"
  using assms(2) unfolding place_is[OF assms(1)] by (auto simp: intvl_def ptr_add_def)

lemma place_in:
  assumes "badge < 256" shows "ptr_span (place badge) \<subseteq> ptr_span sessions_'"
proof
  fix a assume "a \<in> ptr_span (place badge)"
  then obtain k where k: "k < size_of TYPE(session_C)" "a = ptr_val sessions_' + of_nat (unat badge * size_of TYPE(session_C) + k)"
    by (rule place_byte[OF assms])
  have "unat badge * size_of TYPE(session_C) + k < size_of TYPE(session_C[256])"
    using k(1) badge_below[OF assms] by simp
  then show "a \<in> ptr_span sessions_'" unfolding k(2) by (rule intvlI)
qed

lemma places_apart:
  assumes "b < 256" "badge < 256" "b \<noteq> badge"
  shows "ptr_span (place b) \<inter> ptr_span (place badge) = {}"
proof (rule ccontr)
  assume "\<not> ?thesis"
  then obtain a where a: "a \<in> ptr_span (place b)" "a \<in> ptr_span (place badge)" by blast
  obtain j where j: "j < size_of TYPE(session_C)" "a = ptr_val sessions_' + of_nat (unat b * size_of TYPE(session_C) + j)"
    using place_byte[OF assms(1) a(1)] .
  obtain k where k: "k < size_of TYPE(session_C)" "a = ptr_val sessions_' + of_nat (unat badge * size_of TYPE(session_C) + k)"
    using place_byte[OF assms(2) a(2)] .
  have eq: "(of_nat (unat b * size_of TYPE(session_C) + j) :: 64 word) = of_nat (unat badge * size_of TYPE(session_C) + k)"
    using j(2) k(2) by (metis add_left_cancel)
  have "unat b * size_of TYPE(session_C) + j = unat badge * size_of TYPE(session_C) + k"
    using eq j(1) k(1) badge_below[OF assms(1)] badge_below[OF assms(2)]
    by (subst (asm) of_nat_inj) simp_all
  then have "unat b * 48 + j = unat badge * 48 + k" "j < 48" "k < 48" using j(1) k(1) by simp_all
  then have "unat b = unat badge" by arith
  then show False using assms(3) by simp
qed

lemma session_in: "b < 256 \<Longrightarrow> (\<And>a. a \<in> ptr_span (place b) \<Longrightarrow> m a = m' a) \<Longrightarrow> h_val m sessions_'.[unat b] = h_val m' sessions_'.[unat b]"
  using place_holds[of b "t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) undefined"] place_holds[of b "t_hrs_'_update (hrs_mem_update (\<lambda>_. m')) undefined"]
    h_val_same[of "place b" m m'] by (simp add: session_def hrs_mem_update)

text \<open>What the tool is asked to do with a request, and what the server knows of the client then.\<close>

definition carried_out :: "64 word \<Rightarrow> 64 word \<Rightarrow> 64 word \<Rightarrow> agentic_tool_reply_C \<Rightarrow> globals \<Rightarrow> globals \<Rightarrow> bool" where
  "carried_out badge arg number r s t \<longleftrightarrow> (\<exists>m.
     asked (phantom_machine_state_' t) = asked (phantom_machine_state_' s) @ [Handle badge arg &(place badge\<rightarrow>[''last_C''])] \<and>
     calls (phantom_machine_state_' t) = calls (phantom_machine_state_' s) \<and>
     m = left (phantom_machine_state_' t) \<and>
     r = last_C (h_val m sessions_'.[unat badge]) \<and>
     session t badge = state_C_update (\<lambda>_. if agentic_tool_reply_C.status_C r = 4 then HELD else ANSWERED) (h_val m sessions_'.[unat badge]) \<and>
     (\<forall>a. a \<notin> ptr_span (place badge) \<longrightarrow> mem t a = m a)) \<and>
     fixed (phantom_machine_state_' t) = fixed (phantom_machine_state_' s) \<and> own (phantom_machine_state_' t) = own (phantom_machine_state_' s) \<and>
     hrs_htd (t_hrs_' t) = hrs_htd (t_hrs_' s) \<and>
     (\<forall>a \<in> fixed (phantom_machine_state_' s) - ptr_span (place badge). mem t a = mem s a)"

definition has_handler :: "globals \<Rightarrow> agentic_tool_C ptr \<Rightarrow> bool" where
  "has_handler s tool \<longleftrightarrow> handle_C (h_val (mem s) tool) \<in> {NULL, any_tool.any_handle}"

lemma is_repeated_c [runs_to_vcg]:
  "c_guard p \<Longrightarrow> is_repeated' p number \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> r = (if number \<noteq> 0 \<and> number = session_C.number_C (h_val (mem s) p) then 1 else 0)\<rbrace>"
  unfolding ts.is_repeated'_def by (runs_to_vcg, auto)

lemma is_out_of_turn_c [runs_to_vcg]:
  "c_guard p \<Longrightarrow> is_out_of_turn' p number \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and>
    r = (if number \<le> session_C.number_C (h_val (mem s) p) \<or> state_C (h_val (mem s) p) = HELD then 1 else 0)\<rbrace>"
  unfolding ts.is_out_of_turn'_def by (runs_to_vcg, auto)

lemma any_handle_c [runs_to_vcg]:
  "any_handle' badge arg reply \<bullet> s \<lbrace>\<lambda>Res _ t. t \<in> does_anything (Handle badge arg (ptr_val reply)) s\<rbrace>"
  unfolding any_handle'_def by (auto simp: runs_to_iff)

definition tail where
  "tail tool badge arg q = do {
      p \<leftarrow> gets (\<lambda>s. handle_C (h_val (hrs_mem (t_hrs_' s)) tool));
      ret \<leftarrow> map_of_default \<top> [(any_tool.any_handle, any_handle')] p badge arg (PTR(agentic_tool_reply_C) &(q\<rightarrow>[''last_C'']));
      modify (t_hrs_'_update (\<lambda>a. hrs_mem_update (heap_update (q) (state_C_update (\<lambda>b. if agentic_tool_reply_C.status_C (last_C (h_val (hrs_mem a) (q))) = AGENTIC_TOOL_HELD then HELD else ANSWERED) (h_val (hrs_mem a) (q)))) a));
      gets (\<lambda>sa. last_C (h_val (hrs_mem (t_hrs_' sa)) (q)))
    }"

lemma carry_out:
  assumes "badge < 256" "table u tool" "handle_C (h_val (mem u) tool) = any_tool.any_handle" "c_guard (place badge)"
    "phantom_machine_state_' u = phantom_machine_state_' s" "hrs_htd (t_hrs_' u) = hrs_htd (t_hrs_' s)"
    "\<And>a. a \<notin> ptr_span (place badge) \<Longrightarrow> mem u a = mem s a"
  shows "tail tool badge arg (place badge) \<bullet> u \<lbrace>\<lambda>Res r t. carried_out badge arg number r s t\<rbrace>"
proof -
  have h: "h_val m sessions_'.[unat badge] = h_val m (place badge)" for m
    using place_holds[OF assms(1), of "t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) u"] by (simp add: session_def hrs_mem_update)
  show ?thesis
    unfolding tail_def
    apply runs_to_vcg
    using assms
    apply (simp_all add: map_of_default_def)
    apply (runs_to_vcg)
    apply (auto simp: carried_out_def does_anything_def hrs_mem_update place_holds[symmetric] h h_val_heap_update other_byte AGENTIC_TOOL_HELD_def)
    done
qed

theorem request_answered:
  assumes table: "table s tool" "has_handler s tool" "ptr_span tool \<inter> ptr_span sessions_' = {}"
  shows "agentic_tool_dispatch' tool badge op arg number \<bullet> s \<lbrace>\<lambda>Res r t.
    if op \<noteq> 1 \<or> badge = 0 \<or> 256 \<le> badge then r = refused \<and> t = s
    else if handle_C (h_val (mem s) tool) = NULL then r = unimplemented \<and> t = s
    else if number \<noteq> 0 \<and> number = session_C.number_C (session s badge)
      then r = (if state_C (session s badge) = HELD then held_reply else last_C (session s badge)) \<and> t = s
    else if number \<le> session_C.number_C (session s badge) \<or> state_C (session s badge) = HELD then r = refused \<and> t = s
    else carried_out badge arg number r s t\<rbrace>"
proof (cases "op \<noteq> 1 \<or> badge = 0 \<or> 256 \<le> badge")
  case True
  then show ?thesis unfolding ts.agentic_tool_dispatch'_def
    by - (runs_to_vcg, auto simp: AGENTIC_TOOL_REFUSED_def AGENTIC_TOOL_REQUEST_def)
next
  case False
  then have badge: "badge < 256" "badge \<noteq> 0" "op = 1" by auto
  have guards: "c_guard tool" "c_guard sessions_'" "c_guard (place badge)"
    using table badge by (auto simp: table_def intro!: place_guard)
  have "request' tool badge arg number \<bullet> s \<lbrace>\<lambda>Res r t.
    if handle_C (h_val (mem s) tool) = NULL then r = unimplemented \<and> t = s
    else if number \<noteq> 0 \<and> number = session_C.number_C (session s badge)
      then r = (if state_C (session s badge) = HELD then held_reply else last_C (session s badge)) \<and> t = s
    else if number \<le> session_C.number_C (session s badge) \<or> state_C (session s badge) = HELD then r = refused \<and> t = s
    else carried_out badge arg number r s t\<rbrace>"
  proof -
    have fields: "handle_C (h_val (mem s) tool) = NULL \<or> handle_C (h_val (mem s) tool) = any_tool.any_handle"
      using table by (simp add: has_handler_def)
    have same: "h_val (heap_update (place badge) v m) tool = h_val m tool" for v m
      by (rule h_val_apart(1)) (use table place_in[OF badge(1)] in blast)
    have fixed: "a \<in> ptr_span tool \<Longrightarrow> heap_update (place badge) v m a = m a" for v m a
      by (rule other_byte) (use table place_in[OF badge(1)] in blast)
    show ?thesis
      unfolding ts.request'_def tail_def[symmetric]
      apply runs_to_vcg
      using fields guards badge
      apply (simp_all add: AGENTIC_TOOL_REFUSED_def AGENTIC_TOOL_UNIMPLEMENTED_def AGENTIC_TOOL_HELD_def AGENTIC_TOOL_FAILED_def place_holds)
      apply (rule carry_out)
      using table
      apply (auto simp: table_def hrs_mem_update same other_byte split: if_splits)
      done
  qed
  note request = this
  show ?thesis
    unfolding ts.agentic_tool_dispatch'_def
    apply runs_to_vcg
    using badge
    apply (simp_all add: AGENTIC_TOOL_REQUEST_def)
    apply (rule runs_to_weaken[OF request], use badge in \<open>auto simp: not_le split: if_splits\<close>)+
    done
qed


text \<open>
  A client whose call is delivered twice asks for the same number again. The tool is then not asked again, whatever the argument
  is, if it left the server's own number alone. The answer is the same, or that the call is still held.
\<close>

theorem never_twice:
  assumes first: "carried_out badge arg number r s t" "session_C.number_C (h_val (left (phantom_machine_state_' t)) sessions_'.[unat badge]) = number"
    and number: "number \<noteq> 0" and badge: "badge \<noteq> 0" "badge < 256" and later: "session u badge = session t badge"
    and table: "table u tool" "has_handler u tool" "ptr_span tool \<inter> ptr_span sessions_' = {}" "handle_C (h_val (mem u) tool) \<noteq> NULL"
  shows "agentic_tool_dispatch' tool badge 1 arg' number \<bullet> u \<lbrace>\<lambda>Res r' v. v = u \<and> r' = (if agentic_tool_reply_C.status_C r = 4 then held_reply else r)\<rbrace>"
proof -
  have "session_C.number_C (session u badge) = number" "last_C (session u badge) = r"
      "state_C (session u badge) = HELD \<longleftrightarrow> agentic_tool_reply_C.status_C r = 4"
    using first unfolding later carried_out_def by (auto simp: HELD_def ANSWERED_def)
  then show ?thesis
    using number badge table(4) by (intro runs_to_weaken[OF request_answered[OF table(1-3)]]) (auto simp: not_le[symmetric] split: if_splits)
qed

end
end
