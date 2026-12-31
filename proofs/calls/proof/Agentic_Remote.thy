(*
 * What the clean-up of the networked tools leaves (sandbox/network/src/remote.c). A tool that needs the
 * network holds the call of one client at a time, and gives the answer when the network domain has sent it
 * or when the time is up. Once such a call is dropped, nothing that comes later reaches that client.
 *)

theory Agentic_Remote
  imports Agentic_seL4_Platform_C.Agentic_Remote_C Agentic_seL4_Platform_C.Agentic_Tool_Memory
begin

context networked_tool_global_addresses begin

abbreviation mem :: "globals \<Rightarrow> 64 word \<Rightarrow> 8 word" where "mem s \<equiv> hrs_mem (t_hrs_' s)"
abbreviation out :: "globals \<Rightarrow> unit outside_scheme" where "out s \<equiv> phantom_machine_state_' s"
abbreviation page :: "64 word \<Rightarrow> 64 word set" where "page p \<equiv> {p ..+ size_of TYPE(agentic_link_page_C)}"

text \<open>
  A server has a link before it holds a call, and its two pages are set up properly. \<open>agentic_remote_start\<close>
  refuses when there is no page for requests.
\<close>

definition linked :: "globals \<Rightarrow> bool" where
  "linked s \<longleftrightarrow> c_guard staging_' \<and> (waiting_' s \<noteq> 0 \<longrightarrow> c_guard (PTR(agentic_link_page_C) (request_page (out s)))
    \<and> (answer_page (out s) \<noteq> 0 \<longrightarrow> c_guard (PTR(agentic_link_page_C) (answer_page (out s)))))"

text \<open>
  What the shared part may do in one step: it forgets the client that waits or keeps it, gives data and answers
  to that client only, and writes nowhere else than to its own copy, the page for requests and that client's buffer.
\<close>

definition only_waiting :: "globals \<Rightarrow> globals \<Rightarrow> bool" where
  "only_waiting s t \<longleftrightarrow> waiting_' t \<in> {waiting_' s, 0}
    \<and> (\<exists>g a. out t = out s\<lparr>given := given (out s) @ g, answers := answers (out s) @ a\<rparr> \<and> set g \<union> set a \<subseteq> {waiting_' s} - {0})
    \<and> (\<forall>x. mem t x \<noteq> mem s x \<longrightarrow> waiting_' s \<noteq> 0 \<and> x \<in> ptr_span staging_' \<union> page (request_page (out s)) \<union> buffer (out s) (waiting_' s))"

lemma link_c [runs_to_vcg]:
  "agentic_tool_link' \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> request_C r = PTR(agentic_link_page_C) (request_page (out s))
    \<and> answer_C r = PTR(agentic_link_page_C) (answer_page (out s)) \<and> seconds_C r = seconds (out s)
    \<and> notify_C r = PTR(unit) (notifies (out s))\<rbrace>"
  unfolding agentic_tool_link'_def by runs_to_vcg (metis ptr_val.simps ptr.exhaust)+

lemma answer_c [runs_to_vcg]:
  "agentic_tool_answer' badge reply \<bullet> s \<lbrace>\<lambda>Res _ t. t = phantom_machine_state_'_update (answers_update (\<lambda>l. l @ [badge])) s\<rbrace>"
  unfolding agentic_tool_answer'_def by runs_to_vcg

lemma put_c [runs_to_vcg]:
  "agentic_tool_put' badge from n area \<bullet> s \<lbrace>\<lambda>Res r t. r = 0 \<and> t = s \<or> r = 1 \<and>
    (\<exists>m. (\<forall>a. a \<notin> buffer (out s) badge \<longrightarrow> m a = mem s a) \<and>
      t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) (phantom_machine_state_'_update (given_update (\<lambda>l. l @ [badge])) s))\<rbrace>"
  unfolding agentic_tool_put'_def by runs_to_vcg

lemma page_byte: "x \<notin> page (ptr_val p) \<Longrightarrow> heap_update p v m x = m x" for p :: "agentic_link_page_C ptr"
  by (simp add: other_byte)

lemma staging_byte: "x \<notin> ptr_span staging_' \<Longrightarrow> heap_update staging_' v m x = m x"
  by (simp add: other_byte)

theorem remote_drain: "agentic_remote_drain' badge = return 1"
  by (simp add: ts.agentic_remote_drain'_def)

theorem remote_abort:
  assumes "linked s" "badge \<noteq> 0"
  shows "agentic_remote_abort' badge \<bullet> s \<lbrace>\<lambda>Res r t. r = 1 \<and> waiting_' t \<noteq> badge \<and> out t = out s \<and>
    (if waiting_' s = badge then waiting_' t = 0 \<and> number_C (h_val (mem t) (PTR(agentic_link_page_C) (request_page (out s)))) = 0
        \<and> (\<forall>x. x \<notin> page (request_page (out s)) \<longrightarrow> mem t x = mem s x)
      else t = s)\<rbrace>"
  unfolding ts.agentic_remote_abort'_def
  apply runs_to_vcg
  using assms by (auto simp: linked_def hrs_mem_update h_val_heap_update page_byte)

lemma nothing_yet: "only_waiting s s"
  unfolding only_waiting_def by (intro conjI exI[of _ "[]"]) simp_all

lemma nothing_new: "waiting_' t = waiting_' s \<Longrightarrow> out t = out s \<Longrightarrow> mem t = mem s \<Longrightarrow> only_waiting s t"
  unfolding only_waiting_def by (intro conjI exI[of _ "[]"]) simp_all

lemma answered_only:
  assumes "waiting_' s \<noteq> 0" "waiting_' t = 0" "g = [] \<or> g = [waiting_' s]" "out t = out s\<lparr>given := given (out s) @ g, answers := answers (out s) @ [waiting_' s]\<rparr>"
    and "\<And>x. x \<notin> ptr_span staging_' \<Longrightarrow> x \<notin> page (request_page (out s)) \<Longrightarrow> x \<notin> buffer (out s) (waiting_' s) \<Longrightarrow> mem t x = mem s x"
  shows "only_waiting s t"
  unfolding only_waiting_def by (intro conjI exI[of _ g] exI[of _ "[waiting_' s]"]) (use assms in auto)

lemma answered_either:
  assumes "waiting_' s \<noteq> 0" "waiting_' t = 0"
    and out: "out t = answers_update (\<lambda>l. l @ [waiting_' s]) (out s) \<or> out t = answers_update (\<lambda>l. l @ [waiting_' s]) (given_update (\<lambda>l. l @ [waiting_' s]) (out s))"
    and "\<And>x. x \<notin> ptr_span staging_' \<Longrightarrow> x \<notin> page (request_page (out s)) \<Longrightarrow> x \<notin> buffer (out s) (waiting_' s) \<Longrightarrow> mem t x = mem s x"
  shows "only_waiting s t"
  using out
proof
  assume "out t = answers_update (\<lambda>l. l @ [waiting_' s]) (out s)"
  then show ?thesis by (intro answered_only[where g = "[]"] assms) simp_all
next
  assume "out t = answers_update (\<lambda>l. l @ [waiting_' s]) (given_update (\<lambda>l. l @ [waiting_' s]) (out s))"
  then show ?thesis by (intro answered_only[where g = "[waiting_' s]"] assms) simp_all
qed

lemma remote_tick:
  assumes "linked s"
  shows "agentic_remote_tick' \<bullet> s \<lbrace>\<lambda>Res _ t. only_waiting s t\<rbrace>"
  unfolding ts.agentic_remote_tick'_def
  apply runs_to_vcg
    apply (simp_all add: nothing_yet)
  subgoal by (rule nothing_new) simp_all
  subgoal using assms by (auto simp: linked_def)
  subgoal by (rule answered_only[where g = "[]"]) (use assms in \<open>auto simp: hrs_mem_update page_byte\<close>)
  done

lemma one_more_write:
  fixes p :: "'a :: mem_type ptr"
  assumes "\<exists>m. t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) s \<and> (\<forall>x. x \<notin> ptr_span p \<longrightarrow> m x = mem s x)"
  shows "\<exists>m'. t_hrs_'_update (\<lambda>a. hrs_mem_update (heap_update p (V a)) a) t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m')) s
    \<and> (\<forall>x. x \<notin> ptr_span p \<longrightarrow> m' x = mem s x)"
proof -
  obtain m where m: "t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) s" "\<forall>x. x \<notin> ptr_span p \<longrightarrow> m x = mem s x" using assms by blast
  show ?thesis
    by (rule exI[of _ "heap_update p (V (t_hrs_' t)) m"], rule conjI)
      (use m(2) in \<open>simp_all add: m(1) other_byte hrs_mem_update_def split_def comp_def\<close>)
qed

lemma staged_loop:
  assumes "c_guard staging_'"
  shows "whileLoop (\<lambda>i _. i < n \<and> i < 0xFE0) (\<lambda>i. do {
      guard (\<lambda>s. c_guard staging_');
      modify (t_hrs_'_update (\<lambda>a. hrs_mem_update (heap_update staging_' (Arrays.update (h_val (hrs_mem a) staging_') (unat i) (F i a))) a));
      return (i + 1) }) (0 :: 32 word) \<bullet> s
    \<lbrace>\<lambda>Res _ t. \<exists>m. t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) s \<and> (\<forall>x. x \<notin> ptr_span staging_' \<longrightarrow> m x = mem s x)\<rbrace>"
proof (rule runs_to_whileLoop_res[where R="measure (\<lambda>(i, _). 0xFE0 - unat i)" and
      I="\<lambda>i t. \<exists>m. t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) s \<and> (\<forall>x. x \<notin> ptr_span staging_' \<longrightarrow> m x = mem s x)"])
  fix i :: "32 word" and t
  assume i: "i < n \<and> i < 0xFE0" and t: "\<exists>m. t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) s \<and> (\<forall>x. x \<notin> ptr_span staging_' \<longrightarrow> m x = mem s x)"
  have step: "0xFE0 - unat (i + 1) < 0xFE0 - unat i" using i by unat_arith
  have new: "\<exists>m'. t_hrs_'_update (\<lambda>a. hrs_mem_update (heap_update staging_' (V a)) a) t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m')) s
      \<and> (\<forall>x. x \<notin> ptr_span staging_' \<longrightarrow> m' x = mem s x)" for V
    by (rule one_more_write[OF t])
  show "do { guard (\<lambda>s. c_guard staging_');
      modify (t_hrs_'_update (\<lambda>a. hrs_mem_update (heap_update staging_' (Arrays.update (h_val (hrs_mem a) staging_') (unat i) (F i a))) a));
      return (i + 1) } \<bullet> t
    \<lbrace>\<lambda>Res r t'. (\<exists>m. t' = t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) s \<and> (\<forall>x. x \<notin> ptr_span staging_' \<longrightarrow> m x = mem s x)) \<and> ((r, t'), i, t) \<in> measure (\<lambda>(i, _). 0xFE0 - unat i)\<rbrace>"
    apply (simp only: runs_to_bind_iff runs_to_guard_iff runs_to_modify_iff runs_to_iff)
    using assms new step by simp
next
  show "\<exists>m. s = t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) s \<and> (\<forall>x. x \<notin> ptr_span staging_' \<longrightarrow> m x = mem s x)"
    by (rule exI[of _ "mem s"]) (simp add: hrs_mem_update_def hrs_mem_def split_def)
qed simp_all

lemma remote_wake:
  assumes "linked s"
  shows "agentic_remote_wake' \<bullet> s \<lbrace>\<lambda>Res _ t. only_waiting s t\<rbrace>"
  unfolding ts.agentic_remote_wake'_def
  supply staged_loop[runs_to_vcg]
  apply runs_to_vcg
  using assms
             apply (simp_all add: nothing_yet)
             apply (auto simp: linked_def hrs_mem_update intro!: answered_either)
  done


text \<open>So a client that does not wait gets nothing from either, and does not start to wait.\<close>

lemma not_waiting_gets_nothing:
  assumes "only_waiting s t" "waiting_' s \<noteq> badge" "badge \<noteq> 0"
  shows "waiting_' t \<noteq> badge" "filter ((=) badge) (given (out t)) = filter ((=) badge) (given (out s))"
    "filter ((=) badge) (answers (out t)) = filter ((=) badge) (answers (out s))"
  using assms unfolding only_waiting_def by (auto simp: filter_empty_conv)

lemma still_linked: "linked s \<Longrightarrow> only_waiting s t \<Longrightarrow> linked t"
  unfolding linked_def only_waiting_def by auto

text \<open>
  Once a call is dropped, nothing that the network domain sends and no time that passes gives that client
  data or an answer, however often the server's main loop calls these two functions.
\<close>

theorem nothing_after_abort:
  assumes "linked s" "waiting_' s \<noteq> badge" "badge \<noteq> 0" "set turns \<subseteq> {agentic_remote_wake', agentic_remote_tick'}"
  shows "foldr (\<lambda>turn rest. do { turn; rest }) turns (return ()) \<bullet> s \<lbrace>\<lambda>Res _ t. waiting_' t \<noteq> badge
    \<and> filter ((=) badge) (given (out t)) = filter ((=) badge) (given (out s))
    \<and> filter ((=) badge) (answers (out t)) = filter ((=) badge) (answers (out s))\<rbrace>"
  using assms
proof (induction turns arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons turn turns)
  have one: "turn \<bullet> s \<lbrace>\<lambda>Res _ t. only_waiting s t\<rbrace>" using Cons.prems remote_wake remote_tick by auto
  have rest: "foldr (\<lambda>turn rest. do { turn; rest }) turns (return ()) \<bullet> t \<lbrace>\<lambda>Res _ u. waiting_' u \<noteq> badge
    \<and> filter ((=) badge) (given (out u)) = filter ((=) badge) (given (out s))
    \<and> filter ((=) badge) (answers (out u)) = filter ((=) badge) (answers (out s))\<rbrace>" if t: "only_waiting s t" for t
    by (rule runs_to_weaken[OF Cons.IH[OF still_linked[OF Cons.prems(1) t] not_waiting_gets_nothing(1)[OF t Cons.prems(2,3)] Cons.prems(3)]])
      (use Cons.prems(4) not_waiting_gets_nothing(2,3)[OF t Cons.prems(2,3)] in auto)
  show ?case
    by (simp only: foldr.simps comp_def, rule runs_to_bind_res, rule runs_to_weaken[OF one]) (use runs_to_weaken[OF rest] in \<open>auto split: exception_or_result_splits\<close>)
qed

text \<open>A client starts to wait only with a call of its own.\<close>

theorem remote_start:
  assumes start: "c_guard staging_'" "c_guard reply" "request_page (out s) \<noteq> 0 \<Longrightarrow> c_guard (PTR(agentic_link_page_C) (request_page (out s)))"
    and known: "accept = NULL \<or> accept = PTR_COERCE(unit \<rightarrow> unit) networked_tool.any_accept" "PTR(unit) (notifies (out s)) = networked_tool.any_notify"
  shows "agentic_remote_start' badge n accept reply \<bullet> s \<lbrace>\<lambda>Res _ t. out t = out s \<and> (waiting_' t = waiting_' s \<or> waiting_' s = 0 \<and> waiting_' t = badge)\<rbrace>"
proof -
  have take [runs_to_vcg]: "agentic_tool_take' b to len \<bullet> u \<lbrace>\<lambda>Res _ t. out t = out u \<and> waiting_' t = waiting_' u\<rbrace>" for b to len u
    unfolding agentic_tool_take'_def by runs_to_vcg
  have accept [runs_to_vcg]: "any_accept' d len \<bullet> u \<lbrace>\<lambda>Res _ t. t = u\<rbrace>" for d len u
    unfolding any_accept'_def by runs_to_vcg
  have notify [runs_to_vcg]: "any_notify' \<bullet> u \<lbrace>\<lambda>Res _ t. t = u\<rbrace>" for u
    unfolding any_notify'_def by runs_to_vcg
  show ?thesis
    unfolding ts.agentic_remote_start'_def
    supply runs_to_whileLoop_res[where R="measure (\<lambda>(i, _). 0xFE0 - unat i)" and I="\<lambda>_ t. out t = out s \<and> waiting_' t = 0", runs_to_vcg]
    apply runs_to_vcg
    using start known apply simp_all
    by unat_arith+
qed

end

end
