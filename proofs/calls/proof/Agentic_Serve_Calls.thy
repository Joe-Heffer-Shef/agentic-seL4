(*
 * serve.c makes only two kernel calls itself: it waits on the control endpoint, and answers there.
 *)

theory Agentic_Serve_Calls
  imports Agentic_seL4_Platform_C.Agentic_Serve_C
begin

context serve_global_addresses begin

lemma message_registers [runs_to_vcg]:
  "seL4_GetMR' i \<bullet> s \<lbrace>\<lambda>Res r t. t = s\<rbrace>"
  "seL4_SetMR' j v \<bullet> s \<lbrace>\<lambda>Res r t. t = s\<rbrace>"
  unfolding seL4_GetMR'_def seL4_SetMR'_def by (auto simp: runs_to_iff)

lemma message_info [runs_to_vcg]:
  "seL4_MessageInfo_new' 0 0 0 2 \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> info_word r = 2\<rbrace>"
  "seL4_MessageInfo_get_label' info \<bullet> s \<lbrace>\<lambda>Res r t. t = s\<rbrace>"
  "seL4_MessageInfo_get_length' info \<bullet> s \<lbrace>\<lambda>Res r t. t = s\<rbrace>"
  unfolding seL4_MessageInfo_new'_def seL4_MessageInfo_get_label'_def seL4_MessageInfo_get_length'_def
  by (auto simp: runs_to_iff fupdate_def info_word_def)

lemma waits [runs_to_vcg]:
  "seL4_Recv' e NULL \<bullet> s \<lbrace>\<lambda>Res r t. \<exists>mem. t = t_hrs_'_update (hrs_mem_update (\<lambda>_. mem))
     (phantom_machine_state_'_update (\<lambda>a. a @ [Recv e]) s)\<rbrace>"
  "seL4_ReplyRecv' e info NULL \<bullet> s \<lbrace>\<lambda>Res r t. \<exists>mem. t = t_hrs_'_update (hrs_mem_update (\<lambda>_. mem))
     (phantom_machine_state_'_update (\<lambda>a. a @ [ReplyRecv e (info_word info)]) s)\<rbrace>"
  "agentic_dispatch' m op args count \<bullet> s \<lbrace>\<lambda>Res r t. \<exists>mem. t = t_hrs_'_update (hrs_mem_update (\<lambda>_. mem)) s\<rbrace>"
  unfolding seL4_Recv'_def seL4_ReplyRecv'_def agentic_dispatch'_def by (auto simp: runs_to_iff)

lemma answer_calls:
  "answer' m control info \<bullet> s \<lbrace>\<lambda>Res r t. phantom_machine_state_' t = phantom_machine_state_' s @ [ReplyRecv control 2]\<rbrace>"
  unfolding answer'_def globals.with_fresh_stack_ptr_def on_exit_def
  apply runs_to_vcg
   apply (rule runs_to_whileLoop_res[where I="\<lambda>i t. phantom_machine_state_' t = phantom_machine_state_' s"
        and R="measure (\<lambda>(i, _). 4 - unat i)"])
      apply runs_to_vcg
        apply (auto elim: stack_allocs_cases simp: word_less_nat_alt word_le_nat_alt unat_word_ariths)[2]
      apply (runs_to_vcg; (auto elim: stack_allocs_cases intro: Ex_list_of_length)[1])
     apply (auto intro: Ex_list_of_length)
  done

text \<open>
  \<open>agentic_serve\<close> waits for a first request and then answers in a loop that never ends. AutoCorres2
  gives no result for such a loop, so \<open>turns\<close> follows it for any number of rounds.
\<close>

lemma serve_is_a_loop:
  "agentic_serve' m control = do {
     info \<leftarrow> seL4_Recv' control NULL;
     whileLoop (\<lambda>_ _. True) (answer' m control) info;
     return ()
   }"
  unfolding agentic_serve'_def by simp

inductive turns :: "agentic_monitor_C ptr \<Rightarrow> cptr \<Rightarrow> globals \<Rightarrow> nat \<Rightarrow> seL4_MessageInfo_t_C \<Rightarrow> globals \<Rightarrow> bool"
  for m control s where
  first: "reaches (seL4_Recv' control NULL) s (Result info) t \<Longrightarrow> turns m control s 0 info t"
| again: "turns m control s n info t \<Longrightarrow> reaches (answer' m control info) t (Result info') u
    \<Longrightarrow> turns m control s (Suc n) info' u"

theorem serve_makes_listed_calls:
  assumes "turns m control s n info t"
  shows "phantom_machine_state_' t = phantom_machine_state_' s @ Recv control # replicate n (ReplyRecv control 2)"
  using assms
proof induction
  case (first info t)
  from runs_toD2[OF waits(1) first] show ?case by auto
next
  case (again n info t info' u)
  from runs_toD2[OF answer_calls again(2)] again(3) show ?case by (simp add: replicate_append_same)
qed

corollary serve_calls_are_listed:
  assumes "turns m control s n info t" "use control = Control"
  shows "\<exists>calls. phantom_machine_state_' t = phantom_machine_state_' s @ calls \<and> (\<forall>c \<in> set calls. listed use c)"
  using serve_makes_listed_calls[OF assms(1)] assms(2) by auto

text \<open>There is always a first turn, whatever the state.\<close>

lemma serve_starts: "\<exists>info t. turns m control s 0 info t"
proof -
  have "\<exists>info t. reaches (seL4_Recv' control NULL) s (Result info) t"
    unfolding seL4_Recv'_def by auto
  then show ?thesis using turns.first by blast
qed

text \<open>No turn reaches undefined behaviour in C, and each one ends.\<close>

theorem serve_always_answers: "succeeds (answer' m control info) s"
  using answer_calls by (metis holds_top_post_state runs_to.rep_eq succeeds_def)

end
end
