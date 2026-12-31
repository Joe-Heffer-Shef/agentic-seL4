(*
 * THM-18 for seL4: the C proof and the proof about seL4 in one session. proofs/refinement/ proves
 * confidentiality for the C monitor on any kernel that meets six conditions. proofs/integrity/
 * proves the six conditions of seL4's abstract specification, with the tool servers. Here Isabelle
 * puts the one into the other.
 *)

theory Agentic_Joined
  imports Agentic_Set_Aside Agentic_seL4_Both_Sides.Agentic_Both_Sides
begin

section \<open>seL4 as the kernel under the C monitor\<close>

context sel4_served
begin

text \<open>
  In the model, a program reads memory in a step of its own, and the program is told what it read. On seL4 a program reads while it
  computes, and seL4 has no separate step for it. \<open>looking\<close> is the kernel \<open>sel4_served\<close> that can also stay as it is while such an event
  happens. It then has to show the state after the event as well.
\<close>

definition looking :: "(('d, 't) sel4_served, 32 word, (32 word, 't) change, 't) kernel" where
  "looking = sel4_served\<lparr>k_acts := \<lambda>(s, t, s', t'). k_acts sel4_served (s, t, s', t')
     \<union> {((k, w, u), (k', w', u')). k' = k \<and> w' = w \<and> kernel_shows sel4_served (k, w, u') s' t'}\<rparr>"

lemma looking_parts:
  "stops_part looking = stops_part sel4_served" "tools_part looking = tools_part sel4_served"
  "Agentic_Kernel_View.memory_part looking = Agentic_Kernel_View.memory_part sel4_served"
  "contents_part looking = contents_part sel4_served" "messages_part looking = messages_part sel4_served" "told_part looking = told_part sel4_served"
  "kernel_shows looking = kernel_shows sel4_served"
  unfolding fun_eq_iff kernel_shows_def stops_part_def tools_part_def Agentic_Kernel_View.memory_part_def contents_part_def messages_part_def told_part_def looking_def
  by simp_all

lemma looking_fields: "k_does looking = k_does sel4_served" "k_quiet looking = k_quiet sel4_served"
  by (simp_all add: looking_def)

lemma looking_acts:
  "((k, w, z), (k', w', z')) \<in> k_acts looking (s, t, s', t') \<longleftrightarrow> ((k, w, z), (k', w', z')) \<in> k_acts sel4_served (s, t, s', t')
     \<or> k' = k \<and> w' = w \<and> kernel_shows sel4_served (k, w, z') s' t'"
  by (simp add: looking_def)

lemma looking_between:
  fixes part :: "('d, 't) sel4_served \<Rightarrow> 32 word shown \<Rightarrow> 't \<Rightarrow> bool"
  assumes "between_calls sel4_served part" "\<And>k w u u' s t. part (k, w, u') s t = part (k, w, u) s t"
    and part: "\<And>k s t. kernel_shows sel4_served k s t \<Longrightarrow> part k s t"
  shows "between_calls looking part"
  unfolding between_calls_def looking_parts looking_fields
proof (intro allI impI, elim conjE)
  fix k k' :: "('d, 't) sel4_served" and s t assume a: "kernel_shows sel4_served k s t" "(k, k') \<in> k_quiet sel4_served \<or> (\<exists>e. (k, k') \<in> k_acts looking e)"
  show "part k' s t"
  proof (cases "(k, k') \<in> k_quiet sel4_served \<or> (\<exists>e. (k, k') \<in> k_acts sel4_served e)")
    case True
    then show ?thesis using assms(1) a(1) unfolding between_calls_def by blast
  next
    case False
    then obtain e where e: "(k, k') \<in> k_acts looking e" "(k, k') \<notin> k_acts sel4_served e" using a(2) by blast
    obtain s1 t1 s2 t2 where e': "e = (s1, t1, s2, t2)" by (metis prod.exhaust)
    obtain h w u h' w' u' where k: "k = (h, w, u)" "k' = (h', w', u')" by (metis prod.exhaust)
    have "h' = h \<and> w' = w" using e unfolding k e' looking_acts by blast
    then show ?thesis using part[OF a(1)] assms(2) unfolding k by blast
  qed
qed

lemma looking_changes_follow: "changes_follow may (looking :: (('d, 't) sel4_served, 32 word, (32 word, 't) change, 't) kernel)"
  unfolding changes_follow_def looking_parts looking_fields
proof (intro allI impI, rule conjI; (intro allI impI)?; (elim conjE)?)
  fix k k' :: "('d, 't) sel4_served" and s t assume shown: "kernel_shows sel4_served k s t"
  note old = served_changes_follow[of may, unfolded changes_follow_def, rule_format, OF shown]
  show "contents_part sel4_served k' s t \<and> messages_part sel4_served k' s t \<and> told_part sel4_served k' s t" if "(k, k') \<in> k_quiet sel4_served"
    using conjunct1[OF old] that by blast
  fix s' t' assume a: "may s s'" "(k, k') \<in> k_acts looking (s, t, s', t')"
  obtain h w u h' w' u' where k: "k = (h, w, u)" "k' = (h', w', u')" by (metis prod.exhaust)
  from a(2)[unfolded k looking_acts]
  show "contents_part sel4_served k' s' t' \<and> messages_part sel4_served k' s' t' \<and> told_part sel4_served k' s' t'"
  proof
    assume "((h, w, u), h', w', u') \<in> k_acts sel4_served (s, t, s', t')"
    then show ?thesis using conjunct2[OF old] a(1) unfolding k by blast
  next
    assume "h' = h \<and> w' = w \<and> kernel_shows sel4_served (h, w, u') s' t'"
    then show ?thesis unfolding kernel_shows_def k by blast
  qed
qed

theorem looking_follows:
  "stops_follow looking" "tools_follow looking" "memory_follows looking" "contents_follow looking" "messages_follow looking" "changes_follow may looking"
proof -
  have after: "after_calls looking part = after_calls sel4_served part" for part
    unfolding after_calls_def looking_parts looking_fields ..
  have parts: "part k s t" if "kernel_shows sel4_served k s t" "part \<in> {stops_part sel4_served, tools_part sel4_served, Agentic_Kernel_View.memory_part sel4_served}" for part k s t
    using that unfolding kernel_shows_def by blast
  show "stops_follow looking" using served_stops_follow unfolding stops_follow_def looking_parts after
  proof (elim conjE, intro conjI looking_between)
    show "stops_part sel4_served k s t" if "kernel_shows sel4_served k s t" for k s t by (rule parts[OF that]) simp
  qed (assumption | simp only: served_parts(1) fst_conv)+
  show "tools_follow looking" using served_tools_follow unfolding tools_follow_def looking_parts after
  proof (elim conjE, intro conjI looking_between)
    show "tools_part sel4_served k s t" if "kernel_shows sel4_served k s t" for k s t by (rule parts[OF that]) simp
  qed (assumption | simp only: served_parts(2) fst_conv)+
  show "memory_follows looking" using served_memory_follows unfolding memory_follows_def looking_parts after
  proof (elim conjE, intro conjI looking_between)
    show "Agentic_Kernel_View.memory_part sel4_served k s t" if "kernel_shows sel4_served k s t" for k s t by (rule parts[OF that]) simp
  qed (assumption | simp only: served_parts(3) fst_conv)+
  show "contents_follow looking" using served_contents_follow unfolding contents_follow_def looking_parts after .
  show "messages_follow looking" using served_messages_follow unfolding messages_follow_def looking_parts after .
  show "changes_follow may looking" by (rule looking_changes_follow)
qed

text \<open>
  seL4 with the tool servers, whose steps between two requests are now the events of the C proof. What the programs are told is
  what the C proof says that they are told.

  In the C proof, a call to a sanitiser is answered at once, so nothing ever waits there. On seL4 the call waits until the sanitiser
  runs. So the messages at the sanitisers are set aside: no state is ruled out for them, and the theorem says nothing of them.
\<close>

definition sanitisers :: "system \<Rightarrow> 32 word set" where
  "sanitisers i = {ob. g_kind (config_of i) (c_obj_name (i_names i) ob) = Some Sanitiser}"

definition c_sel4 :: "system \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> ('d, told) sel4_served c_kernel" where
  "c_sel4 i prog = on_c i prog (set_aside (sanitisers i) looking)"

text \<open>It meets all six conditions, for every system and all programs.\<close>

theorem c_sel4_follows:
  "stops_follow (c_sel4 i prog)" "tools_follow (c_sel4 i prog)" "memory_follows (c_sel4 i prog)"
  "contents_follow (c_sel4 i prog)" "messages_follow (c_sel4 i prog)" "programs_follow i (c_sel4 i prog) prog"
  unfolding c_sel4_def
  by (rule on_c_follows set_aside_follows looking_follows programs_follow_from_changes set_aside_changes_follow)+

section \<open>Confidentiality for the C monitor on seL4\<close>

text \<open>
  Two runs of the C monitor on seL4, with the same events, in systems that differ only in their secret data. The hypotheses are those of
  \<open>THM-17\<close>. No condition on the kernel is left.
\<close>

theorem sel4_confidentiality:
  fixes i :: system and prog :: "pd_id \<Rightarrow> program" and es :: "sys_event list" and v v' :: secrets
    and c c' :: c_state and k k' :: "('d, told) sel4_served" and L :: label and pool :: nat
  assumes "tight_config (config_of i)"
    and "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v))"
    and "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v'))"
    and "real_run i (c_sel4 i prog) prog es v c k"
    and "real_run i (c_sel4 i prog) prog es v' c' k'"
    and "ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v'))"
    and "releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))"
  shows "stands (c_sel4 i prog) k c \<and> stands (c_sel4 i prog) k' c' \<and> c_low i L c = c_low i L c'"
  by (rule kernel_confidentiality[OF c_sel4_follows assms])

end

end
