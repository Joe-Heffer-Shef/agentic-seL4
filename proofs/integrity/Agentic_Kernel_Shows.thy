(*
 * What seL4 shows the monitor, in the terms that proofs/refinement/ uses. For issue 123.
 *
 * THM-18 (kernel_confidentiality in proofs/refinement/proof/Agentic_C_Kernel.thy) holds for any kernel that meets six
 * conditions, which Agentic_Kernel_View.thy defines. This theory proves the first two of seL4's abstract
 * specification: a domain that the core stops is stopped, and each grant of a tool is what the
 * holder's slots hold. Both sessions read the same Agentic_Kernel_View.thy.
 *)

theory Agentic_Kernel_Shows
  imports Agentic_Grants Agentic_seL4.Agentic_Kernel_View
begin

section \<open>The monitor's calls to seL4 for each call of the platform\<close>

text \<open>
  \<open>num d\<close> is the number that \<open>core.c\<close> uses for the domain \<open>d\<close>. The monitor holds its thread, \<open>thread d\<close>, in the
  slot \<open>thread_at d\<close>. The thread has the same owner as the domain's CNode.

  The rest is about the parts that are not proved here. \<open>acts\<close> narrows down what the untrusted parties do at an event,
  \<open>memory_does\<close> is what the kernel does in a call about memory or in one that asks a server, and the
  last five fields say what a state shows of memory, messages and programs. They can be anything.
\<close>

type_synonym 'd sel4 = "det_state global_state \<times> ('d key \<Rightarrow> cptr option)"

locale sel4_kernel = grant_slots_planned aag U use cn bits mt node cnode first depth tool ep tools most
  for aag :: "'a PAS" and U :: "'a set" and use :: "cptr \<Rightarrow> slot_use" and cn :: obj_ref and bits :: nat and mt :: obj_ref
    and node :: "'d \<Rightarrow> cptr" and cnode :: "'d \<Rightarrow> obj_ref" and first :: "'d \<Rightarrow> 64 word" and depth :: "'d \<Rightarrow> 8 word"
    and tool :: "32 word \<Rightarrow> cptr" and ep :: "32 word \<Rightarrow> obj_ref" and tools :: "32 word set" and most :: "64 word" +
  fixes num :: "'d \<Rightarrow> 32 word" and thread_at :: "'d \<Rightarrow> cptr" and thread :: "'d \<Rightarrow> obj_ref"
    and acts :: "'e \<Rightarrow> ('d sel4 \<times> 'd sel4) set" and memory_does :: "32 word plat_call \<Rightarrow> ('d sel4 \<times> 'd sel4) set"
    and shows_memory :: "'d sel4 \<Rightarrow> 32 word grants \<Rightarrow> bool" and shows_access :: "'d sel4 \<Rightarrow> (32 word \<Rightarrow> 32 word \<Rightarrow> 32 word) \<Rightarrow> bool"
    and shows_contents :: "'d sel4 \<Rightarrow> (32 word \<Rightarrow> string) \<Rightarrow> bool"
    and shows_waiting :: "'d sel4 \<Rightarrow> (32 word \<Rightarrow> waiting) \<Rightarrow> (32 word \<Rightarrow> waiting) \<Rightarrow> bool" and shows_told :: "'d sel4 \<Rightarrow> 't \<Rightarrow> bool"
  assumes numbers: "inj num" and own_thread: "inj thread"
    and threads: "\<And>d. use (thread_at d) = Thread" "\<And>d. pasObjectAbs aag (thread d) = pasObjectAbs aag (cnode d)"
begin

text \<open>
  A step in which the monitor resumes no domain. In a \<open>rest_step\<close> it changes no slot either. The untrusted parties
  can do anything in both.
\<close>

definition no_resume :: "(det_state global_state \<times> det_state global_state) set" where
  "no_resume = untrusted_step aag U \<union> (\<Inter>d. resting_step aag use mt cn bits (thread d))"

definition rest_step :: "(det_state global_state \<times> det_state global_state) set" where
  "rest_step = other_step aag U use mt \<inter> no_resume"

text \<open>
  What the monitor asks of seL4 when it gives, narrows or takes back the grant of a tool, as in \<open>install_as_assumed\<close>
  and the theorems after it. The second part of a state is \<open>intermediates\<close> in \<open>platform_sel4.c\<close>, which says that a
  slot is in use for a tool. The core numbers a
  domain's slots from 1 and moves on once one is in use, so it installs only into a slot that is not.
\<close>

abbreviation slot_copies :: "'d \<Rightarrow> cptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> kernel_call list" where
  "slot_copies d p sl rights \<equiv> grant_copies most (node d) (first d) (depth d) p sl rights"

fun tool_does :: "32 word plat_call \<Rightarrow> ('d sel4 \<times> 'd sel4) set" where
  "tool_does (Plat_Install n sl obj rights badge) = {((g, middle), (g', middle')). \<exists>d p. n = num d \<and> (d, sl) \<in> keys
     \<and> middle (d, sl) = None \<and> use p = Spare \<and> obj \<in> tools \<and> middle' = middle((d, sl) \<mapsto> p)
     \<and> (g, g') \<in> runs aag U use mt (all_work (grant_mint p (tool obj) (ucast badge) # slot_copies d p sl rights))}"
| "tool_does (Plat_Revoke n sl) = {((g, middle), (g', middle')). \<exists>d p. n = num d \<and> (d, sl) \<in> keys
     \<and> middle (d, sl) = Some p \<and> middle' = middle((d, sl) := None) \<and> (g, g') \<in> runs aag U use mt (all_work (grant_end p))}"
| "tool_does (Plat_Narrow n sl rights) = {((g, middle), (g', middle')). \<exists>d p. n = num d \<and> (d, sl) \<in> keys
     \<and> middle (d, sl) = Some p \<and> middle' = middle
     \<and> (g, g') \<in> runs aag U use mt (all_work (Revoke own_cnode p 64 # slot_copies d p sl rights))}"
| "tool_does (Plat_Cut_Off n sl rights) = {((g, middle), (g', middle')). \<exists>d p. n = num d \<and> (d, sl) \<in> keys
     \<and> middle (d, sl) = Some p \<and> middle' = middle
     \<and> (g, g') \<in> runs aag U use mt (all_work (grant_cut most (node d) (first d) (depth d) sl @ slot_copies d p sl rights))}"
| "tool_does _ = {}"

text \<open>The calls that are not about a tool.\<close>

definition no_tool_at :: "('d key \<Rightarrow> cptr option) \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> bool" where
  "no_tool_at middle n sl \<longleftrightarrow> (\<forall>d. n = num d \<and> (d, sl) \<in> keys \<longrightarrow> middle (d, sl) = None)"

fun about_memory :: "32 word plat_call \<Rightarrow> ('d key \<Rightarrow> cptr option) \<Rightarrow> bool" where
  "about_memory (Plat_Install n sl obj rights badge) middle \<longleftrightarrow> obj \<notin> tools \<and> no_tool_at middle n sl"
| "about_memory (Plat_Revoke n sl) middle \<longleftrightarrow> no_tool_at middle n sl"
| "about_memory (Plat_Narrow n sl rights) middle \<longleftrightarrow> no_tool_at middle n sl"
| "about_memory (Plat_Cut_Off n sl rights) middle \<longleftrightarrow> no_tool_at middle n sl"
| "about_memory _ middle \<longleftrightarrow> True"

text \<open>All that happens in a call, from any moment before it until any moment after it, in which nothing else is asked.\<close>

definition thread_does :: "kernel_call \<Rightarrow> ('d sel4 \<times> 'd sel4) set" where
  "thread_does c = {((g, middle), (g', middle')). middle' = middle \<and> (g, g') \<in> rest_step\<^sup>* O call_step aag use mt c O rest_step\<^sup>*}"

fun sel4_does :: "32 word plat_call \<Rightarrow> ('d sel4 \<times> 'd sel4) set" where
  "sel4_does (Plat_Suspend n) = (\<Union>d \<in> {d. n = num d}. thread_does (Suspend (thread_at d)))"
| "sel4_does (Plat_Resume n) = (\<Union>d \<in> {d. n = num d}. thread_does (Resume (thread_at d)))"
| "sel4_does c = {(k, k'). (fst k, fst k') \<in> no_resume\<^sup>* \<and>
     ((k, k') \<in> tool_does c \<or> about_memory c (snd k) \<and> (k, k') \<in> memory_does c)}"

section \<open>What a state shows\<close>

definition threads_held :: "(cslot_ptr \<Rightarrow> cap option) \<Rightarrow> bool" where
  "threads_held C \<longleftrightarrow> (\<forall>d. C (own_slot (thread_at d)) = Some (ThreadCap (thread d)))"

definition caps_in :: "32 word grants \<Rightarrow> 'd key \<Rightarrow> grant option" where
  "caps_in G = (\<lambda>(d, sl). G (num d) sl)"

definition shows_tools :: "'d sel4 \<Rightarrow> 32 word grants \<Rightarrow> bool" where
  "shows_tools = (\<lambda>(g, middle) G. in_place g middle (caps_in G) \<and> threads_held (caps_of_state (snd (fst g)))
     \<and> (\<forall>n sl. G n sl \<noteq> None \<longrightarrow> (\<exists>d. n = num d \<and> (d, sl) \<in> keys)))"

definition sel4 :: "('d sel4, 32 word, 'e, 't) kernel" where
  "sel4 = \<lparr>
    k_does = sel4_does,
    k_acts = \<lambda>e. {((g, middle), (g', middle')). middle' = middle \<and> (g, g') \<in> rest_step\<^sup>*} \<inter> acts e,
    k_quiet = {((g, middle), (g', middle')). middle' = middle \<and> (g, g') \<in> rest_step\<^sup>*},
    k_is_tool = \<lambda>obj. obj \<in> tools,
    k_stopped = \<lambda>(g, middle) n. \<forall>d. n = num d \<longrightarrow> stopped (snd (fst g)) (thread d),
    k_tools = shows_tools,
    k_memory = shows_memory, k_access = shows_access, k_contents = shows_contents, k_waiting = shows_waiting, k_told = shows_told\<rparr>"

text \<open>
  The one condition on \<open>memory_does\<close>: a call about memory leaves the grants of tools alone. The proof about these calls
  (issue 120) has to show it.
\<close>

definition memory_keeps_tools :: bool where
  "memory_keeps_tools \<longleftrightarrow> (\<forall>c g middle g' middle' caps. ((g, middle), (g', middle')) \<in> memory_does c \<and> about_memory c middle
     \<and> (g, g') \<in> no_resume\<^sup>* \<and> in_place g middle caps \<longrightarrow> middle' = middle \<and> in_place g' middle caps)"

section \<open>What stays true over a run\<close>

lemma no_resume_steps: "no_resume \<subseteq> untrusted_step aag U \<union> resting_step aag use mt cn bits (thread d)"
  unfolding no_resume_def by blast

lemma no_resume_planned: "no_resume \<subseteq> untrusted_step aag U \<union> planned_step aag use mt"
  using no_resume_steps resting_step_planned by blast

lemma rest_runs: "(g, g') \<in> rest_step\<^sup>* \<Longrightarrow> (g, g') \<in> no_resume\<^sup>*" "(g, g') \<in> rest_step\<^sup>* \<Longrightarrow> (g, g') \<in> (other_step aag U use mt)\<^sup>*"
  using rtrancl_mono[of rest_step no_resume] rtrancl_mono[of rest_step "other_step aag U use mt"] unfolding rest_step_def by blast+

lemma threads_stay:
  assumes run: "(g, g') \<in> (untrusted_step aag U \<union> planned_step aag use mt)\<^sup>*" and here: "in_place g middle caps"
    and held: "threads_held (caps_of_state (snd (fst g)))"
  shows "threads_held (caps_of_state (snd (fst g')))"
  unfolding threads_held_def
proof
  fix d
  obtain tc s m e tc' s' m' e' where g: "g = ((tc, s), m, e)" "g' = ((tc', s'), m', e')" by (metis prod.exhaust)
  have go: "may_go_on aag U ((tc, s), m, e)" and plan: "on_plan aag U use cn bits mt s" using here_plan(1,2)[OF here] g by simp_all
  have inv: "invs s" using go by (auto simp: may_run_def)
  have p: "slots_planned aag U (channels aag U s) use cn bits mt s" using plan unfolding on_plan_def by blast
  then have cn: "pasObjectAbs aag cn \<notin> U" "caps_of_state s (mt, tcb_cnode_index 0) = Some (own_cspace cn bits)"
    unfolding slots_planned_def by blast+
  have t: "\<not> tcb_at cn s" by (rule cnode_not_thread[OF inv cn(2)[unfolded own_cspace_def]])
  have c: "caps_of_state s (own_slot (thread_at d)) = Some (ThreadCap (thread d))" using held g by (simp add: threads_held_def)
  have "\<not> changing_slot use cn bits s (own_slot (thread_at d))" using changing_holds_channel[OF p] c by fastforce
  from planned_run_capabilities_unchanged[OF run[unfolded g] subset_refl some go plan cn(1) t this c]
  show "caps_of_state (snd (fst g')) (own_slot (thread_at d)) = Some (ThreadCap (thread d))"
    by (auto simp: g settled_def reply_cap_def same_frame_def)
qed

lemma thread_facts:
  assumes here: "in_place g middle caps"
  shows "pasObjectAbs aag (thread d) \<in> U" "one_thread aag (pasObjectAbs aag (thread d)) (snd (fst g))"
proof -
  have "caps_of_state (snd (fst g)) (own_slot (node d)) = Some (CNodeCap (cnode d) (unat (depth d)) [])"
    using here_plan(4)[OF here] by (simp add: nodes_held_def)
  then have "cnode d \<in> domain_cnodes use cn bits (snd (fst g))"
    unfolding domain_cnodes_def using nodes[of d] by blast
  then show "pasObjectAbs aag (thread d) \<in> U" "one_thread aag (pasObjectAbs aag (thread d)) (snd (fst g))"
    using here_plan(2)[OF here] unfolding on_plan_def threads(2) by blast+
qed

lemma stays_stopped:
  assumes "(g, g') \<in> no_resume\<^sup>*" "in_place g middle caps" "stopped (snd (fst g)) (thread d)"
  shows "stopped (snd (fst g')) (thread d)"
proof (rule stopped_until_resumed[OF _ here_plan(1,2)[OF assms(2)] some assms(3) thread_facts[OF assms(2)]])
  show "(g, g') \<in> (untrusted_step aag U \<union> resting_step aag use mt cn bits (thread d))\<^sup>*"
    using assms(1) rtrancl_mono[OF no_resume_steps[of d]] by blast
qed

lemma rest_in_place: "(g, g') \<in> rest_step\<^sup>* \<Longrightarrow> in_place g middle caps \<Longrightarrow> in_place g' middle caps"
  by (rule run_in_place[OF rest_runs(2)])

lemma no_resume_threads:
  "(g, g') \<in> no_resume\<^sup>* \<Longrightarrow> in_place g middle caps \<Longrightarrow> threads_held (caps_of_state (snd (fst g))) \<Longrightarrow> threads_held (caps_of_state (snd (fst g')))"
  using threads_stay rtrancl_mono[OF no_resume_planned] by blast

section \<open>One call to suspend or resume a domain\<close>

lemma call_step_quiet:
  assumes "(g, g') \<in> call_step aag use mt c" "\<not> changes_slots c"
  shows "(g, g') \<in> quiet_step aag use mt"
proof -
  obtain tc s m e where g: "g = ((tc, s), m, e)" by (metis prod.exhaust)
  show ?thesis using assms unfolding g call_step_def planned_step_def quiet_step_def by fastforce
qed

lemma saved_stopped: "(r, s1) \<in> fst (save_registers tc t st) \<Longrightarrow> stopped s1 = stopped st"
  by (drule registers_saved) (auto simp: stopped_heap fun_eq_iff split: if_splits)

lemma thread_step:
  assumes step: "(g, g') \<in> call_step aag use mt c" and c: "c = Suspend (thread_at d) \<or> c = Resume (thread_at d)"
    and here: "in_place g middle caps" and held: "threads_held (caps_of_state (snd (fst g)))"
  shows "stopped (snd (fst g')) = (stopped (snd (fst g)))(thread d := (c = Suspend (thread_at d)))"
proof -
  obtain tc s m e tc' s' m' e' where g: "g = ((tc, s), m, e)" "g' = ((tc', s'), m', e')" by (metis prod.exhaust)
  obtain u where u: "u \<in> U" using some by blast
  have go: "may_go_on aag U ((tc, s), m, e)" and plan: "on_plan aag U use cn bits mt s" using here_plan(1,2)[OF here] g by simp_all
  have ok: "may_run aag U s" using go by simp
  have m: "m = KernelMode" "e = Some (call_event c)"
    and carried: "\<And>r s1. (r, s1) \<in> fst (save_registers tc (cur_thread s) s) \<Longrightarrow> carries c s1"
    and planned: "(((tc, s), m, e), ((tc', s'), m', e')) \<in> planned_step aag use mt"
    using step unfolding g call_step_def by auto
  obtain uop where uop: "(((tc, s), m, e), ((tc', s'), m', e')) \<in> Step (ADT_A uop) ()"
    and mt: "ct_running s \<Longrightarrow> cur_thread s = mt"
    using planned unfolding planned_step_def by auto
  have event: "call_event c \<noteq> event.Interrupt" using c by auto
  then have r: "ct_running s" using go m by simp
  have "(tc', s') \<in> fst (kernel_entry (call_event c) tc s)"
    using uop m(1,2) by (auto simp: ADT_A_def global_automaton_def kernel_call_A_def)
  from entry_split[OF this] obtain r1 s1 r2 where e: "(r1, s1) \<in> fst (save_registers tc (cur_thread s) s)"
      "(r2, s') \<in> fst (call_kernel (call_event c) s1)" by blast
  note s1 = saved_may_run[OF ok u e(1)] and plan1 = saved_on_plan[OF plan ok u e(1)]
  have run: "cur_thread s1 = mt" "invs s1" "ct_running s1" using s1 r mt by (simp_all add: may_run_def)
  have "view s1 = view s" by (rule saved_view[OF e(1)])
  then have slot: "caps_of_state s1 (own_slot (thread_at d)) = Some (ThreadCap (thread d))"
    using held g by (simp add: view_def threads_held_def)
  from c show ?thesis
  proof
    assume c': "c = Suspend (thread_at d)"
    from suspend_stops(2)[OF plan1 run threads(1) slot carried[OF e(1), unfolded c'] e(2)[unfolded c']]
    show ?thesis by (simp add: g saved_stopped[OF e(1)] c')
  next
    assume c': "c = Resume (thread_at d)"
    from resume_starts(2)[OF plan1 run threads(1) slot carried[OF e(1), unfolded c'] e(2)[unfolded c']]
    show ?thesis by (simp add: g saved_stopped[OF e(1)] c')
  qed
qed

lemma thread_does_shows:
  assumes run: "((g, middle), (g', middle')) \<in> thread_does c" and c: "c = Suspend (thread_at d) \<or> c = Resume (thread_at d)"
    and here: "in_place g middle caps" and held: "threads_held (caps_of_state (snd (fst g)))"
  shows "middle' = middle" "in_place g' middle caps" "threads_held (caps_of_state (snd (fst g')))"
    and "stopped (snd (fst g)) (thread d') \<or> d' = d \<Longrightarrow> d' = d \<longrightarrow> c = Suspend (thread_at d) \<Longrightarrow> stopped (snd (fst g')) (thread d')"
proof -
  obtain h h' where h: "(g, h) \<in> rest_step\<^sup>*" "(h, h') \<in> call_step aag use mt c" "(h', g') \<in> rest_step\<^sup>*" and m: "middle' = middle"
    using run unfolding thread_does_def by auto
  have quiet: "(h, h') \<in> other_step aag U use mt" using call_step_quiet[OF h(2)] c by auto
  note 1 = rest_in_place[OF h(1) here] no_resume_threads[OF rest_runs(1)[OF h(1)] here held]
  have 2: "in_place h' middle caps" "threads_held (caps_of_state (snd (fst h')))"
    using others_in_place[OF quiet 1(1)] threads_stay[OF r_into_rtrancl 1] quiet quiet_step_planned by blast+
  show "middle' = middle" by (rule m)
  show "in_place g' middle caps" "threads_held (caps_of_state (snd (fst g')))"
    using rest_in_place[OF h(3) 2(1)] no_resume_threads[OF rest_runs(1)[OF h(3)] 2] by blast+
  assume s: "stopped (snd (fst g)) (thread d') \<or> d' = d" "d' = d \<longrightarrow> c = Suspend (thread_at d)"
  have "stopped (snd (fst h')) (thread d')"
  proof (cases "d' = d")
    case True
    then show ?thesis using s(2) thread_step[OF h(2) c 1] by simp
  next
    case False
    then have "stopped (snd (fst h)) (thread d')" using stays_stopped[OF rest_runs(1)[OF h(1)] here] s(1) by blast
    then show ?thesis using False thread_step[OF h(2) c 1] own_thread by (auto dest: injD)
  qed
  then show "stopped (snd (fst g')) (thread d')" by (rule stays_stopped[OF rest_runs(1)[OF h(3)] 2(1)])
qed

section \<open>What the calls do to the grants of tools\<close>

abbreviation tool_grants :: "32 word shown \<Rightarrow> 32 word grants" where
  "tool_grants s \<equiv> grants_of (\<lambda>obj. obj \<in> tools) (s_grants s)"

lemma tool_grants_set:
  "tool_grants (set_grant n sl x s) = (tool_grants s)(n := (tool_grants s n)(sl :=
     case x of None \<Rightarrow> None | Some (obj, r, b) \<Rightarrow> if obj \<in> tools then Some (obj, r, b) else None))"
  "tool_grants (set_rights n sl r s) = (tool_grants s)(n := (tool_grants s n)(sl :=
     map_option (\<lambda>(obj, _, b). (obj, r, b)) (tool_grants s n sl)))"
  by (auto simp: grants_of_def set_rights_def set_grant_def fun_eq_iff split: option.splits)

lemma caps_in_set: "caps_in (G(num d := (G (num d))(sl := x))) = (caps_in G)((d, sl) := x)"
  using numbers by (auto simp: caps_in_def fun_eq_iff dest: injD)

lemma no_tool:
  assumes "shows_tools (g, middle) G" "no_tool_at middle n sl"
  shows "G n sl = None"
proof (rule ccontr)
  assume a: "G n sl \<noteq> None"
  then obtain d where d: "n = num d" "(d, sl) \<in> keys" using assms(1) by (simp only: shows_tools_def prod.case) blast
  then have none: "map_option own_slot (middle (d, sl)) = None" using assms(2) unfolding no_tool_at_def by simp
  have place: "in_place g middle (caps_in G)" using assms(1) unfolding shows_tools_def prod.case by blast
  have "caps_in G (d, sl) = None" by (rule no_grant_shown(1)[OF here_plan(7)[OF place] d(2) none])
  then show False using a d(1) by (simp add: caps_in_def)
qed

lemma shows_tools_upd:
  assumes "shows_tools (g, middle) G" "(d, sl) \<in> keys" "(g, g') \<in> no_resume\<^sup>*"
    and "in_place g' middle' ((caps_in G)((d, sl) := x))"
  shows "shows_tools (g', middle') (G(num d := (G (num d))(sl := x)))"
proof -
  have here: "in_place g middle (caps_in G)" "threads_held (caps_of_state (snd (fst g)))"
      "\<forall>n sl. G n sl \<noteq> None \<longrightarrow> (\<exists>d. n = num d \<and> (d, sl) \<in> keys)"
    using assms(1) unfolding shows_tools_def prod.case by blast+
  have "\<exists>d. n = num d \<and> (d, sl') \<in> keys" if a: "(G(num d := (G (num d))(sl := x))) n sl' \<noteq> None" for n sl'
  proof (cases "n = num d \<and> sl' = sl")
    case False
    then have "G n sl' \<noteq> None" using a by (auto split: if_splits)
    then show ?thesis using here(3) by blast
  qed (use assms(2) in blast)
  then show ?thesis
    unfolding shows_tools_def prod.case caps_in_set using assms(4) no_resume_threads[OF assms(3) here(1,2)] by blast
qed

lemma tool_does_shows:
  assumes run: "((g, middle), (g', middle')) \<in> tool_does c" and calm: "(g, g') \<in> no_resume\<^sup>*"
    and here: "shows_tools (g, middle) (tool_grants s)"
  shows "shows_tools (g', middle') (tool_grants (plat_effect c s))"
proof -
  have place: "in_place g middle (caps_in (tool_grants s))" using here unfolding shows_tools_def by blast
  have grant: "\<exists>obj r b. caps_in (tool_grants s) (d, sl) = Some (obj, r, b) \<and> tool_grants s (num d) sl = Some (obj, r, b)"
    if "(d, sl) \<in> keys" "middle (d, sl) = Some p" for d sl p
  proof -
    have "map_option own_slot (middle (d, sl)) = Some (own_slot p)" using that(2) by simp
    from grant_shown[OF here_plan(7)[OF place] that(1) this] show ?thesis by (metis caps_in_def case_prod_conv)
  qed
  show ?thesis
  proof (cases c)
    case (Plat_Install n sl obj rights badge)
    then obtain d p where d: "n = num d" "(d, sl) \<in> keys" "middle (d, sl) = None" "use p = Spare" "obj \<in> tools" "middle' = middle((d, sl) \<mapsto> p)"
      "(g, g') \<in> runs aag U use mt (all_work (grant_mint p (tool obj) (ucast badge) # slot_copies d p sl rights))"
      using run by auto
    have "map_option own_slot (middle (d, sl)) = None" using d(3) by simp
    note none = no_grant_shown(1)[OF here_plan(7)[OF place] d(2) this]
    show ?thesis unfolding Plat_Install plat_effect.simps tool_grants_set d(1,6)
      using shows_tools_upd[OF here d(2) calm install_as_assumed[OF d(2) place none d(4,5,7)]] d(5) by simp
  next
    case (Plat_Revoke n sl)
    then obtain d p where d: "n = num d" "(d, sl) \<in> keys" "middle (d, sl) = Some p" "middle' = middle((d, sl) := None)"
      "(g, g') \<in> runs aag U use mt (all_work (grant_end p))" using run by auto
    show ?thesis unfolding Plat_Revoke plat_effect.simps tool_grants_set d(1,4)
      using shows_tools_upd[OF here d(2) calm revoke_as_assumed(1)[OF d(2) place d(3,5)]] by simp
  next
    case (Plat_Narrow n sl rights)
    then obtain d p where d: "n = num d" "(d, sl) \<in> keys" "middle (d, sl) = Some p" "middle' = middle"
      "(g, g') \<in> runs aag U use mt (all_work (Revoke own_cnode p 64 # slot_copies d p sl rights))" using run by auto
    obtain obj r b where o: "caps_in (tool_grants s) (d, sl) = Some (obj, r, b)" "tool_grants s (num d) sl = Some (obj, r, b)"
      using grant[OF d(2,3)] by blast
    show ?thesis unfolding Plat_Narrow plat_effect.simps tool_grants_set d(1,4) o(2)
      using shows_tools_upd[OF here d(2) calm narrow_as_assumed(1)[OF d(2) place d(3) o(1) d(5)]] by simp
  next
    case (Plat_Cut_Off n sl rights)
    then obtain d p where d: "n = num d" "(d, sl) \<in> keys" "middle (d, sl) = Some p" "middle' = middle"
      "(g, g') \<in> runs aag U use mt (all_work (grant_cut most (node d) (first d) (depth d) sl @ slot_copies d p sl rights))" using run by auto
    obtain obj r b where o: "caps_in (tool_grants s) (d, sl) = Some (obj, r, b)" "tool_grants s (num d) sl = Some (obj, r, b)"
      using grant[OF d(2,3)] by blast
    show ?thesis unfolding Plat_Cut_Off plat_effect.simps tool_grants_set d(1,4) o(2)
      using shows_tools_upd[OF here d(2) calm cut_off_as_assumed(1)[OF d(2) place d(3) o(1) d(5)]] by simp
  qed (use run in simp_all)
qed

text \<open>A call about memory changes no grant of a tool, in what the core is told.\<close>

lemma memory_effect:
  assumes "about_memory c middle" "shows_tools (g, middle) (tool_grants s)"
  shows "tool_grants (plat_effect c s) = tool_grants s"
proof -
  have same: "(tool_grants s)(n := (tool_grants s n)(sl := x)) = tool_grants s" if "no_tool_at middle n sl" "x = None" for n sl x
    using no_tool[OF assms(2) that(1)] that(2) by (metis fun_upd_triv)
  show ?thesis
  proof (cases c)
    case (Plat_Install n sl obj rights badge)
    then show ?thesis using assms(1) same[of n sl None] by (simp only: plat_effect.simps tool_grants_set about_memory.simps) simp
  next
    case (Plat_Revoke n sl)
    then show ?thesis using assms(1) same[of n sl None] by (simp only: plat_effect.simps tool_grants_set about_memory.simps) simp
  next
    case (Plat_Narrow n sl rights)
    then have a: "no_tool_at middle n sl" using assms(1) by simp
    show ?thesis unfolding Plat_Narrow plat_effect.simps tool_grants_set by (rule same[OF a]) (simp add: no_tool[OF assms(2) a])
  next
    case (Plat_Cut_Off n sl rights)
    then have a: "no_tool_at middle n sl" using assms(1) by simp
    show ?thesis unfolding Plat_Cut_Off plat_effect.simps tool_grants_set by (rule same[OF a]) (simp add: no_tool[OF assms(2) a])
  qed (simp_all add: set_access_def)
qed

section \<open>The first two conditions of THM-18\<close>

lemma shown_parts:
  "stops_part sel4 (g, middle) s t \<longleftrightarrow> (\<forall>d. \<not> s_running s (num d) \<longrightarrow> stopped (snd (fst g)) (thread d))"
  "tools_part sel4 (g, middle) s t \<longleftrightarrow> shows_tools (g, middle) (tool_grants s)"
  unfolding stops_part_def tools_part_def by (auto simp: sel4_def)

lemma shown_here:
  assumes "kernel_shows sel4 (g, middle) s t"
  shows "\<And>d. \<not> s_running s (num d) \<Longrightarrow> stopped (snd (fst g)) (thread d)" "shows_tools (g, middle) (tool_grants s)"
    "in_place g middle (caps_in (tool_grants s))" "threads_held (caps_of_state (snd (fst g)))"
  using assms unfolding kernel_shows_def shown_parts by (auto simp: shows_tools_def)

text \<open>
  A domain that the core has suspended is stopped, after any calls of the platform and whatever the untrusted
  parties do, until the core resumes it. This holds of every \<open>memory_does\<close>, if its steps resume no domain.
\<close>

theorem sel4_stops_follow: "stops_follow sel4"
  unfolding stops_follow_def
proof
  show "between_calls sel4 (stops_part sel4)"
    unfolding between_calls_def
  proof (intro allI impI, elim conjE)
    fix k k' s t assume a: "kernel_shows sel4 k s t" "(k, k') \<in> k_quiet sel4 \<or> (\<exists>e. (k, k') \<in> k_acts sel4 e)"
    obtain g middle g' middle' where k: "k = (g, middle)" "k' = (g', middle')" by (metis surj_pair)
    have "(g, g') \<in> rest_step\<^sup>*" using a(2) unfolding k by (auto simp: sel4_def)
    then show "stops_part sel4 k' s t" unfolding k shown_parts
      using shown_here(1,3)[OF a(1)[unfolded k]] stays_stopped rest_runs(1) by blast
  qed
  show "after_calls sel4 (stops_part sel4)"
    unfolding after_calls_def
  proof (intro allI impI, elim conjE)
    fix c k k' s t assume a: "kernel_shows sel4 k s t" "(k, k') \<in> k_does sel4 c"
    obtain g middle g' middle' where k: "k = (g, middle)" "k' = (g', middle')" by (metis surj_pair)
    note here = shown_here[OF a(1)[unfolded k]]
    have does: "((g, middle), (g', middle')) \<in> sel4_does c" using a(2) unfolding k by (simp add: sel4_def)
    have calm: "stops_part sel4 k' (plat_effect c s) t" if "(g, g') \<in> no_resume\<^sup>*" "s_running (plat_effect c s) = s_running s"
      unfolding k shown_parts that(2) using here(1,3) stays_stopped[OF that(1)] by blast
    show "stops_part sel4 k' (plat_effect c s) t"
    proof (cases c)
      case (Plat_Suspend n)
      then obtain d where d: "n = num d" "((g, middle), (g', middle')) \<in> thread_does (Suspend (thread_at d))" using does by auto
      show ?thesis unfolding k shown_parts Plat_Suspend d(1)
        using thread_does_shows(4)[OF d(2) _ here(3,4)] here(1) by (auto dest: injD[OF numbers] split: if_splits)
    next
      case (Plat_Resume n)
      then obtain d where d: "n = num d" "((g, middle), (g', middle')) \<in> thread_does (Resume (thread_at d))" using does by auto
      show ?thesis unfolding k shown_parts Plat_Resume d(1)
        using thread_does_shows(4)[OF d(2) _ here(3,4)] here(1) by (auto dest: injD[OF numbers] split: if_splits)
    qed (use does calm in \<open>simp_all add: set_grant_def set_rights_def set_access_def\<close>)
  qed
qed

text \<open>Each grant of a tool that the core has given is what the holder's slots hold, and the holder has no other.\<close>

theorem sel4_tools_follow:
  assumes "memory_keeps_tools"
  shows "tools_follow sel4"
  unfolding tools_follow_def
proof
  show "between_calls sel4 (tools_part sel4)"
    unfolding between_calls_def
  proof (intro allI impI, elim conjE)
    fix k k' s t assume a: "kernel_shows sel4 k s t" "(k, k') \<in> k_quiet sel4 \<or> (\<exists>e. (k, k') \<in> k_acts sel4 e)"
    obtain g middle g' middle' where k: "k = (g, middle)" "k' = (g', middle')" by (metis surj_pair)
    have r: "(g, g') \<in> rest_step\<^sup>*" "middle' = middle" using a(2) unfolding k by (auto simp: sel4_def)
    note here = shown_here[OF a(1)[unfolded k]]
    show "tools_part sel4 k' s t" unfolding k shown_parts r(2)
      using here(2) rest_in_place[OF r(1) here(3)] no_resume_threads[OF rest_runs(1)[OF r(1)] here(3,4)] by (simp add: shows_tools_def)
  qed
  show "after_calls sel4 (tools_part sel4)"
    unfolding after_calls_def
  proof (intro allI impI, elim conjE)
    fix c k k' s t assume a: "kernel_shows sel4 k s t" "(k, k') \<in> k_does sel4 c"
    obtain g middle g' middle' where k: "k = (g, middle)" "k' = (g', middle')" by (metis surj_pair)
    note here = shown_here[OF a(1)[unfolded k]]
    have does: "((g, middle), (g', middle')) \<in> sel4_does c" using a(2) unfolding k by (simp add: sel4_def)
    have thread: "tools_part sel4 k' (plat_effect c s) t" if "((g, middle), (g', middle')) \<in> thread_does e" "e = Suspend (thread_at d) \<or> e = Resume (thread_at d)"
      "s_grants (plat_effect c s) = s_grants s" for d e
      unfolding k shown_parts that(3) using here(2) thread_does_shows(1-3)[OF that(1,2) here(3,4)] by (simp add: shows_tools_def)
    have other: "tools_part sel4 k' (plat_effect c s) t" if o: "(g, g') \<in> no_resume\<^sup>*" "((g, middle), (g', middle')) \<in> tool_does c \<or>
        about_memory c middle \<and> ((g, middle), (g', middle')) \<in> memory_does c"
      unfolding k shown_parts using o(2)
    proof
      assume "((g, middle), (g', middle')) \<in> tool_does c"
      then show "shows_tools (g', middle') (tool_grants (plat_effect c s))" by (rule tool_does_shows[OF _ o(1) here(2)])
    next
      assume m: "about_memory c middle \<and> ((g, middle), (g', middle')) \<in> memory_does c"
      then have "middle' = middle \<and> in_place g' middle (caps_in (tool_grants s))"
        using assms o(1) here(3) unfolding memory_keeps_tools_def by blast
      then show "shows_tools (g', middle') (tool_grants (plat_effect c s))"
        using memory_effect[OF _ here(2)] m here(2) no_resume_threads[OF o(1) here(3,4)] by (simp add: shows_tools_def)
    qed
    show "tools_part sel4 k' (plat_effect c s) t"
    proof (cases c)
      case (Plat_Suspend n)
      then show ?thesis using does thread by auto
    next
      case (Plat_Resume n)
      then show ?thesis using does thread by auto
    qed (use does other in simp_all)
  qed
qed

end

section \<open>The conditions can hold\<close>

text \<open>
  In the example with one agent, the monitor is about to suspend it. The core has given no grant and counts the agent as running,
  which is what this state shows. After the call, the agent is stopped.
\<close>

context Arch
begin

theorem sel4_kernel_witness:
  defines "ker \<equiv> sel4_kernel.sel4 example {Agent} example_use monitor_cnode 4 monitor_thread (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode)
      (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) (\<lambda>_. tool_endpoint) {0} 1 (\<lambda>_. 1) (\<lambda>_. 3) (\<lambda>_. agent_thread) (\<lambda>_ :: unit. UNIV) (\<lambda>_. {})
      (\<lambda>_ _. True) (\<lambda>_ _. True) (\<lambda>_ _. True) (\<lambda>_ _ _. True) (\<lambda>_ (_ :: unit). True)"
  shows "sel4_kernel example {Agent} example_use (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode) (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) {0} 1
      (\<lambda>_. 1) (\<lambda>_. 3) (\<lambda>_. agent_thread)"
    and "\<exists>k k' s t. kernel_shows ker k s t \<and> (k, k') \<in> k_does ker (Plat_Suspend 1) \<and> \<not> k_stopped ker k 1 \<and> k_stopped ker k' 1"
proof -
  let ?c = "Suspend 3"
  let ?g = "((call_context ?c, monitor_at_work ?c), KernelMode, Some (SyscallEvent SysCall))"
  let ?s = "\<lparr>s_running = \<lambda>_. True, s_grants = \<lambda>_ _. None, s_access = \<lambda>_ _. 0, s_contents = \<lambda>_. '''', s_queue = \<lambda>_. [],
      s_inflight = \<lambda>_. []\<rparr> :: 32 word shown"
  show planned: "sel4_kernel example {Agent} example_use (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode) (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) {0} 1
      (\<lambda>_. 1) (\<lambda>_. 3) (\<lambda>_. agent_thread)"
    by (rule sel4_kernel.intro[OF example_planned], unfold_locales) (simp_all add: example_use_def inj_on_def)
  interpret ex: sel4_kernel example "{Agent}" example_use monitor_cnode 4 monitor_thread "\<lambda>_ :: unit. 4" "\<lambda>_. agent_cnode"
    "\<lambda>_. 1" "\<lambda>_. 2" "\<lambda>_. 6" "\<lambda>_. tool_endpoint" "{0}" 1 "\<lambda>_. 1" "\<lambda>_. 3" "\<lambda>_. agent_thread" "\<lambda>_ :: unit. UNIV" "\<lambda>_. {}"
    "\<lambda>_ _. True" "\<lambda>_ _. True" "\<lambda>_ _. True" "\<lambda>_ _ _. True" "\<lambda>_ (_ :: unit). True" by (rule planned)
  have ker: "ker = ex.sel4" by (simp add: ker_def)
  have listed: "listed example_use ?c" by (rule example_calls)
  note w = monitor_call_witness[OF listed]
  obtain tc s where step: "(?g, ((tc, s), UserMode, None)) \<in> library_step example example_use monitor_thread monitor_buffer"
    and before: "st_tcb_at ((=) Running) agent_thread (snd (fst ?g))" and after: "st_tcb_at ((=) Inactive) agent_thread s"
    using suspend_step by blast
  have call: "(?g, ((tc, s), UserMode, None)) \<in> call_step example example_use monitor_thread ?c"
  proof -
    have carried: "no_vcpu_active (arch_state s1) \<and> carries ?c s1"
      if "(r, s1) \<in> fst (save_registers (call_context ?c) (cur_thread (monitor_at_work ?c)) (monitor_at_work ?c))" for r s1
      using w(4) that by auto
    have "\<exists>uop. (?g, ((tc, s), UserMode, None)) \<in> Step (ADT_A uop) ()" using step unfolding library_step_def by auto
    then have "(?g, ((tc, s), UserMode, None)) \<in> planned_step example example_use monitor_thread"
      using carried listed unfolding planned_step_def by (auto intro!: exI[of _ ?c])
    then show ?thesis using carried listed unfolding call_step_def by auto
  qed
  have caps: "caps_of_state (monitor_at_work ?c) = caps_of_state agent_at_work" using same_view by (simp add: view_def)
  have held: "ex.threads_held (caps_of_state (monitor_at_work ?c))"
    unfolding ex.threads_held_def by (simp add: caps example_places monitor_slots)
  have place: "ex.in_place ?g Map.empty Map.empty" using example_in_place[OF listed] by simp
  have empty: "ex.caps_in (\<lambda>_ _. None) = Map.empty" by (auto simp: ex.caps_in_def fun_eq_iff)
  have none: "grants_of P (\<lambda>_ _. None) = (\<lambda>_ _. None)" for P :: "32 word \<Rightarrow> bool" by (simp add: grants_of_def fun_eq_iff)
  have "stops_part ex.sel4 (?g, Map.empty) ?s ()" unfolding ex.shown_parts by simp
  moreover have "tools_part ex.sel4 (?g, Map.empty) ?s ()"
    unfolding ex.shown_parts ex.shows_tools_def using place held by (simp add: none empty)
  moreover have "memory_part ex.sel4 (?g, Map.empty) ?s ()" "contents_part ex.sel4 (?g, Map.empty) ?s ()"
    "messages_part ex.sel4 (?g, Map.empty) ?s ()" "told_part ex.sel4 (?g, Map.empty) ?s ()"
    unfolding memory_part_def contents_part_def messages_part_def told_part_def ex.sel4_def by simp_all
  ultimately have fits: "kernel_shows ker (?g, Map.empty) ?s ()" unfolding ker kernel_shows_def by blast
  have "((?g, Map.empty), (((tc, s), UserMode, None), Map.empty)) \<in> ex.thread_does ?c"
    unfolding ex.thread_does_def using call by blast
  then have does: "((?g, Map.empty), (((tc, s), UserMode, None), Map.empty)) \<in> k_does ker (Plat_Suspend 1)"
    unfolding ker ex.sel4_def by simp
  have "\<not> k_stopped ker (?g, Map.empty) 1" "k_stopped ker (((tc, s), UserMode, None), Map.empty) 1"
    unfolding ker ex.sel4_def using before after by (auto simp: stopped_def states_def pred_tcb_at_def obj_at_def get_tcb_def)
  then show "\<exists>k k' s t. kernel_shows ker k s t \<and> (k, k') \<in> k_does ker (Plat_Suspend 1) \<and> \<not> k_stopped ker k 1 \<and> k_stopped ker k' 1"
    using fits does by blast
qed

end

end
