(*
 * seL4 with the tool servers, and with what programs were told. This adds to the kernel in Agentic_Memory_Shows.thy
 * what the last two conditions of THM-18 are about: the messages that the kernel or a server holds, and the steps of
 * programs. All six conditions are proved of this kernel, the last one in the form that Agentic_Kernel_View.thy
 * gives it (changes_follow).
 *)

theory Agentic_Servers_Show
  imports Agentic_Programs_Show
begin

section \<open>While a server cleans up\<close>

text \<open>
  The monitor asks a server to drop what came with a badge, and waits for the answer. Meanwhile it has the priority of the servers,
  and the agents have a lower one, so only the monitor and the servers run. \<open>servers\<close> are the parties that the tool servers are, and
  \<open>P\<close> the first address of each shared page.

  A \<open>serving_step\<close> is a step of the monitor that changes no slot, or a step of a server that leaves the shared pages and the places of
  the message buffers as they are. That is a condition on the servers' code. They can do anything else.
\<close>

definition same_pages :: "obj_ref set \<Rightarrow> det_state global_state \<Rightarrow> det_state global_state \<Rightarrow> bool" where
  "same_pages P g g' \<longleftrightarrow> (\<forall>p \<in> P. \<forall>i :: 12 word. underlying_memory (machine_state (snd (fst g'))) (p + ucast i)
     = underlying_memory (machine_state (snd (fst g))) (p + ucast i))"

definition server_step :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> 'a set \<Rightarrow> obj_ref set \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "server_step aag U servers P = {(g, g') \<in> untrusted_step aag U.
     (ct_running (snd (fst g)) \<longrightarrow> pasObjectAbs aag (cur_thread (snd (fst g))) \<in> servers)
     \<and> no_vcpu_active (arch_state (snd (fst g))) \<and> same_pages P g g'
     \<and> auth_ipc_buffers (snd (fst g')) = auth_ipc_buffers (snd (fst g))}"

definition serving_step :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> 'a set \<Rightarrow> obj_ref set
    \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "serving_step aag U use mt servers P =
     {(g, g') \<in> quiet_step aag use mt. fst (snd g) \<noteq> KernelMode \<longrightarrow> same_pages P g g'} \<union> server_step aag U servers P"

lemma serving_other: "serving_step aag U use mt servers P \<subseteq> other_step aag U use mt"
  unfolding serving_step_def server_step_def by blast

lemma others_keep_mappings:
  assumes step: "(g, g') \<in> untrusted_step aag U" and go: "may_go_on aag U g" and me: "me \<notin> U"
    and own: "own_mappings aag me (snd (fst g))"
  shows "own_mappings aag me (snd (fst g'))"
proof -
  obtain tc s k e tc' s' k' e' where g: "g = ((tc, s), k, e)" "g' = ((tc', s'), k', e')" by (metis prod.exhaust)
  have own: "own_mappings aag me s" using own by (simp add: g)
  have same: "own_mappings aag me y" if "only_machine x y" "own_mappings aag me x" for x y :: det_state
    using that unfolding only_machine_def own_mappings_def by auto
  have "own_mappings aag me s'"
    using step[unfolded g] go[unfolded g]
  proof (cases rule: step_cases)
    case (enter u ev s1 r r1)
    obtain tcb where t: "kheap s (cur_thread s) = Some (TCB tcb)"
      "s1 = s\<lparr>kheap := (kheap s)(cur_thread s \<mapsto> TCB (tcb\<lparr>tcb_arch := arch_tcb_context_set tc (tcb_arch tcb)\<rparr>))\<rparr>"
      using registers_saved[OF enter(2)] by blast
    have "leads_home aag me ko" if "kheap s1 y = Some ko" "pasObjectAbs aag y = me" for y ko
    proof (cases "y = cur_thread s")
      case True
      then have "leads_home aag me (TCB tcb)" using own t(1) that(2) unfolding own_mappings_def by blast
      then show ?thesis using that(1) True by (auto simp: t(2))
    next
      case False
      then have "kheap s y = Some ko" using that(1) by (simp add: t(2))
      then show ?thesis using own that(2) unfolding own_mappings_def by blast
    qed
    then have "own_mappings aag me s1" unfolding own_mappings_def by blast
    moreover have int: "integrity (for_state (running aag u) s1) {} s1 s'"
      using use_valid[OF enter(3) kernel_entry_integrity] may_run_may_enter[OF enter(4,1,5)] by blast
    ultimately have "own_mappings (for_state (running aag u) s1) me s'"
      by (intro home_kept[OF int]) (use enter(1) me in \<open>auto simp: home_same\<close>)
    then show ?thesis by (simp add: home_same)
  next
    case (compute u uop r)
    have "only_machine s s'" by (rule use_valid[OF compute(4) program_only_machine]) (rule only_machine_refl)
    then show ?thesis using own by (rule same)
  next
    case (interrupt r)
    have "only_machine s s'" by (rule use_valid[OF interrupt(1) irq_only_machine]) (rule only_machine_refl)
    then show ?thesis using own by (rule same)
  qed
  then show ?thesis by (simp add: g)
qed

section \<open>The kernel, with what the servers hold and what programs were told\<close>

text \<open>
  A state has two more parts. The first says which calls each server has taken from the kernel and not answered. This is the table
  \<open>sessions\<close> in \<open>dispatch.c\<close>. The second is what the programs were told so far.
\<close>

type_synonym desk = "32 word \<Rightarrow> waiting"
type_synonym ('d, 't) sel4_served = "'d sel4_mem \<times> desk \<times> 't"

text \<open>
  What the server's answer means. \<open>proofs/calls/\<close> proves it of the C code (\<open>clean_up\<close>): after it says that it has dropped the
  calls with a badge, it holds none of them.
\<close>

definition dropped :: "bool \<Rightarrow> 32 word \<Rightarrow> nat \<Rightarrow> desk \<Rightarrow> desk \<Rightarrow> bool" where
  "dropped asked x b w w' \<longleftrightarrow> (\<forall>y. set (w' y) \<subseteq> set (if asked \<and> y = x then without_badge b (w y) else w y))"

locale sel4_served =
  srv?: sel4_memory aag U use cn bits mt node cnode first depth tool ep tools most num thread_at thread number space label frame at page
    writable shared stores as_text "\<lambda>_ :: unit. UNIV"
    "\<lambda>_. {(k, k'). (fst (fst k), fst (fst k')) \<in> (serving_step aag U use mt servers (page ` fst ` shared))\<^sup>*}"
    "\<lambda>_ _ _. True" "\<lambda>_ (_ :: unit). True"
  for aag :: "'a PAS" and U :: "'a set" and use :: "cptr \<Rightarrow> slot_use" and cn :: obj_ref and bits :: nat and mt :: obj_ref
    and node :: "'d \<Rightarrow> cptr" and cnode :: "'d \<Rightarrow> obj_ref" and first :: "'d \<Rightarrow> 64 word" and depth :: "'d \<Rightarrow> 8 word"
    and tool :: "32 word \<Rightarrow> cptr" and ep :: "32 word \<Rightarrow> obj_ref" and tools :: "32 word set" and most :: "64 word"
    and num :: "'d \<Rightarrow> 32 word" and thread_at :: "'d \<Rightarrow> cptr" and thread :: "'d \<Rightarrow> obj_ref"
    and number :: "'d \<Rightarrow> asid" and space :: "'d \<Rightarrow> cptr" and label :: "'d \<Rightarrow> 'a"
    and frame :: "32 word \<Rightarrow> 'd \<Rightarrow> cptr" and at :: "32 word \<Rightarrow> 'd \<Rightarrow> vspace_ref" and page :: "32 word \<Rightarrow> obj_ref"
    and writable :: "32 word \<Rightarrow> bool" and shared :: "(32 word \<times> 'd) set" and stores :: "32 word set" and as_text :: "(12 word \<Rightarrow> 8 word) \<Rightarrow> string"
    and servers :: "'a set" +
  fixes named :: "'d \<Rightarrow> string" and said :: "((register \<Rightarrow> machine_word) \<Rightarrow> string)"
  assumes own_endpoints: "inj_on ep tools" and own_names: "\<And>d e. pasObjectAbs aag (cnode d) = pasObjectAbs aag (cnode e) \<Longrightarrow> named d = named e"
    and no_grants: "servers \<inter> range (\<lambda>d. pasObjectAbs aag (cnode d)) = {}"
begin

text \<open>Each message that waits in the kernel, or that a server has, is one that the core knows of. The core can know of others, which are gone.\<close>

definition shows_waiting :: "('d, 't) sel4_served \<Rightarrow> (32 word \<Rightarrow> waiting) \<Rightarrow> (32 word \<Rightarrow> waiting) \<Rightarrow> bool" where
  "shows_waiting = (\<lambda>(((g, middle), held), taken, told) q f.
     messages_shown named said (snd (fst g)) q f \<and> only_by_grant (snd (fst g)) \<and> others_cannot_send (snd (fst g))
     \<and> (\<forall>x. set (taken x) \<subseteq> set (f x)))"

text \<open>
  The core asks a server only after it has suspended the domain with the badge and taken the right away. A stopped thread waits
  for nothing, so no message with that badge is left in the kernel (\<open>none_waits\<close>).
\<close>

definition none_waits :: "32 word \<Rightarrow> nat \<Rightarrow> det_state \<Rightarrow> bool" where
  "none_waits x b s \<longleftrightarrow> (\<forall>t p r. queued s t (ep x) p r \<longrightarrow> unat (sender_badge p) \<noteq> b)"

fun desk_does :: "32 word plat_call \<Rightarrow> det_state \<Rightarrow> desk \<Rightarrow> desk \<Rightarrow> bool" where
  "desk_does (Plat_Ask_Server x b drain abort) s d d' \<longleftrightarrow> none_waits x b s \<and> dropped abort x b d d'"
| "desk_does _ s d d' \<longleftrightarrow> d' = d"

text \<open>
  The core gives no other calls to the kernel than those in \<open>grant_calls\<close> and those that change no slot, which \<open>proofs/calls/\<close>
  proves of the C code. Except while it asks a server, no other program runs.
\<close>

fun messages_run :: "32 word plat_call \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "messages_run (Plat_Ask_Server _ _ _ _) = UNIV"
| "messages_run _ = tool_step\<^sup>*"

definition served_does :: "32 word plat_call \<Rightarrow> (('d, 't) sel4_served \<times> ('d, 't) sel4_served) set" where
  "served_does c = {((k, d, t), (k', d', t')). (k, k') \<in> k_does sel4_memory c
     \<and> (fst (fst k), fst (fst k')) \<in> messages_run c \<and> desk_does c (snd (fst (fst (fst k)))) d d' \<and> t' = t}"

text \<open>
  Between two calls of the platform, a step belongs to a domain (\<open>domains_do\<close>), to a server, or to the monitor. The monitor's own changes no slot, no page and nothing that a server or a program has.
\<close>

definition others_do :: "(('d, 't) sel4_served \<times> ('d, 't) sel4_served) set" where
  "others_do = {((k, d, t), (k', d', t')). (k, k') \<in> k_quiet sel4_memory}"

definition domain_acts :: "32 word shown \<times> 32 word shown \<Rightarrow> (('d, 't) sel4_served \<times> ('d, 't) sel4_served) set" where
  "domain_acts c = {((k, d, t), (k', d', t')). (k, k') \<in> domains_do UNIV named said c \<and> d' = d}"

definition monitor_quiet :: "(('d, 't) sel4_served \<times> ('d, 't) sel4_served) set" where
  "monitor_quiet = {((k, d, t), (k', d', t')). (k, k') \<in> k_quiet sel4_memory \<and> d' = d \<and> t' = t
     \<and> (fst (fst k), fst (fst k')) \<in> quiet_step aag use mt \<inter> leaving {}}"

text \<open>
  A step of a server that does what \<open>act\<close> says. If it has handled a message with a badge, nobody waits with that badge any
  more, because each badge belongs to one domain, which has one thread. A server that receives a call and does not answer it yet puts it on its
  desk, and that is no act that the core sees.
\<close>

definition received :: "32 word \<Rightarrow> det_state \<Rightarrow> (nat \<times> string \<times> string) set" where
  "received x s = {(unat (sender_badge p), named d, said r) |t p r d. queued s t (ep x) p r \<and> waits_answer p
     \<and> pasObjectAbs aag t = pasObjectAbs aag (cnode d)}"

fun handled :: "32 word \<Rightarrow> 32 word server_act \<Rightarrow> det_state \<Rightarrow> (nat \<times> string \<times> string) set \<Rightarrow> bool" where
  "handled x (Takes b) s D \<longleftrightarrow> none_waits x b s \<and> (\<forall>m \<in> D. fst m \<noteq> b)"
| "handled x (Answers b) s D \<longleftrightarrow> none_waits x b s \<and> (\<forall>m \<in> D. fst m \<noteq> b)"
| "handled x Takes_All s D \<longleftrightarrow> (\<forall>t p r. queued s t (ep x) p r \<longrightarrow> waits_answer p)"
| "handled x Answers_All s D \<longleftrightarrow> (\<forall>t p r. \<not> queued s t (ep x) p r) \<and> D = {}"
| "handled x _ s D \<longleftrightarrow> True"

definition server_does :: "32 word \<Rightarrow> 32 word server_act \<Rightarrow> (('d, 't) sel4_served \<times> ('d, 't) sel4_served) set" where
  "server_does x act = {((((g, m), h), d, t), (((g', m'), h'), d', t')). m' = m \<and> h' = h \<and> (g, g') \<in> untrusted_step aag U
     \<and> (ct_running (snd (fst g)) \<longrightarrow> pasObjectAbs aag (cur_thread (snd (fst g))) \<in> servers)
     \<and> no_vcpu_active (arch_state (snd (fst g))) \<and> auth_ipc_buffers (snd (fst g')) = auth_ipc_buffers (snd (fst g))
     \<and> (\<forall>y \<in> objects. case act of Fills z c \<Rightarrow> if y = z then as_text (page_bytes (snd (fst g')) y) = c
            else page_bytes (snd (fst g')) y = page_bytes (snd (fst g)) y
          | _ \<Rightarrow> page_bytes (snd (fst g')) y = page_bytes (snd (fst g)) y)
     \<and> (\<forall>y. set (d' y) \<subseteq> set (d y) \<union> (if y = x then received x (snd (fst g)) else {}))
     \<and> handled x act (snd (fst g')) (set (d' x))}"

definition sel4_served :: "(('d, 't) sel4_served, 32 word, (32 word, 't) change, 't) kernel" where
  "sel4_served = \<lparr>k_does = served_does, k_acts = \<lambda>(s, t, s', t'). {(k, k'). snd (snd k') = t'} \<inter> (domain_acts (s, s')
      \<union> \<Union>{server_does x act |x act. x \<in> tools \<and> s' = server_effect x act s}), k_quiet = monitor_quiet,
    k_is_tool = k_is_tool sel4_memory, k_stopped = \<lambda>k. k_stopped sel4_memory (fst k), k_tools = \<lambda>k. k_tools sel4_memory (fst k),
    k_memory = \<lambda>k. k_memory sel4_memory (fst k), k_access = \<lambda>k. k_access sel4_memory (fst k), k_contents = \<lambda>k. k_contents sel4_memory (fst k),
    k_waiting = shows_waiting, k_told = \<lambda>k t. t = snd (snd k)\<rparr>"

section \<open>Asking a server leaves the pages alone\<close>

lemma serving_step_keeps:
  assumes step: "(g, g') \<in> serving_step aag U use mt servers (page ` fst ` shared)" and go: "may_go_on aag U g"
    and plan: "on_plan aag U use cn bits mt (snd (fst g))" and hid: "hidden (snd (fst g))"
  shows "hidden (snd (fst g')) \<and> (\<forall>x \<in> objects. page_bytes (snd (fst g')) x = page_bytes (snd (fst g)) x)"
  using step unfolding serving_step_def
proof
  assume "(g, g') \<in> {(g, g') \<in> quiet_step aag use mt. fst (snd g) \<noteq> KernelMode \<longrightarrow> same_pages (page ` fst ` shared) g g'}"
  then have "(g, g') \<in> leaving {}" using quiet_step_planned
    unfolding leaving_def same_pages_def objects_def page_bytes_def by (auto simp: fun_eq_iff)
  from leaving_step[OF this go plan hid] show ?thesis by simp
next
  assume "(g, g') \<in> server_step aag U servers (page ` fst ` shared)"
  then have s: "(g, g') \<in> untrusted_step aag U" "same_pages (page ` fst ` shared) g g'"
      "auth_ipc_buffers (snd (fst g')) = auth_ipc_buffers (snd (fst g))" unfolding server_step_def by auto
  have "pasObjectAbs aag mt \<notin> U" using plan unfolding on_plan_def by blast
  from others_keep_mappings[OF s(1) go this] have "own_mappings aag (pasObjectAbs aag mt) (snd (fst g'))" if "objects \<noteq> {}"
    using hid that unfolding hidden_def by blast
  then show ?thesis using hid s(2,3) unfolding hidden_def same_pages_def objects_def page_bytes_def by (auto simp: fun_eq_iff)
qed

lemma serving_run_keeps:
  assumes "(g, g') \<in> (serving_step aag U use mt servers (page ` fst ` shared))\<^sup>*" "may_go_on aag U g"
    "on_plan aag U use cn bits mt (snd (fst g))" "hidden (snd (fst g))"
  shows "may_go_on aag U g' \<and> on_plan aag U use cn bits mt (snd (fst g')) \<and> hidden (snd (fst g'))
    \<and> (\<forall>x \<in> objects. page_bytes (snd (fst g')) x = page_bytes (snd (fst g)) x)"
  using assms(1)
proof (induction rule: rtrancl_induct)
  case (step h h')
  have p: "(h, h') \<in> (untrusted_step aag U \<union> planned_step aag use mt)\<^sup>*"
    using step.hyps(2) serving_other[of aag U use mt servers "page ` fst ` shared"] quiet_step_planned by blast
  have IH: "may_go_on aag U h" "on_plan aag U use cn bits mt (snd (fst h))" "hidden (snd (fst h))" using step.IH by blast+
  show ?case using planned_run_keeps_plan[OF p IH(1,2) mem.some] serving_step_keeps[OF step.hyps(2) IH] step.IH by simp
qed (use assms(2-4) in simp)

theorem asked_server_keeps_contents: "asking_keeps_contents"
  unfolding asking_keeps_contents_def
proof (intro allI impI, elim conjE)
  fix x b drain abort k k' C
  assume does: "(k, k') \<in> memory_does (Plat_Ask_Server x b drain abort)" and here: "shows_contents k C"
    and plan: "may_go_on aag U (fst (fst k))" "on_plan aag U use cn bits mt (snd (fst (fst (fst k))))"
  obtain g middle held g' middle' held' where k: "k = ((g, middle), held)" "k' = ((g', middle'), held')" by (metis surj_pair)
  have run: "(g, g') \<in> (serving_step aag U use mt servers (page ` fst ` shared))\<^sup>*" using does unfolding k memory_does_def by simp
  show "shows_contents k' C"
    using serving_run_keeps[OF run] plan here unfolding k shows_contents_def by simp
qed

section \<open>The conditions carry over\<close>

lemma served_parts:
  "stops_part sel4_served k s t = stops_part sel4_memory (fst k) s ()" "tools_part sel4_served k s t = tools_part sel4_memory (fst k) s ()"
  "Agentic_Kernel_View.memory_part sel4_served k s t = Agentic_Kernel_View.memory_part sel4_memory (fst k) s ()"
  "contents_part sel4_served k s t = contents_part sel4_memory (fst k) s ()"
  "messages_part sel4_served k s t = shows_waiting k (s_queue s) (s_inflight s)" "told_part sel4_served k s t = (t = snd (snd k))"
  unfolding stops_part_def tools_part_def Agentic_Kernel_View.memory_part_def contents_part_def messages_part_def told_part_def sel4_served_def by simp_all

lemma served_below: "kernel_shows sel4_served k s t \<Longrightarrow> kernel_shows sel4_memory (fst k) s ()"
proof -
  have "messages_part sel4_memory (fst k) s ()" "told_part sel4_memory (fst k) s ()"
    unfolding messages_part_def told_part_def sel4_memory_def by simp_all
  then show "kernel_shows sel4_served k s t \<Longrightarrow> kernel_shows sel4_memory (fst k) s ()" unfolding kernel_shows_def served_parts by blast
qed

lemma acts_by_others:
  "server_does x act \<subseteq> others_do" "domain_acts c \<subseteq> others_do" "monitor_quiet \<subseteq> others_do"
proof -
  have q: "((((g, m), h), d, t), (((g', m), h), d', t')) \<in> others_do" if "(g, g') \<in> untrusted_step aag U" for g g' m h d t d' t'
  proof -
    have "(g, g') \<in> rest_step\<^sup>*" "(g, g') \<in> still" using that unfolding rest_step_def no_resume_def by blast+
    then show ?thesis unfolding others_do_def sel4_memory_def quiet_def sel4_def by simp
  qed
  show "server_does x act \<subseteq> others_do" unfolding server_does_def by (clarsimp simp only: split_paired_all) (rule q)
  show "domain_acts c \<subseteq> others_do" unfolding domain_acts_def domains_do_def small_steps_def domain_steps_def by (cases c) (auto intro: q)
  show "monitor_quiet \<subseteq> others_do" unfolding monitor_quiet_def others_do_def by blast
qed

lemma served_after:
  assumes "after_calls sel4_memory part" "\<And>k s t. part' k s t = part (fst k) s ()"
  shows "after_calls sel4_served part'"
  unfolding after_calls_def assms(2)
proof (intro allI impI, elim conjE)
  fix c k k' s t assume a: "kernel_shows sel4_served k s t" "(k, k') \<in> k_does sel4_served c"
  from a(2) have "(fst k, fst k') \<in> k_does sel4_memory c" unfolding sel4_served_def served_does_def by auto
  then show "part (fst k') (plat_effect c s) ()" using assms(1) served_below[OF a(1)] unfolding after_calls_def by blast
qed

lemma served_between:
  assumes "between_calls sel4_memory part" "\<And>k s t. part' k s t = part (fst k) s ()"
  shows "between_calls sel4_served part'"
  unfolding between_calls_def assms(2)
proof (intro allI impI, elim conjE)
  fix k k' s t assume a: "kernel_shows sel4_served k s t" "(k, k') \<in> k_quiet sel4_served \<or> (\<exists>e. (k, k') \<in> k_acts sel4_served e)"
  from a(2) have "(k, k') \<in> others_do" unfolding sel4_served_def
    by (auto split: prod.splits dest: subsetD[OF acts_by_others(1)] subsetD[OF acts_by_others(2)] subsetD[OF acts_by_others(3)])
  then have "(fst k, fst k') \<in> k_quiet sel4_memory" unfolding others_do_def by auto
  then show "part (fst k') s ()" using assms(1) served_below[OF a(1)] unfolding between_calls_def by blast
qed

theorem served_stops_follow: "stops_follow sel4_served"
  using sel4_memory_stops_follow served_after[where part = "stops_part sel4_memory" and part' = "stops_part sel4_served", OF _ served_parts(1)] served_between[where part = "stops_part sel4_memory" and part' = "stops_part sel4_served", OF _ served_parts(1)] unfolding stops_follow_def by blast

theorem served_tools_follow: "tools_follow sel4_served"
  using sel4_memory_tools_follow served_after[where part = "tools_part sel4_memory" and part' = "tools_part sel4_served", OF _ served_parts(2)] served_between[where part = "tools_part sel4_memory" and part' = "tools_part sel4_served", OF _ served_parts(2)] unfolding tools_follow_def by blast

theorem served_memory_follows: "memory_follows sel4_served"
  using sel4_memory_follows served_after[where part = "Agentic_Kernel_View.memory_part sel4_memory" and part' = "Agentic_Kernel_View.memory_part sel4_served", OF _ served_parts(3)] served_between[where part = "Agentic_Kernel_View.memory_part sel4_memory" and part' = "Agentic_Kernel_View.memory_part sel4_served", OF _ served_parts(3)] unfolding memory_follows_def by blast

theorem served_contents_follow: "contents_follow sel4_served"
  using sel4_contents_follow[OF asked_server_keeps_contents] served_after[where part = "contents_part sel4_memory" and part' = "contents_part sel4_served", OF _ served_parts(4)] unfolding contents_follow_def by blast

section \<open>The messages after each call\<close>

definition messages_ok :: "det_state \<Rightarrow> (32 word \<Rightarrow> waiting) \<Rightarrow> (32 word \<Rightarrow> waiting) \<Rightarrow> bool" where
  "messages_ok s q f \<longleftrightarrow> messages_shown named said s q f \<and> only_by_grant s \<and> others_cannot_send s"

lemma fewer_queued:
  assumes "messages_shown named said s q f" "\<And>x e p r. queued s' x e p r \<Longrightarrow> queued s x e p r"
  shows "messages_shown named said s' q f"
  using assms unfolding messages_shown_def by blast

lemma ok_ready:
  assumes "in_place g middle caps" "messages_ok (snd (fst g)) q f" shows "ready g"
  using here_plan(1,2,4)[OF assms(1)] assms(2) unfolding ready_def messages_ok_def by simp

text \<open>The monitor's own steps add no message, and leave the rights to send as the plan says.\<close>

lemma monitor_messages:
  assumes run: "(g, g') \<in> tool_step\<^sup>*" and here: "in_place g middle caps" and ok: "messages_ok (snd (fst g)) q f"
  shows "messages_ok (snd (fst g')) q f"
  using tool_run_messages[OF run ok_ready[OF here ok]] ok unfolding ready_def messages_ok_def by blast

text \<open>Nor do the steps of the servers while they clean up, because a server has no right to send to a tool.\<close>

lemma server_step_messages:
  assumes step: "(g, g') \<in> untrusted_step aag U" and vcpu: "no_vcpu_active (arch_state (snd (fst g)))"
    and srv: "ct_running (snd (fst g)) \<Longrightarrow> pasObjectAbs aag (cur_thread (snd (fst g))) \<in> servers" and here: "in_place g middle caps"
    and only: "\<forall>k obj r b. caps k = Some (obj, r, b) \<longrightarrow> obj \<in> tools" and shown: "messages_ok (snd (fst g)) q f"
  shows "messages_ok (snd (fst g')) q f"
proof -
  note m = shown[unfolded messages_ok_def]
  note after = domain_step_shown[OF step here vcpu own_endpoints only conjunct1[OF m] conjunct1[OF conjunct2[OF m]] conjunct2[OF conjunct2[OF m]]]
  have "\<not> (ct_running (snd (fst g)) \<and> pasObjectAbs aag (cur_thread (snd (fst g))) = pasObjectAbs aag (cnode d))" for d
    using srv no_grants by auto
  then have "messages_shown named said (snd (fst g')) q f" using after(1) by blast
  then show ?thesis using after(3,4) unfolding messages_ok_def by blast
qed

lemma received_known:
  assumes ok: "messages_ok s q f" and x: "x \<in> tools" and wait: "queued s t (ep x) p r" "waits_answer p"
    and d: "pasObjectAbs aag t = pasObjectAbs aag (cnode d)"
  shows "(unat (sender_badge p), named d, said r) \<in> set (f x)"
proof -
  obtain e where "pasObjectAbs aag t = pasObjectAbs aag (cnode e)" "(unat (sender_badge p), named e, said r) \<in> set (f x)"
    using ok x wait unfolding messages_ok_def messages_shown_def by blast
  then show ?thesis using own_names[of d e] d by simp
qed

lemma serving_step_messages:
  assumes step: "(g, g') \<in> serving_step aag U use mt servers P" and here: "in_place g middle caps"
    and only: "\<forall>k obj r b. caps k = Some (obj, r, b) \<longrightarrow> obj \<in> tools" and shown: "messages_ok (snd (fst g)) q f"
  shows "in_place g' middle caps \<and> messages_ok (snd (fst g')) q f"
proof
  show "in_place g' middle caps" using others_in_place[OF _ here] step serving_other by blast
  show "messages_ok (snd (fst g')) q f"
    using step unfolding serving_step_def
  proof
    assume "(g, g') \<in> {(g, g') \<in> quiet_step aag use mt. fst (snd g) \<noteq> KernelMode \<longrightarrow> same_pages P g g'}"
    then have "(g, g') \<in> tool_step\<^sup>*" using tool_steps(1) by blast
    from monitor_messages[OF this here shown] show ?thesis .
  next
    assume "(g, g') \<in> server_step aag U servers P"
    then have s: "(g, g') \<in> untrusted_step aag U" "no_vcpu_active (arch_state (snd (fst g)))"
        "ct_running (snd (fst g)) \<Longrightarrow> pasObjectAbs aag (cur_thread (snd (fst g))) \<in> servers" unfolding server_step_def by auto
    show ?thesis by (rule server_step_messages[OF s(1,2) s(3) here only shown])
  qed
qed

lemma serving_messages:
  assumes "(g, g') \<in> (serving_step aag U use mt servers P)\<^sup>*" "in_place g middle caps"
    and only: "\<forall>k obj r b. caps k = Some (obj, r, b) \<longrightarrow> obj \<in> tools" and "messages_ok (snd (fst g)) q f"
  shows "in_place g' middle caps \<and> messages_ok (snd (fst g')) q f"
  using assms(1)
  by (induction rule: rtrancl_induct) (use assms(2,4) serving_step_messages[OF _ _ only] in blast)+

lemma without_none:
  assumes "messages_shown named said s q f" "none_waits x b s"
  shows "messages_shown named said s (q(x := without_badge b (q x))) (f(x := without_badge b (f x)))"
  unfolding messages_shown_def
proof (intro allI impI, elim conjE)
  fix t obj p r assume a: "obj \<in> tools" "queued s t (ep obj) p r"
  then obtain d where d: "pasObjectAbs aag t = pasObjectAbs aag (cnode d)" "(unat (sender_badge p), named d, said r) \<in> set (f obj)
      \<or> \<not> waits_answer p \<and> (unat (sender_badge p), named d, said r) \<in> set (q obj)"
    using assms(1) unfolding messages_shown_def by blast
  have "obj = x \<Longrightarrow> unat (sender_badge p) \<noteq> b" using assms(2) a(2) unfolding none_waits_def by blast
  then show "\<exists>d. pasObjectAbs aag t = pasObjectAbs aag (cnode d) \<and> ((unat (sender_badge p), named d, said r) \<in> set ((f(x := without_badge b (f x))) obj)
      \<or> \<not> waits_answer p \<and> (unat (sender_badge p), named d, said r) \<in> set ((q(x := without_badge b (q x))) obj))"
    using d by (intro exI[of _ d]) (auto simp: without_badge_def)
qed

lemma more_shown:
  assumes "messages_shown named said s q f" "\<And>x. set (q x) \<subseteq> set (q' x)" "\<And>x. set (f x) \<subseteq> set (f' x)"
  shows "messages_shown named said s q' f'"
  using assms unfolding messages_shown_def by blast

text \<open>
  The fifth condition: after each call of the platform, all messages that wait in the kernel or at a server are ones that
  the core knows of, and no program was told anything.
\<close>

theorem served_messages_follow: "messages_follow sel4_served"
  unfolding messages_follow_def after_calls_def served_parts
proof (intro conjI allI impI; elim conjE)
  fix c k k' s t assume a: "kernel_shows sel4_served k s t" "(k, k') \<in> k_does sel4_served c"
  obtain g middle held taken told where k: "k = (((g, middle), held), taken, told)" by (metis surj_pair)
  obtain g' middle' held' taken' told' where k': "k' = (((g', middle'), held'), taken', told')" by (metis surj_pair)
  have does: "(((g, middle), held), ((g', middle'), held')) \<in> memory_does c"
      "desk_does c (snd (fst g)) taken taken'" "told' = told"
    using a(2) unfolding sel4_served_def served_does_def sel4_memory_def k k' by auto
  have parts: "messages_part sel4_served k s t" "told_part sel4_served k s t" using a(1) unfolding kernel_shows_def by blast+
  show "t = snd (snd k')" using parts(2) does(3) unfolding served_parts k k' by simp
  have ok: "messages_ok (snd (fst g)) (s_queue s) (s_inflight s)"
    and desk: "\<And>x. set (taken x) \<subseteq> set (s_inflight s x)"
    using parts(1) unfolding served_parts k shows_waiting_def messages_ok_def by simp_all
  have low: "kernel_shows sel4_memory ((g, middle), held) s ()" using served_below[OF a(1)] by (simp add: k)
  have here: "in_place g middle (caps_in (tool_grants s))" by (rule shown_here(3)[OF shown_below[OF low]])
  have only: "\<forall>k obj r b. caps_in (tool_grants s) k = Some (obj, r, b) \<longrightarrow> obj \<in> tools"
    by (auto simp: caps_in_def grants_of_def split: option.splits if_splits)
  have fin: "shows_waiting k' q f" if "messages_ok (snd (fst g')) q f" "\<And>x. set (taken' x) \<subseteq> set (f x)" for q f
    using that unfolding k' shows_waiting_def messages_ok_def by simp
  have run: "(g, g') \<in> messages_run c" using a(2) unfolding sel4_served_def served_does_def k k' by simp
  have rest: "shows_waiting k' (s_queue (plat_effect c s)) (s_inflight (plat_effect c s))"
    if "messages_run c = tool_step\<^sup>*" "taken' = taken" "s_queue (plat_effect c s) = s_queue s" "s_inflight (plat_effect c s) = s_inflight s"
    unfolding that(3,4) using fin[OF monitor_messages[OF run[unfolded that(1)] here ok]] desk that(2) by blast
  show "shows_waiting k' (s_queue (plat_effect c s)) (s_inflight (plat_effect c s))"
  proof (cases c)
    case (Plat_Ask_Server x b drain abort)
    let ?q = "s_queue (plat_effect c s)" and ?f = "s_inflight (plat_effect c s)"
    have srv: "(g, g') \<in> (serving_step aag U use mt servers (page ` fst ` shared))\<^sup>*"
      using does(1) unfolding Plat_Ask_Server memory_does_def by simp
    have d: "none_waits x b (snd (fst g))" "dropped abort x b taken taken'"
      using does(2) unfolding Plat_Ask_Server by simp_all
    have "messages_shown named said (snd (fst g)) ?q ?f"
      by (rule more_shown[OF without_none[OF conjunct1[OF ok[unfolded messages_ok_def]] d(1)]]) (auto simp: Plat_Ask_Server without_badge_def)
    then have "messages_ok (snd (fst g)) ?q ?f" using ok unfolding messages_ok_def by blast
    from serving_messages[OF srv here only this] have "messages_ok (snd (fst g')) ?q ?f" by blast
    moreover have "set (taken' y) \<subseteq> set (?f y)" for y
      using d(2) desk[of y] unfolding dropped_def Plat_Ask_Server by (auto simp: without_badge_def split: if_splits)
    ultimately show ?thesis by (rule fin)
  qed (rule rest; use does(2) in \<open>simp add: set_grant_def set_rights_def set_access_def\<close>)+
qed

section \<open>The monitor's own steps between two calls\<close>

text \<open>
  This is the part of \<open>programs_follow\<close> that says what no program does. The other parts are about the steps of domains and
  servers.
\<close>

theorem monitor_between_calls:
  assumes shown: "kernel_shows sel4_served k s t" and step: "(k, k') \<in> k_quiet sel4_served"
  shows "kernel_shows sel4_served k' s t"
proof -
  obtain g middle held taken told where k: "k = (((g, middle), held), taken, told)" by (metis surj_pair)
  obtain g' middle' held' taken' told' where k': "k' = (((g', middle'), held'), taken', told')" by (metis surj_pair)
  have does: "(g, g') \<in> quiet_step aag use mt" "(g, g') \<in> leaving {}" "taken' = taken" "told' = told"
    using step unfolding sel4_served_def monitor_quiet_def k k' by auto
  have parts: "stops_part sel4_served k s t" "tools_part sel4_served k s t" "Agentic_Kernel_View.memory_part sel4_served k s t"
      "contents_part sel4_served k s t" "messages_part sel4_served k s t" "told_part sel4_served k s t"
    using shown unfolding kernel_shows_def by blast+
  have low: "kernel_shows sel4_memory ((g, middle), held) s ()" using served_below[OF shown] by (simp add: k)
  have here: "in_place g middle (caps_in (tool_grants s))" by (rule shown_here(3)[OF shown_below[OF low]])
  have "shows_contents ((g, middle), held) (s_contents s)" using parts(4) unfolding contents_part_def sel4_served_def sel4_memory_def k by simp
  then have hid: "hidden (snd (fst g))" and C: "\<forall>x \<in> objects. s_contents s x = as_text (page_bytes (snd (fst g)) x)"
    unfolding shows_contents_def by simp_all
  have "contents_part sel4_served k' s t"
    using leaving_step[OF does(2) here_plan(1,2)[OF here] hid] C unfolding contents_part_def sel4_served_def sel4_memory_def shows_contents_def k' by simp
  moreover have "messages_part sel4_served k' s t"
  proof -
    have ok: "messages_ok (snd (fst g)) (s_queue s) (s_inflight s)" "\<And>x. set (taken x) \<subseteq> set (s_inflight s x)"
      using parts(5) unfolding served_parts k shows_waiting_def messages_ok_def by simp_all
    have "(g, g') \<in> tool_step\<^sup>*" using does(1) tool_steps(1) by blast
    from monitor_messages[OF this here ok(1)] ok(2) show ?thesis
      unfolding served_parts k' shows_waiting_def messages_ok_def by (simp add: does(3))
  qed
  moreover have "told_part sel4_served k' s t" using parts(6) unfolding served_parts k k' by (simp add: does(4))
  moreover have between: "part k' s t" if "between_calls sel4_served part" for part
    using that shown step unfolding between_calls_def by blast
  then have "stops_part sel4_served k' s t" "tools_part sel4_served k' s t" "Agentic_Kernel_View.memory_part sel4_served k' s t"
    using between[OF conjunct2[OF served_stops_follow[unfolded stops_follow_def]]] between[OF conjunct2[OF served_tools_follow[unfolded tools_follow_def]]]
      between[OF conjunct2[OF served_memory_follows[unfolded memory_follows_def]]] by blast+
  ultimately show ?thesis unfolding kernel_shows_def by blast
qed

section \<open>A step of a server\<close>

text \<open>
  The part of \<open>programs_follow\<close> about servers. After a step in which a server does \<open>act\<close>, the kernel shows what
  \<open>server_effect\<close> says.
\<close>

theorem server_step_follows:
  assumes shown: "kernel_shows sel4_served k s t" and step: "(k, k') \<in> server_does x act" and x: "x \<in> tools"
  shows "contents_part sel4_served k' (server_effect x act s) t'" "messages_part sel4_served k' (server_effect x act s) t'"
proof -
  obtain g middle held taken told where k: "k = (((g, middle), held), taken, told)" by (metis surj_pair)
  obtain g' middle' held' taken' told' where k': "k' = (((g', middle'), held'), taken', told')" by (metis surj_pair)
  let ?s = "snd (fst g)" and ?s' = "snd (fst g')"
  have st: "(g, g') \<in> untrusted_step aag U" "ct_running ?s \<Longrightarrow> pasObjectAbs aag (cur_thread ?s) \<in> servers"
      "no_vcpu_active (arch_state ?s)" "auth_ipc_buffers ?s' = auth_ipc_buffers ?s"
    and pages: "\<And>y. y \<in> objects \<Longrightarrow> case act of Fills z c \<Rightarrow> if y = z then as_text (page_bytes ?s' y) = c
            else page_bytes ?s' y = page_bytes ?s y | _ \<Rightarrow> page_bytes ?s' y = page_bytes ?s y"
    and desk: "\<And>y. set (taken' y) \<subseteq> set (taken y) \<union> (if y = x then received x ?s else {})"
    and did: "handled x act ?s' (set (taken' x))"
    using step unfolding server_does_def k k' by auto
  have parts: "contents_part sel4_served k s t" "messages_part sel4_served k s t" using shown unfolding kernel_shows_def by blast+
  have low: "kernel_shows sel4_memory ((g, middle), held) s ()" using served_below[OF shown] by (simp add: k)
  have here: "in_place g middle (caps_in (tool_grants s))" by (rule shown_here(3)[OF shown_below[OF low]])
  have only: "\<forall>k obj r b. caps_in (tool_grants s) k = Some (obj, r, b) \<longrightarrow> obj \<in> tools"
    by (auto simp: caps_in_def grants_of_def split: option.splits if_splits)
  have "shows_contents ((g, middle), held) (s_contents s)" using parts(1) unfolding contents_part_def sel4_served_def sel4_memory_def k by simp
  then have hid: "hidden ?s" and C: "\<And>y. y \<in> objects \<Longrightarrow> s_contents s y = as_text (page_bytes ?s y)"
    unfolding shows_contents_def by simp_all
  have mt: "pasObjectAbs aag mt \<notin> U" using here_plan(2)[OF here] unfolding on_plan_def by blast
  have "own_mappings aag (pasObjectAbs aag mt) ?s'" if "objects \<noteq> {}"
    using others_keep_mappings[OF st(1) here_plan(1)[OF here] mt] hid that unfolding hidden_def by blast
  then have hid': "hidden ?s'" using hid st(4) unfolding hidden_def by auto
  have "s_contents (server_effect x act s) y = as_text (page_bytes ?s' y)" if "y \<in> objects" for y
    using pages[OF that] C[OF that] by (cases act) (auto split: if_splits)
  then show "contents_part sel4_served k' (server_effect x act s) t'"
    using hid' unfolding contents_part_def sel4_served_def sel4_memory_def shows_contents_def k' by simp
  have ok: "messages_ok ?s (s_queue s) (s_inflight s)" and known: "\<And>y. set (taken y) \<subseteq> set (s_inflight s y)"
    using parts(2) unfolding served_parts k shows_waiting_def messages_ok_def by simp_all
  have ok': "messages_ok ?s' (s_queue s) (s_inflight s)"
    using server_step_messages[OF st(1,3) st(2) here only ok] by blast
  let ?q = "s_queue (server_effect x act s)" and ?f = "s_inflight (server_effect x act s)"
  have "received x ?s \<subseteq> set (s_inflight s x)"
  proof
    fix m assume "m \<in> received x ?s"
    then obtain u p r d where m: "m = (unat (sender_badge p), named d, said r)" "queued ?s u (ep x) p r" "waits_answer p"
        "pasObjectAbs aag u = pasObjectAbs aag (cnode d)" unfolding received_def by blast
    show "m \<in> set (s_inflight s x)" using received_known[OF ok x m(2,3,4)] m(1) by simp
  qed
  then have desk': "set (taken' y) \<subseteq> set (s_inflight s y)" for y using desk[of y] known[of y] by (auto split: if_splits)
  have "set (taken' y) \<subseteq> set (?f y)" for y
    using desk'[of y] did by (cases act) (auto intro: others_stay)
  moreover have "messages_shown named said ?s' ?q ?f"
    unfolding messages_shown_def
  proof (intro allI impI, elim conjE)
    fix u obj p r assume a: "obj \<in> tools" "queued ?s' u (ep obj) p r"
    then obtain d where d: "pasObjectAbs aag u = pasObjectAbs aag (cnode d)" "(unat (sender_badge p), named d, said r) \<in> set (s_inflight s obj)
        \<or> \<not> waits_answer p \<and> (unat (sender_badge p), named d, said r) \<in> set (s_queue s obj)"
      using ok' unfolding messages_ok_def messages_shown_def by blast
    have "(unat (sender_badge p), named d, said r) \<in> set (?f obj) \<or> \<not> waits_answer p \<and> (unat (sender_badge p), named d, said r) \<in> set (?q obj)"
    proof (cases "obj = x")
      case False
      then show ?thesis using d(2) by (cases act) auto
    next
      case True
      have stay: "(unat (sender_badge p), named d, said r) \<in> set (without_first b w)"
        if "(unat (sender_badge p), named d, said r) \<in> set w" "unat (sender_badge p) \<noteq> b" for b w
        using others_stay[OF that(1)] that(2) by simp
      show ?thesis
      proof (cases act)
        case (Takes b)
        then have "unat (sender_badge p) \<noteq> b" using did a(2) unfolding True by (auto simp: none_waits_def)
        then show ?thesis using d(2) stay unfolding True Takes by auto
      next
        case (Answers b)
        then have "unat (sender_badge p) \<noteq> b" using did a(2) unfolding True by (auto simp: none_waits_def)
        then show ?thesis using d(2) stay unfolding True Answers by auto
      qed (use d(2) did a(2) in \<open>auto simp: True\<close>)
    qed
    then show "\<exists>d. pasObjectAbs aag u = pasObjectAbs aag (cnode d) \<and> ((unat (sender_badge p), named d, said r) \<in> set (?f obj)
        \<or> \<not> waits_answer p \<and> (unat (sender_badge p), named d, said r) \<in> set (?q obj))" using d(1) by blast
  qed
  ultimately show "messages_part sel4_served k' (server_effect x act s) t'"
    using ok' unfolding served_parts k' shows_waiting_def messages_ok_def by simp
qed

text \<open>
  Every step of a server that writes to at most one shared page does some act, so \<open>server_does\<close> leaves out none of them. The server may put
  a call that it has received on its desk, and drop what it had there.
\<close>

theorem server_step_covered:
  assumes "(g, g') \<in> untrusted_step aag U" "ct_running (snd (fst g)) \<longrightarrow> pasObjectAbs aag (cur_thread (snd (fst g))) \<in> servers"
    and "no_vcpu_active (arch_state (snd (fst g)))" "auth_ipc_buffers (snd (fst g')) = auth_ipc_buffers (snd (fst g))"
    and one: "\<forall>y \<in> objects - {z}. page_bytes (snd (fst g')) y = page_bytes (snd (fst g)) y"
    and "\<forall>y. set (d' y) \<subseteq> set (d y) \<union> (if y = x then received x (snd (fst g)) else {})"
  shows "((((g, m), h), d, t), (((g', m), h), d', t')) \<in> server_does x (Fills z (as_text (page_bytes (snd (fst g')) z)))"
  using assms unfolding server_does_def by simp

text \<open>
  The program of a server can write to several shared pages in one step too. \<open>server_writes x own\<close> are the steps of the server of the tool \<open>x\<close>
  that write only to shared pages of objects in \<open>own\<close>. Each is a run of steps that write to one of these pages, or to none. A request of a server to the
  kernel cannot be split like this, so that it changes at most one shared page is assumed.
\<close>

definition server_writes :: "32 word \<Rightarrow> (32 word \<Rightarrow> bool) \<Rightarrow> (('d, 't) sel4_served \<times> ('d, 't) sel4_served) set" where
  "server_writes x own = {((((g, m), h), d, t), (((g', m'), h'), d', t')). m' = m \<and> h' = h \<and> (g, g') \<in> untrusted_step aag U
     \<and> (ct_running (snd (fst g)) \<longrightarrow> pasObjectAbs aag (cur_thread (snd (fst g))) \<in> servers)
     \<and> no_vcpu_active (arch_state (snd (fst g))) \<and> auth_ipc_buffers (snd (fst g')) = auth_ipc_buffers (snd (fst g))
     \<and> (\<forall>y \<in> objects. page_bytes (snd (fst g')) y \<noteq> page_bytes (snd (fst g)) y \<longrightarrow> own y)
     \<and> (fst (snd g) = KernelMode \<longrightarrow> one_page g g')
     \<and> (\<forall>y. set (d' y) \<subseteq> set (d y) \<union> (if y = x then received x (snd (fst g)) else {}))}"

definition server_fills :: "32 word \<Rightarrow> (32 word \<Rightarrow> bool) \<Rightarrow> (('d, 't) sel4_served \<times> ('d, 't) sel4_served) set" where
  "server_fills x own = server_does x Rests \<union> \<Union>{server_does x (Fills z c) |z c. z \<in> objects \<and> own z}"

lemma one_page_fills:
  assumes "(g, g') \<in> untrusted_step aag U" "ct_running (snd (fst g)) \<longrightarrow> pasObjectAbs aag (cur_thread (snd (fst g))) \<in> servers"
    and "no_vcpu_active (arch_state (snd (fst g)))" "auth_ipc_buffers (snd (fst g')) = auth_ipc_buffers (snd (fst g))"
    and one: "one_page g g'" and own: "\<forall>y \<in> objects. page_bytes (snd (fst g')) y \<noteq> page_bytes (snd (fst g)) y \<longrightarrow> own y"
    and "\<forall>y. set (d' y) \<subseteq> set (d y) \<union> (if y = x then received x (snd (fst g)) else {})"
  shows "((((g, m), h), d, t), (((g', m), h), d', t')) \<in> server_fills x own"
proof (cases "\<forall>y \<in> objects. page_bytes (snd (fst g')) y = page_bytes (snd (fst g)) y")
  case True
  then have "((((g, m), h), d, t), (((g', m), h), d', t')) \<in> server_does x Rests"
    unfolding server_does_def using assms(1-4,7) by (simp only: mem_Collect_eq prod.case server_act.case handled.simps) blast
  then show ?thesis unfolding server_fills_def by (rule UnI1)
next
  case False
  then obtain z where z: "z \<in> objects" "page_bytes (snd (fst g')) z \<noteq> page_bytes (snd (fst g)) z" by blast
  then have "\<forall>y \<in> objects - {z}. page_bytes (snd (fst g')) y = page_bytes (snd (fst g)) y" using one unfolding one_page_def by (metis DiffD1 DiffD2 singletonI)
  note fills = server_step_covered[OF assms(1-4) this assms(7), of m h t t']
  have "own z" using z own by blast
  then have "server_does x (Fills z c) \<in> {server_does x (Fills z c) |z c. z \<in> objects \<and> own z}" for c using z(1) by blast
  then show ?thesis unfolding server_fills_def by (intro UnI2 UnionI[OF _ fills])
qed

theorem server_step_in_pieces:
  assumes step: "((((g, m), h), d, t), (((g', m'), h'), d', t')) \<in> server_writes x own" and here: "pages_in_place g access"
  shows "((((g, m), h), d, t), (((g', m'), h'), d', t')) \<in> (server_fills x own)\<^sup>+"
proof -
  have same: "m' = m" "h' = h" and s: "(g, g') \<in> untrusted_step aag U"
      "ct_running (snd (fst g)) \<longrightarrow> pasObjectAbs aag (cur_thread (snd (fst g))) \<in> servers"
      "no_vcpu_active (arch_state (snd (fst g)))" "auth_ipc_buffers (snd (fst g')) = auth_ipc_buffers (snd (fst g))"
    and own: "\<forall>y \<in> objects. page_bytes (snd (fst g')) y \<noteq> page_bytes (snd (fst g)) y \<longrightarrow> own y"
    and kernel: "fst (snd g) = KernelMode \<longrightarrow> one_page g g'"
    and desk: "\<forall>y. set (d' y) \<subseteq> set (d y) \<union> (if y = x then received x (snd (fst g)) else {})"
    using step unfolding server_writes_def by auto
  show ?thesis
  proof (cases "one_page g g'")
    case True
    show ?thesis unfolding same by (rule r_into_trancl, rule one_page_fills[OF s True own desk])
  next
    case False
    obtain tc st k e where g: "g = ((tc, st), k, e)" by (metis prod.exhaust)
    obtain tc' st' k' e' where g': "g' = ((tc', st'), k', e')" by (metis prod.exhaust)
    have go: "may_go_on aag U ((tc, st), k, e)" and ok: "placed st access" "invs st" using here unfolding pages_in_place_def g by (simp_all add: may_run_def)
    have k: "k \<noteq> KernelMode" using kernel False unfolding g by auto
    have idle: "one_page g g'" if "(r, st') \<in> fst (check_active_irq st)" for r
      using use_valid[OF that irq_check_still, of "underlying_memory (machine_state st)"]
      unfolding one_page_def g g' page_bytes_def by (simp add: Agentic_Domains.still_def)
    then have run: "ct_running st" using outside_kernel[OF s(1)[unfolded g g'] k go] False by blast
    then have mode: "k = UserMode" "e = None" using go k by (cases k; auto simp: ct_in_state_def pred_tcb_at_def obj_at_def)+
    let ?ps = "\<lambda>x. range (\<lambda>i :: 12 word. page x + ucast i)" and ?I = "{y \<in> objects. page_bytes st' y \<noteq> page_bytes st y}"
    let ?at = "\<lambda>g. (((g, m), h), d, t)"
    have apart: "page y + ucast i \<notin> ?ps x" if "y \<in> objects" "x \<in> objects" "y \<noteq> x" for x y and i :: "12 word"
      using pages_apart[OF ok that(1,2)] that(3) by blast
    have piece: "(?at a, (((b, m), h), d'', t'')) \<in> server_fills x own" if "(a, b) \<in> untrusted_step aag U" "only_machine (snd (fst a)) (snd (fst b))"
      "cur_thread (snd (fst a)) = cur_thread st" "arch_state (snd (fst a)) = arch_state st" "one_page a b"
      "\<forall>y \<in> objects. page_bytes (snd (fst b)) y \<noteq> page_bytes (snd (fst a)) y \<longrightarrow> own y"
      "\<forall>y. set (d'' y) \<subseteq> set (d y) \<union> (if y = x then received x (snd (fst a)) else {})" for a b d'' t''
    proof (rule one_page_fills[OF that(1) _ _ _ that(5,6,7)])
      show "ct_running (snd (fst a)) \<longrightarrow> pasObjectAbs aag (cur_thread (snd (fst a))) \<in> servers" using s(2) run that(3) unfolding g by simp
      show "no_vcpu_active (arch_state (snd (fst a)))" using s(3) that(4) unfolding g by simp
      have "kheap (snd (fst b)) = kheap (snd (fst a))" using that(2) unfolding only_machine_def by auto
      then show "auth_ipc_buffers (snd (fst b)) = auth_ipc_buffers (snd (fst a))" by (simp add: buffer_of_thread get_tcb_def fun_eq_iff)
    qed
    have fin: "finite ?I" by simp
    from program_step_in_pieces[OF s(1)[unfolded g g' mode] run fin, of ?ps] obtain u where
      first: "(\<lambda>a b. ((a, b) \<in> untrusted_step aag U \<and> only_machine (snd (fst a)) (snd (fst b)) \<and> snd a = (UserMode, None)
        \<and> cur_thread (snd (fst a)) = cur_thread st \<and> arch_state (snd (fst a)) = arch_state st \<and> ct_running (snd (fst a)))
        \<and> (\<exists>i \<in> ?I. only_at (?ps i) a b))\<^sup>*\<^sup>* g u"
      and last: "(u, g') \<in> untrusted_step aag U" "only_machine (snd (fst u)) (snd (fst g'))"
        "cur_thread (snd (fst u)) = cur_thread st" "arch_state (snd (fst u)) = arch_state st"
      and still: "only_machine st (snd (fst u))"
      and new: "\<forall>a. underlying_memory (machine_state (snd (fst u))) a
        = (if a \<in> \<Union>(?ps ` ?I) then underlying_memory (machine_state st') a else underlying_memory (machine_state st) a)"
      unfolding g g' mode by auto
    from first have a: "(?at g, ?at u) \<in> (server_fills x own)\<^sup>*"
    proof (induction rule: rtranclp_induct)
      case (step a b)
      then obtain i where i: "i \<in> ?I" "only_at (?ps i) a b" by blast
      have only: "page_bytes (snd (fst b)) y = page_bytes (snd (fst a)) y" if "y \<in> objects" "y \<noteq> i" for y
        using apart[OF that(1) _ that(2)] i unfolding only_at_def page_bytes_def by (auto simp: fun_eq_iff)
      have "(?at a, ?at b) \<in> server_fills x own"
      proof (rule piece)
        show "one_page a b" using only unfolding one_page_def by blast
        show "\<forall>y \<in> objects. page_bytes (snd (fst b)) y \<noteq> page_bytes (snd (fst a)) y \<longrightarrow> own y" using only own i(1) unfolding g g' by auto
      qed (use step.hyps(2) in simp_all)
      then show ?case using step.IH by (rule rtrancl_into_rtrancl[rotated])
    qed simp
    have rest: "page_bytes (snd (fst g')) y = page_bytes (snd (fst u)) y" if y: "y \<in> objects" for y
    proof (cases "y \<in> ?I")
      case True
      then show ?thesis using new unfolding g' page_bytes_def by (auto simp: fun_eq_iff)
    next
      case False
      then have "page_bytes st' y = page_bytes st y" using y by simp
      moreover have "page y + ucast i \<notin> \<Union>(?ps ` ?I)" for i :: "12 word" using apart[OF y] False by blast
      ultimately show ?thesis using new unfolding g' page_bytes_def by (simp add: fun_eq_iff)
    qed
    have user: "queued (snd (fst u)) = queued st" by (intro ext) (rule machine_queued[OF still])
    have b: "(?at u, (((g', m), h), d', t')) \<in> server_fills x own"
      by (rule piece[OF last]) (use rest desk user in \<open>simp_all add: one_page_def received_def g\<close>)
    show ?thesis unfolding same using a b by (rule rtrancl_into_trancl1)
  qed
qed

section \<open>The sixth condition\<close>

text \<open>
  Every step between two calls shows the change that its event makes. \<open>Agentic_C_Servers.thy\<close> in \<open>proofs/refinement/\<close> turns this into
  \<open>programs_follow\<close>.
\<close>

theorem served_changes_follow: "changes_follow may sel4_served"
  unfolding changes_follow_def
proof (intro allI impI, rule conjI; (intro allI impI)?; (elim conjE)?)
  fix k k' s t assume shown: "kernel_shows sel4_served k s t"
  show "contents_part sel4_served k' s t \<and> messages_part sel4_served k' s t \<and> told_part sel4_served k' s t" if "(k, k') \<in> k_quiet sel4_served"
    using monitor_between_calls[OF shown that] unfolding kernel_shows_def by blast
  fix s' t' assume "(k, k') \<in> k_acts sel4_served (s, t, s', t')"
  then have told: "snd (snd k') = t'" and how: "(k, k') \<in> domain_acts (s, s') \<or> (\<exists>x act. (k, k') \<in> server_does x act \<and> x \<in> tools \<and> s' = server_effect x act s)"
    unfolding sel4_served_def by auto
  have t: "told_part sel4_served k' s' t'" unfolding served_parts by (simp add: told)
  from how have "contents_part sel4_served k' s' t' \<and> messages_part sel4_served k' s' t'"
  proof (elim disjE exE conjE)
    fix x act assume "(k, k') \<in> server_does x act" "x \<in> tools" "s' = server_effect x act s"
    then show ?thesis using server_step_follows[OF shown] by blast
  next
    assume a: "(k, k') \<in> domain_acts (s, s')"
    obtain g middle held taken told where k: "k = (((g, middle), held), taken, told)" by (metis surj_pair)
    obtain g' middle' held' taken' told' where k': "k' = (((g', middle'), held'), taken', told')" by (metis surj_pair)
    have dd: "(((g, middle), held), ((g', middle'), held')) \<in> domains_do UNIV named said (s, s')" "taken' = taken"
      using a unfolding domain_acts_def k k' by auto
    have all: "shows_all named said ((g', middle'), held') s'" by (rule domains_do_shows[OF dd(1)])
    obtain d where "domain_changes (sel4_rules (\<lambda>x. x \<in> objects)) (num d) (named d) s s'" using dd(1) unfolding domains_do_def by auto
    then have more: "set (s_inflight s x) \<subseteq> set (s_inflight s' x)" for x by cases auto
    have "messages_part sel4_served k s t" using shown unfolding kernel_shows_def by blast
    then have "set (taken' x) \<subseteq> set (s_inflight s' x)" for x using more[of x] unfolding served_parts k shows_waiting_def dd(2) by auto
    then have "messages_part sel4_served k' s' t'"
      using all unfolding served_parts k' shows_waiting_def shows_all_def shows_messages_def by simp
    moreover have "contents_part sel4_served k' s' t'"
      using all unfolding contents_part_def sel4_served_def sel4_memory_def k' shows_all_def by simp
    ultimately show ?thesis by blast
  qed
  then show "contents_part sel4_served k' s' t' \<and> messages_part sel4_served k' s' t' \<and> told_part sel4_served k' s' t'" using t by blast
qed

end

section \<open>The conditions can hold\<close>

context Arch
begin

text \<open>
  The example of \<open>sel4_memory_witness\<close>: the monitor is about to suspend the agent, and no message waits. The example has no tool server, so
  \<open>servers\<close> is empty in it.
\<close>

theorem sel4_served_witness:
  fixes tc :: user_context and name :: string and told :: "'t" and said :: "(register \<Rightarrow> machine_word) \<Rightarrow> string"
  defines "ker \<equiv> sel4_served.sel4_served example {Agent} example_use monitor_cnode 4 monitor_thread (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode)
      (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) (\<lambda>_. tool_endpoint) {0} 1 (\<lambda>_. 1) (\<lambda>_. 3) (\<lambda>_. agent_thread)
      (\<lambda>_. 1) (\<lambda>_. 9) (\<lambda>_. Agent) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) (\<lambda>_. False) {(2, ())}
      {1} (\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written'') {} (\<lambda>_. name) said"
  shows "sel4_served example {Agent} example_use (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode) (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) (\<lambda>_. tool_endpoint) {0} 1
      (\<lambda>_. 1) (\<lambda>_. 3) (\<lambda>_. agent_thread) (\<lambda>_. 1) (\<lambda>_. 9) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) {(2, ())}
      {1} (\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written'') {} (\<lambda>_. name)"
    and "\<exists>k k' s. kernel_shows ker k s told \<and> (k, k') \<in> k_does ker (Plat_Suspend 1) \<and> \<not> k_stopped ker k 1 \<and> k_stopped ker k' 1"
proof -
  let ?c = "Suspend 3"
  show planned: "sel4_served example {Agent} example_use (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode) (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) (\<lambda>_. tool_endpoint) {0} 1
      (\<lambda>_. 1) (\<lambda>_. 3) (\<lambda>_. agent_thread) (\<lambda>_. 1) (\<lambda>_. 9) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) {(2, ())}
      {1} (\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written'') {} (\<lambda>_. name)"
    by (intro sel4_served.intro sel4_memory_witness(1) sel4_served_axioms.intro) simp_all
  interpret ex: sel4_served example "{Agent}" example_use monitor_cnode 4 monitor_thread "\<lambda>_ :: unit. 4" "\<lambda>_. agent_cnode"
    "\<lambda>_. 1" "\<lambda>_. 2" "\<lambda>_. 6" "\<lambda>_. tool_endpoint" "{0}" 1 "\<lambda>_. 1" "\<lambda>_. 3" "\<lambda>_. agent_thread"
    "\<lambda>_. 1" "\<lambda>_. 9" "\<lambda>_. Agent" "\<lambda>_ _. 8" "\<lambda>_ _. 0x40000000" "\<lambda>_. tool_page" "\<lambda>_. False" "{(2, ())}"
    "{1}" "\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written''" "{}" "\<lambda>_. name" said
    by (rule planned)
  have ker: "ker = ex.sel4_served" by (simp add: ker_def)
  obtain g h s where w: "kernel_shows ex.sel4_memory ((g, Map.empty), Map.empty) s ()"
      "(((g, Map.empty), Map.empty), ((h, Map.empty), Map.empty)) \<in> k_does ex.sel4_memory (Plat_Suspend 1)"
      "\<not> k_stopped ex.sel4_memory ((g, Map.empty), Map.empty) 1" "k_stopped ex.sel4_memory ((h, Map.empty), Map.empty) 1"
      "(g, h) \<in> call_step example example_use monitor_thread ?c" "snd (fst g) = monitor_at_work ?c" "s_queue s = (\<lambda>_. [])"
    using sel4_memory_witness(2) by blast
  let ?k = "(((g, Map.empty), Map.empty), (\<lambda>_. []), told)" and ?k' = "(((h, Map.empty), Map.empty), (\<lambda>_. []), told)"
  have none: "\<not> queued (monitor_at_work ?c) x e p r" for x e p r
    unfolding queued_heap by (auto simp: agent_tcb_def monitor_running_def monitor_tcb_def default_tcb_def init_idle_tcb_def
        split: if_split_asm dest!: init_kheap_TCB elim!: heap_cases objects_cases)
  have view: "view (monitor_at_work ?c) = view agent_at_work" by (rule same_view)
  have parts: "caps_of_state (monitor_at_work ?c) = caps_of_state agent_at_work" "(\<lambda>p. tcb_at p (monitor_at_work ?c)) = (\<lambda>p. tcb_at p agent_at_work)"
    using view by (simp_all add: view_def fun_eq_iff)
  have "ex.only_by_grant agent_at_work" using domain_changes_witness(1) unfolding ex.shows_messages_def by simp
  then have "ex.only_by_grant (monitor_at_work ?c)" unfolding ex.only_by_grant_def parts(1) fun_cong[OF parts(2)] .
  moreover have "ex.others_cannot_send (monitor_at_work ?c)" unfolding ex.others_cannot_send_def by simp
  ultimately have "ex.shows_waiting ?k (s_queue s) (s_inflight s)"
    unfolding ex.shows_waiting_def by (simp add: w(6) none ex.messages_shown_def)
  then have shown: "kernel_shows ker ?k s told"
    using w(1) unfolding ker kernel_shows_def ex.served_parts by simp
  have "(g, h) \<in> ex.tool_step\<^sup>*" using w(5) ex.tool_steps(2)[of ?c] by (simp add: subsetD r_into_rtrancl)
  then have "(?k, ?k') \<in> k_does ker (Plat_Suspend 1)" using w(2) unfolding ker ex.sel4_served_def ex.served_does_def by simp
  moreover have "\<not> k_stopped ker ?k 1" "k_stopped ker ?k' 1" using w(3,4) unfolding ker ex.sel4_served_def by simp_all
  ultimately show "\<exists>k k' s. kernel_shows ker k s told \<and> (k, k') \<in> k_does ker (Plat_Suspend 1) \<and> \<not> k_stopped ker k 1 \<and> k_stopped ker k' 1"
    using shown by blast
qed

end

end
