(*
 * What seL4 shows the monitor of memory, in the terms of THM-18. For issue 120.
 *
 * Agentic_Kernel_Shows.thy makes a kernel from l4v's specification and leaves open what its calls do to
 * memory. This theory fills that in from Agentic_Memory.thy and proves two more conditions of THM-18:
 * memory_follows and contents_follow.
 *)

theory Agentic_Memory_Shows
  imports Agentic_Kernel_Shows Agentic_Memory
begin

section \<open>The kernel, with what its calls do to memory\<close>

text \<open>
  \<open>stored\<close> is the table \<open>store_slots\<close> in \<open>platform_sel4.c\<close>: the object and the rights of each live grant of a
  store. It is a part of the state here, because the monitor maps the union of these rights.
\<close>

type_synonym 'd stored = "'d key \<Rightarrow> (32 word \<times> 32 word) option"
type_synonym 'd sel4_mem = "'d sel4 \<times> 'd stored"

text \<open>The most that a call about memory can do, as far as the grants of tools are concerned.\<close>

definition spares_tools :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> 32 word plat_call \<Rightarrow> ('d sel4 \<times> 'd sel4) set" where
  "spares_tools aag U use mt c = {((g, middle), (g', middle')). middle' = middle \<and> (g, g') \<in> (other_step aag U use mt)\<^sup>*}"

text \<open>
  \<open>stores\<close> are the objects that are stores. The other objects in \<open>shared\<close> are buffers. \<open>as_text\<close> reads the bytes of a page as
  the model's contents. What stays open is about programs and messages: \<open>acts\<close> is what the untrusted
  parties do at an event, \<open>asks\<close> what happens while the monitor asks a server, and the last two say what a state shows
  of messages and of what programs were told.
\<close>

locale sel4_memory =
  tl?: sel4_kernel aag U use cn bits mt node cnode first depth tool ep tools most num thread_at thread
    "\<lambda>_ :: unit. UNIV" "spares_tools aag U use mt" "\<lambda>_ _. True" "\<lambda>_ _. True" "\<lambda>_ _. True" "\<lambda>_ _ _. True" "\<lambda>_ (_ :: unit). True" +
  mem?: pages_planned aag U use cn bits mt number space thread label frame at page writable shared
  for aag :: "'a PAS" and U :: "'a set" and use :: "cptr \<Rightarrow> slot_use" and cn :: obj_ref and bits :: nat and mt :: obj_ref
    and node :: "'d \<Rightarrow> cptr" and cnode :: "'d \<Rightarrow> obj_ref" and first :: "'d \<Rightarrow> 64 word" and depth :: "'d \<Rightarrow> 8 word"
    and tool :: "32 word \<Rightarrow> cptr" and ep :: "32 word \<Rightarrow> obj_ref" and tools :: "32 word set" and most :: "64 word"
    and num :: "'d \<Rightarrow> 32 word" and thread_at :: "'d \<Rightarrow> cptr" and thread :: "'d \<Rightarrow> obj_ref"
    and number :: "'d \<Rightarrow> asid" and space :: "'d \<Rightarrow> cptr" and label :: "'d \<Rightarrow> 'a"
    and frame :: "32 word \<Rightarrow> 'd \<Rightarrow> cptr" and at :: "32 word \<Rightarrow> 'd \<Rightarrow> vspace_ref" and page :: "32 word \<Rightarrow> obj_ref"
    and writable :: "32 word \<Rightarrow> bool" and shared :: "(32 word \<times> 'd) set" +
  fixes stores :: "32 word set" and as_text :: "(12 word \<Rightarrow> 8 word) \<Rightarrow> string"
    and acts :: "'e \<Rightarrow> ('d sel4_mem \<times> 'd sel4_mem) set" and asks :: "32 word plat_call \<Rightarrow> ('d sel4_mem \<times> 'd sel4_mem) set"
    and shows_waiting :: "'d sel4_mem \<Rightarrow> (32 word \<Rightarrow> waiting) \<Rightarrow> (32 word \<Rightarrow> waiting) \<Rightarrow> bool" and shows_told :: "'d sel4_mem \<Rightarrow> 't \<Rightarrow> bool"
  assumes no_tool_store: "stores \<inter> tools = {}" and empty_text: "as_text (\<lambda>_. 0) = ''''"
begin

text \<open>The rights of a domain's live grants of a store, taken together.\<close>

definition store_rights :: "'d stored \<Rightarrow> 32 word \<Rightarrow> 'd \<Rightarrow> 32 word" where
  "store_rights held x d = (if \<exists>sl r. held (d, sl) = Some (x, r) \<and> r AND 1 \<noteq> 0 then 1 else 0)
     OR (if \<exists>sl r. held (d, sl) = Some (x, r) \<and> r AND 2 \<noteq> 0 then 2 else 0)"

text \<open>
  \<open>gets x d r\<close>: the monitor makes one call, after which the domain \<open>d\<close> is to have the rights \<open>r\<close> to the page of \<open>x\<close>, and
  the call works. It asks for no access that cannot be mapped, and to write only if its own capability allows that.
\<close>

definition gets :: "32 word \<Rightarrow> 'd \<Rightarrow> 32 word \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "gets x d r = {(g, g'). (x, d) \<in> shared \<and> (r \<noteq> 0 \<longrightarrow> r AND 1 \<noteq> 0) \<and> (r AND 2 \<noteq> 0 \<longrightarrow> writable x)
     \<and> (g, g') \<in> tries aag U use mt (if r = 0 then Unmap (frame x d) else map_request x d r) True}"

abbreviation still :: "(det_state global_state \<times> det_state global_state) set" where
  "still \<equiv> (still_steps aag U use mt)\<^sup>*"

definition no_store_at :: "'d stored \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> bool" where
  "no_store_at held n sl \<longleftrightarrow> (\<forall>d. n = num d \<longrightarrow> held (d, sl) = None)"

text \<open>A change to a live grant of a store: a new entry in the table, and a call that applies the union.\<close>

definition store_changes :: "32 word \<Rightarrow> 32 word \<Rightarrow> (32 word \<Rightarrow> 32 word option)
    \<Rightarrow> ((det_state global_state \<times> 'd stored) \<times> (det_state global_state \<times> 'd stored)) set" where
  "store_changes n sl f = {((g, held), (g', held')). \<exists>d x r. n = num d \<and> held (d, sl) = Some (x, r)
     \<and> held' = held((d, sl) := map_option (Pair x) (f r)) \<and> (g, g') \<in> gets x d (store_rights held' x d)}
   \<union> {((g, held), (g', held')). no_store_at held n sl \<and> held' = held \<and> (g, g') \<in> still}"

fun memory_runs :: "32 word plat_call \<Rightarrow> ((det_state global_state \<times> 'd stored) \<times> (det_state global_state \<times> 'd stored)) set" where
  "memory_runs (Plat_Map n x r) = {((g, held), (g', held')). held' = held \<and> (\<exists>d. n = num d \<and> x \<notin> stores \<and> r \<noteq> 0 \<and> (g, g') \<in> gets x d r)}"
| "memory_runs (Plat_Unmap n x) = {((g, held), (g', held')). held' = held \<and> (\<exists>d. n = num d \<and> x \<notin> stores \<and> (g, g') \<in> gets x d 0)}"
| "memory_runs (Plat_Install n sl x r b) = {((g, held), (g', held')). no_store_at held n sl \<and>
     (if x \<in> stores then \<exists>d. n = num d \<and> (d, sl) \<in> keys \<and> held' = held((d, sl) \<mapsto> (x, r AND 3))
        \<and> (if store_rights held' x d = 0 then (g, g') \<in> still else (g, g') \<in> gets x d (store_rights held' x d))
      else held' = held \<and> (g, g') \<in> still)}"
| "memory_runs (Plat_Revoke n sl) = store_changes n sl (\<lambda>_. None)"
| "memory_runs (Plat_Narrow n sl r) = store_changes n sl (\<lambda>_. Some (r AND 3))"
| "memory_runs (Plat_Cut_Off n sl r) = store_changes n sl (\<lambda>_. Some (r AND 3))"
| "memory_runs _ = {((g, held), (g', held')). held' = held \<and> (g, g') \<in> still}"

text \<open>
  The contents of the pages. The monitor has the highest priority, so no other program runs during its calls, except while
  it asks a server. \<open>leaving X\<close> is a step of the monitor, or an interrupt, in which no program writes to
  a shared page outside \<open>X\<close>. The proofs about the C code show that of the monitor's own program. What the kernel does is not
  restricted.
\<close>

definition objects :: "32 word set" where "objects = fst ` shared"

definition page_bytes :: "det_state \<Rightarrow> 32 word \<Rightarrow> 12 word \<Rightarrow> 8 word" where
  "page_bytes s x = (\<lambda>i. underlying_memory (machine_state s) (page x + ucast i))"

definition leaving :: "32 word set \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "leaving X = {(g, g') \<in> planned_step aag use mt. fst (snd g) \<noteq> KernelMode
     \<longrightarrow> (\<forall>x \<in> objects - X. page_bytes (snd (fst g')) x = page_bytes (snd (fst g)) x)}"

fun contents_run :: "32 word plat_call \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "contents_run (Plat_Wipe x) = {(g, g'). (g, g') \<in> (leaving {x})\<^sup>* \<and> page_bytes (snd (fst g')) x = (\<lambda>_. 0)}"
| "contents_run (Plat_Ask_Server _ _ _ _) = UNIV"
| "contents_run _ = (leaving {})\<^sup>*"

fun asking :: "32 word plat_call \<Rightarrow> ('d sel4_mem \<times> 'd sel4_mem) set" where
  "asking (Plat_Ask_Server x b drain abort) = asks (Plat_Ask_Server x b drain abort)"
| "asking _ = UNIV"

definition memory_does :: "32 word plat_call \<Rightarrow> ('d sel4_mem \<times> 'd sel4_mem) set" where
  "memory_does c = {((k, held), (k', held')). (k, k') \<in> sel4_does c \<and> ((fst k, held), (fst k', held')) \<in> memory_runs c
     \<and> (fst k, fst k') \<in> contents_run c} \<inter> asking c"

section \<open>What a state shows of memory\<close>

definition held_as :: "'d stored \<Rightarrow> 32 word grants \<Rightarrow> bool" where
  "held_as held G \<longleftrightarrow> (\<forall>n sl x r b. G n sl = Some (x, r, b) \<and> x \<in> stores \<longrightarrow> (\<exists>d. n = num d \<and> (d, sl) \<in> keys))
     \<and> (\<forall>d sl. held (d, sl) = (case G (num d) sl of None \<Rightarrow> None | Some (x, r, b) \<Rightarrow> if x \<in> stores then Some (x, r AND 3) else None))"

definition shows_stores :: "'d sel4_mem \<Rightarrow> 32 word grants \<Rightarrow> bool" where
  "shows_stores = (\<lambda>((g, middle), held) G. held_as held G
     \<and> (\<exists>access. pages_in_place g access \<and> (\<forall>(x, d) \<in> shared. x \<in> stores \<longrightarrow> access x d = store_rights held x d)))"

definition shows_buffers :: "'d sel4_mem \<Rightarrow> (32 word \<Rightarrow> 32 word \<Rightarrow> 32 word) \<Rightarrow> bool" where
  "shows_buffers = (\<lambda>((g, middle), held) a.
     \<exists>access. pages_in_place g access \<and> (\<forall>(x, d) \<in> shared. x \<notin> stores \<longrightarrow> access x d = a x (num d)))"

text \<open>
  The kernel writes to memory only when it passes on a message, so it keeps out of a page that holds no thread's message
  buffer. \<open>own_mappings\<close> is about the monitor's page tables.
\<close>

definition hidden :: "det_state \<Rightarrow> bool" where
  "hidden s \<longleftrightarrow> (\<forall>x \<in> objects. own_mappings aag (pasObjectAbs aag mt) s \<and> (\<forall>(i :: 12 word) t. page x + ucast i \<notin> auth_ipc_buffers s t))"

definition shows_contents :: "'d sel4_mem \<Rightarrow> (32 word \<Rightarrow> string) \<Rightarrow> bool" where
  "shows_contents = (\<lambda>((g, middle), held) C. hidden (snd (fst g)) \<and> (\<forall>x \<in> objects. C x = as_text (page_bytes (snd (fst g)) x)))"

definition quiet :: "('d sel4_mem \<times> 'd sel4_mem) set" where
  "quiet = {((k, held), (k', held')). held' = held \<and> (k, k') \<in> k_quiet sel4 \<and> (fst k, fst k') \<in> still}"

definition sel4_memory :: "('d sel4_mem, 32 word, 'e, 't) kernel" where
  "sel4_memory = \<lparr>
    k_does = memory_does, k_acts = \<lambda>e. quiet \<inter> acts e, k_quiet = quiet,
    k_is_tool = k_is_tool sel4, k_stopped = \<lambda>k. k_stopped sel4 (fst k), k_tools = \<lambda>k. k_tools sel4 (fst k),
    k_memory = shows_stores, k_access = shows_buffers, k_contents = shows_contents, k_waiting = shows_waiting, k_told = shows_told\<rparr>"

section \<open>The first two conditions still hold\<close>

lemma spares_keeps_tools: "memory_keeps_tools"
  unfolding memory_keeps_tools_def spares_tools_def by (auto intro: run_in_place)

lemma first_parts:
  "stops_part sel4_memory (k, held) s t = stops_part sel4 k s ()"
  "tools_part sel4_memory (k, held) s t = tools_part sel4 k s ()"
  unfolding stops_part_def tools_part_def sel4_memory_def by simp_all

lemma shown_below:
  assumes "kernel_shows sel4_memory (k, held) s t"
  shows "kernel_shows sel4 k s ()"
proof -
  have "stops_part sel4 k s ()" "tools_part sel4 k s ()"
    using assms unfolding kernel_shows_def first_parts by blast+
  moreover have "Agentic_Kernel_View.memory_part sel4 k s ()" "contents_part sel4 k s ()" "messages_part sel4 k s ()" "told_part sel4 k s ()"
    unfolding Agentic_Kernel_View.memory_part_def contents_part_def messages_part_def told_part_def sel4_def by simp_all
  ultimately show ?thesis unfolding kernel_shows_def by blast
qed

lemma does_below: "((k, held), (k', held')) \<in> k_does sel4_memory c \<Longrightarrow> (k, k') \<in> k_does sel4 c"
  unfolding sel4_memory_def memory_does_def sel4_def by simp

lemma rest_below:
  "((k, held), (k', held')) \<in> k_quiet sel4_memory \<or> (\<exists>e. ((k, held), (k', held')) \<in> k_acts sel4_memory e) \<Longrightarrow> (k, k') \<in> k_quiet sel4 \<and> held' = held \<and> (fst k, fst k') \<in> still"
  unfolding sel4_memory_def quiet_def by auto

lemma follows_above:
  assumes "after_calls sel4 part" "between_calls sel4 part" and up: "\<And>k held s t. part' (k, held) s t = part k s ()"
  shows "after_calls sel4_memory part' \<and> between_calls sel4_memory part'"
  unfolding after_calls_def between_calls_def
proof (intro conjI allI impI, goal_cases)
  case (1 c k k' s t)
  obtain j h j' h' where k: "k = (j, h)" "k' = (j', h')" by (cases k, cases k')
  show ?case unfolding k up using assms(1) shown_below does_below 1 unfolding after_calls_def k by blast
next
  case (2 k k' s t)
  obtain j h j' h' where k: "k = (j, h)" "k' = (j', h')" by (cases k, cases k')
  show ?case unfolding k up using assms(2) shown_below rest_below 2 unfolding between_calls_def k by blast
qed

theorem sel4_memory_stops_follow: "stops_follow sel4_memory"
  using follows_above[of "stops_part sel4" "stops_part sel4_memory"] sel4_stops_follow first_parts(1) unfolding stops_follow_def by blast

theorem sel4_memory_tools_follow: "tools_follow sel4_memory"
  using follows_above[of "tools_part sel4" "tools_part sel4_memory"] sel4_tools_follow[OF spares_keeps_tools] first_parts(2)
  unfolding tools_follow_def by blast

section \<open>The access to memory\<close>

definition full_access :: "(32 word \<Rightarrow> 32 word \<Rightarrow> 32 word) \<Rightarrow> 'd stored \<Rightarrow> 32 word \<Rightarrow> 'd \<Rightarrow> 32 word" where
  "full_access a held x d = (if x \<in> stores then store_rights held x d else a x (num d))"

lemma pages_mix:
  assumes "pages_in_place g a1" "pages_in_place g a2" "\<And>x d. (x, d) \<in> shared \<Longrightarrow> a x d = a1 x d \<or> a x d = a2 x d"
  shows "pages_in_place g a"
proof -
  let ?s = "snd (fst g)"
  have p: "placed ?s a1" "placed ?s a2" using assms(1,2) unfolding pages_in_place_def by blast+
  have "frame_held ?s x d (a x d) \<and> access_shown (space_shows ?s (number d)) (page x) (at x d) (a x d)" if i: "(x, d) \<in> shared" for x d
  proof -
    have "frame_held ?s x d (a1 x d) \<and> access_shown (space_shows ?s (number d)) (page x) (at x d) (a1 x d)"
      "frame_held ?s x d (a2 x d) \<and> access_shown (space_shows ?s (number d)) (page x) (at x d) (a2 x d)"
      using p i unfolding placed_def by blast+
    then show ?thesis using assms(3)[OF i] by (elim disjE) simp_all
  qed
  then have "placed ?s a" using p(1) unfolding placed_def by blast
  then show ?thesis using assms(1) unfolding pages_in_place_def by blast
qed

lemma pages_same:
  assumes "pages_in_place g a" "\<And>x d. (x, d) \<in> shared \<Longrightarrow> a' x d = a x d"
  shows "pages_in_place g a'"
  by (rule pages_mix[OF assms(1,1)]) (use assms(2) in blast)

lemma memory_shown:
  "shows_stores ((g, middle), held) G \<and> shows_buffers ((g, middle), held) a \<longleftrightarrow> held_as held G \<and> pages_in_place g (full_access a held)"
proof
  assume "shows_stores ((g, middle), held) G \<and> shows_buffers ((g, middle), held) a"
  then obtain a1 a2 where a: "held_as held G" "pages_in_place g a1" "pages_in_place g a2"
      "\<forall>(x, d) \<in> shared. x \<in> stores \<longrightarrow> a1 x d = store_rights held x d" "\<forall>(x, d) \<in> shared. x \<notin> stores \<longrightarrow> a2 x d = a x (num d)"
    unfolding shows_stores_def shows_buffers_def prod.case by blast
  have "pages_in_place g (full_access a held)"
    by (rule pages_mix[OF a(2,3)]) (use a(4,5) in \<open>auto simp: full_access_def\<close>)
  then show "held_as held G \<and> pages_in_place g (full_access a held)" using a(1) by blast
next
  assume a: "held_as held G \<and> pages_in_place g (full_access a held)"
  have "\<forall>(x, d) \<in> shared. x \<in> stores \<longrightarrow> full_access a held x d = store_rights held x d"
    "\<forall>(x, d) \<in> shared. x \<notin> stores \<longrightarrow> full_access a held x d = a x (num d)" by (auto simp: full_access_def)
  then show "shows_stores ((g, middle), held) G \<and> shows_buffers ((g, middle), held) a"
    unfolding shows_stores_def shows_buffers_def prod.case using a by blast
qed

text \<open>The table looks only at stores, and no tool is one.\<close>

lemma held_of_all: "held_as held (grants_of (\<lambda>x. x \<notin> tools) G) = held_as held G"
proof -
  have "(grants_of (\<lambda>x. x \<notin> tools) G n sl = Some (x, r, b) \<and> x \<in> stores) = (G n sl = Some (x, r, b) \<and> x \<in> stores)" for n sl x r b
    using no_tool_store by (auto simp: grants_of_def split: option.splits if_splits)
  moreover have "(case grants_of (\<lambda>x. x \<notin> tools) G n sl of None \<Rightarrow> None | Some (x, r, b) \<Rightarrow> if x \<in> stores then Some (x, r AND 3) else None)
      = (case G n sl of None \<Rightarrow> None | Some (x, r, b) \<Rightarrow> if x \<in> stores then Some (x, r AND 3) else None)" for n sl
    using no_tool_store by (auto simp: grants_of_def split: option.splits)
  ultimately show ?thesis unfolding held_as_def by simp
qed

lemma memory_part_shown:
  "Agentic_Kernel_View.memory_part sel4_memory ((g, middle), held) s t \<longleftrightarrow> held_as held (s_grants s) \<and> pages_in_place g (full_access (s_access s) held)"
proof -
  have "k_is_tool sel4_memory = (\<lambda>x. x \<in> tools)" "k_memory sel4_memory = shows_stores" "k_access sel4_memory = shows_buffers"
    by (simp_all add: sel4_memory_def sel4_def)
  then show ?thesis unfolding Agentic_Kernel_View.memory_part_def by (simp only: memory_shown held_of_all)
qed

lemma gets_access:
  assumes "(g, g') \<in> gets x d r" "pages_in_place g access"
  shows "pages_in_place g' (access(x := (access x)(d := r)))"
proof -
  have i: "(x, d) \<in> shared" and r: "r \<noteq> 0 \<longrightarrow> r AND 1 \<noteq> 0" "r AND 2 \<noteq> 0 \<longrightarrow> writable x"
    and t: "(g, g') \<in> tries aag U use mt (if r = 0 then Unmap (frame x d) else map_request x d r) True"
    using assms(1) unfolding gets_def by blast+
  show ?thesis
  proof (cases "r = 0")
    case True
    then show ?thesis using unmap_as_assumed(2)[OF assms(2) i] t by simp
  next
    case False
    then have "(g, g') \<in> tries aag U use mt (map_request x d r) True" "r AND 1 \<noteq> 0" using t r(1) by simp_all
    then show ?thesis using map_as_assumed[OF assms(2) i _ r(2)] by simp
  qed
qed

lemma still_access: "(g, g') \<in> still \<Longrightarrow> pages_in_place g access \<Longrightarrow> pages_in_place g' access"
  by (rule access_lasts)

text \<open>A change to one grant of \<open>x\<close> changes the rights of its holder to \<open>x\<close> alone.\<close>

lemma other_rights:
  assumes "\<And>r. held (d, sl) = Some (y, r) \<Longrightarrow> y = x" "\<And>r. new = Some (y, r) \<Longrightarrow> y = x" "(y, e) \<noteq> (x, d)"
  shows "store_rights (held((d, sl) := new)) y e = store_rights held y e"
proof -
  have "((held((d, sl) := new)) (e, sl') = Some (y, r)) = (held (e, sl') = Some (y, r))" for sl' r
    using assms by (cases "(e, sl') = (d, sl)") auto
  then show ?thesis unfolding store_rights_def by simp
qed

lemma store_access:
  assumes "\<And>y r. held (d, sl) = Some (y, r) \<Longrightarrow> y = x" "\<And>y r. new = Some (y, r) \<Longrightarrow> y = x" "x \<in> stores"
  shows "full_access a (held((d, sl) := new)) = (full_access a held)(x := (full_access a held x)(d := store_rights (held((d, sl) := new)) x d))"
proof (intro ext)
  fix y e
  show "full_access a (held((d, sl) := new)) y e = ((full_access a held)(x := (full_access a held x)(d := store_rights (held((d, sl) := new)) x d))) y e"
  proof (cases "(y, e) = (x, d)")
    case True
    then show ?thesis using assms(3) by (simp add: full_access_def)
  next
    case False
    have "store_rights (held((d, sl) := new)) y e = store_rights held y e"
      by (rule other_rights[where x = x]) (use assms(1,2) False in blast)+
    then have "full_access a (held((d, sl) := new)) y e = full_access a held y e" by (simp only: full_access_def)
    then show ?thesis using False by auto
  qed
qed

lemma buffer_access:
  assumes "x \<notin> stores"
  shows "full_access (a(x := (a x)(num d := r))) held = (full_access a held)(x := (full_access a held x)(d := r))"
  using assms injD[OF tl.numbers] by (auto simp: full_access_def fun_eq_iff)

text \<open>The table after each change is what the core has recorded.\<close>

lemma held_set:
  assumes "held_as held G" "new = (case v of None \<Rightarrow> None | Some (x, r, b) \<Rightarrow> if x \<in> stores then Some (x, r AND 3) else None)"
    and "new \<noteq> None \<Longrightarrow> (d, sl) \<in> keys"
  shows "held_as (held((d, sl) := new)) (G(num d := (G (num d))(sl := v)))"
proof -
  have a: "\<And>n sl x r b. G n sl = Some (x, r, b) \<Longrightarrow> x \<in> stores \<Longrightarrow> \<exists>d. n = num d \<and> (d, sl) \<in> keys"
    "\<And>d sl. held (d, sl) = (case G (num d) sl of None \<Rightarrow> None | Some (x, r, b) \<Rightarrow> if x \<in> stores then Some (x, r AND 3) else None)"
    using assms(1) unfolding held_as_def by blast+
  show ?thesis unfolding held_as_def
  proof (intro conjI allI impI, goal_cases)
    case (1 n sl' x r b)
    show ?case
    proof (cases "n = num d \<and> sl' = sl")
      case True
      then have "v = Some (x, r, b)" using 1 by simp
      then have "new \<noteq> None" using 1 assms(2) by simp
      then show ?thesis using assms(3) True by blast
    next
      case False
      then have "G n sl' = Some (x, r, b)" using 1 by (auto split: if_splits)
      then show ?thesis using a(1) 1 by blast
    qed
  next
    case (2 e sl')
    show ?case
    proof (cases "e = d \<and> sl' = sl")
      case True
      then show ?thesis using assms(2) by simp
    next
      case False
      then have "(G(num d := (G (num d))(sl := v))) (num e) sl' = G (num e) sl'" using injD[OF tl.numbers, of e d] by auto
      then show ?thesis using a(2)[of e sl'] False by auto
    qed
  qed
qed

lemma held_rest:
  assumes held: "held_as held G" and free: "no_store_at held n sl"
    and v: "\<And>x r b. v = Some (x, r, b) \<Longrightarrow> x \<notin> stores"
  shows "held_as held (G(n := (G n)(sl := v)))"
proof (cases "\<exists>d. n = num d")
  case True
  then obtain d where d: "n = num d" by blast
  then have none: "held (d, sl) = None" using free unfolding no_store_at_def by blast
  have "held_as (held((d, sl) := None)) (G(num d := (G (num d))(sl := v)))"
    by (rule held_set[OF held]) (use v in \<open>auto split: option.splits\<close>)
  moreover have "held((d, sl) := None) = held" using none by auto
  ultimately show ?thesis using d by simp
next
  case False
  have G: "(G(n := (G n)(sl := v))) (num d) sl' = G (num d) sl'" for d sl' using False by auto
  have "(\<exists>d. m = num d \<and> (d, sl') \<in> keys)" if a: "(G(n := (G n)(sl := v))) m sl' = Some (x, r, b)" "x \<in> stores" for m sl' x r b
  proof -
    have "G m sl' = Some (x, r, b)" using a v by (auto split: if_splits)
    then show ?thesis using held a(2) unfolding held_as_def by blast
  qed
  then show ?thesis using held unfolding held_as_def G by blast
qed

lemma none_there: "held_as held G \<Longrightarrow> no_store_at held n sl \<Longrightarrow> G n sl = Some (x, r, b) \<Longrightarrow> x \<notin> stores"
proof
  assume a: "held_as held G" "no_store_at held n sl" "G n sl = Some (x, r, b)" "x \<in> stores"
  then obtain d where d: "n = num d" unfolding held_as_def by blast
  have "held (d, sl) = (case G (num d) sl of None \<Rightarrow> None | Some (x, r, b) \<Rightarrow> if x \<in> stores then Some (x, r AND 3) else None)"
    using a(1) unfolding held_as_def by blast
  moreover have "held (d, sl) = None" using a(2) d unfolding no_store_at_def by blast
  ultimately show False using a(3,4) d by simp
qed

lemma store_changes_shown:
  assumes run: "((g, held), (g', held')) \<in> store_changes n sl f" and held: "held_as held G" and here: "pages_in_place g (full_access a held)"
    and v: "v = (case G n sl of None \<Rightarrow> None | Some (x, r, b) \<Rightarrow> map_option (\<lambda>r'. (x, r', b)) (h r))"
    and f: "\<And>r. f (r AND 3) = map_option (\<lambda>r'. r' AND 3) (h r)"
  shows "held_as held' (G(n := (G n)(sl := v))) \<and> pages_in_place g' (full_access a held')"
  using run unfolding store_changes_def
proof
  assume "((g, held), (g', held')) \<in> {((g, held), (g', held')). \<exists>d x r. n = num d \<and> held (d, sl) = Some (x, r)
     \<and> held' = held((d, sl) := map_option (Pair x) (f r)) \<and> (g, g') \<in> gets x d (store_rights held' x d)}"
  then obtain d x r where d: "n = num d" "held (d, sl) = Some (x, r)" "held' = held((d, sl) := map_option (Pair x) (f r))"
    "(g, g') \<in> gets x d (store_rights held' x d)" by blast
  have "held (d, sl) = (case G n sl of None \<Rightarrow> None | Some (x, r, b) \<Rightarrow> if x \<in> stores then Some (x, r AND 3) else None)"
    using held d(1) unfolding held_as_def by blast
  then obtain r0 b where G: "G n sl = Some (x, r0, b)" "x \<in> stores" "r = r0 AND 3"
    using d(2) by (auto split: option.splits if_splits)
  have k: "(d, sl) \<in> keys" using held G(1,2) injD[OF tl.numbers] unfolding held_as_def d(1) by blast
  have "held_as held' (G(num d := (G (num d))(sl := v)))"
    unfolding d(3) by (rule held_set[OF held _ k]) (use G v f in \<open>auto split: option.splits\<close>)
  moreover have "pages_in_place g' (full_access a held')"
    using gets_access[OF d(4) here] store_access[of held d sl x "map_option (Pair x) (f r)" a, OF _ _ G(2)] d(2) unfolding d(3) by simp
  ultimately show ?thesis using d(1) by blast
next
  assume "((g, held), (g', held')) \<in> {((g, held), (g', held')). no_store_at held n sl \<and> held' = held \<and> (g, g') \<in> still}"
  then have n: "no_store_at held n sl" "held' = held" "(g, g') \<in> still" by blast+
  have "held_as held (G(n := (G n)(sl := v)))"
    by (rule held_rest[OF held n(1)]) (use none_there[OF held n(1)] v in \<open>auto split: option.splits\<close>)
  then show ?thesis using n(2) still_access[OF n(3) here] by blast
qed

lemma memory_runs_shown:
  assumes run: "((g, held), (g', held')) \<in> memory_runs c" and held: "held_as held (s_grants s)"
    and here: "pages_in_place g (full_access (s_access s) held)"
  shows "held_as held' (s_grants (plat_effect c s)) \<and> pages_in_place g' (full_access (s_access (plat_effect c s)) held')"
proof (cases c)
  case (Plat_Install n sl x r b)
  have free: "no_store_at held n sl" using run unfolding Plat_Install by simp
  have eff: "s_grants (plat_effect c s) = (s_grants s)(n := (s_grants s n)(sl := Some (x, r, b)))" "s_access (plat_effect c s) = s_access s"
    unfolding Plat_Install by (simp_all add: set_grant_def)
  show ?thesis
  proof (cases "x \<in> stores")
    case False
    then have "held' = held" "(g, g') \<in> still" using run unfolding Plat_Install by simp_all
    then show ?thesis unfolding eff using held_rest[OF held free, of "Some (x, r, b)"] still_access[OF _ here] False by simp
  next
    case True
    then obtain d where d: "n = num d" "(d, sl) \<in> keys" "held' = held((d, sl) \<mapsto> (x, r AND 3))"
      and g: "if store_rights held' x d = 0 then (g, g') \<in> still else (g, g') \<in> gets x d (store_rights held' x d)"
      using run unfolding Plat_Install by auto
    have none: "held (d, sl) = None" using free d(1) unfolding no_store_at_def by blast
    have "held_as held' ((s_grants s)(num d := (s_grants s (num d))(sl := Some (x, r, b))))"
      unfolding d(3) by (rule held_set[OF held _ d(2)]) (use True in simp)
    moreover have full: "full_access (s_access s) held' = (full_access (s_access s) held)(x := (full_access (s_access s) held x)(d := store_rights held' x d))"
      unfolding d(3) by (rule store_access) (use none True in auto)
    have "pages_in_place g' (full_access (s_access s) held')"
    proof (cases "store_rights held' x d = 0")
      case zero: True
      have "store_rights held x d = 0"
      proof -
        have sub: "held' (d, sl') = Some (x, r')" if "held (d, sl') = Some (x, r')" for sl' r' using that none unfolding d(3) by auto
        have "\<not> (\<exists>sl r. held' (d, sl) = Some (x, r) \<and> r AND 1 \<noteq> 0)" "\<not> (\<exists>sl r. held' (d, sl) = Some (x, r) \<and> r AND 2 \<noteq> 0)"
          using zero unfolding store_rights_def by (auto split: if_split_asm)
        then have "\<not> (\<exists>sl r. held (d, sl) = Some (x, r) \<and> r AND 1 \<noteq> 0)" "\<not> (\<exists>sl r. held (d, sl) = Some (x, r) \<and> r AND 2 \<noteq> 0)"
          using sub by blast+
        then show ?thesis unfolding store_rights_def by simp
      qed
      then have "full_access (s_access s) held' = full_access (s_access s) held"
        unfolding full zero using True by (auto simp: full_access_def fun_eq_iff)
      then show ?thesis using still_access[OF _ here] g zero by simp
    next
      case False
      then show ?thesis unfolding full using gets_access[OF _ here] g by simp
    qed
    ultimately show ?thesis unfolding eff d(1) by blast
  qed
next
  case (Plat_Revoke n sl)
  have eff: "s_grants (plat_effect c s) = (s_grants s)(n := (s_grants s n)(sl := None))" "s_access (plat_effect c s) = s_access s"
    unfolding Plat_Revoke by (simp_all add: set_grant_def)
  show ?thesis unfolding eff
    by (rule store_changes_shown[where h = "\<lambda>_. None", OF run[unfolded Plat_Revoke memory_runs.simps] held here]) (simp_all split: option.splits)
next
  case (Plat_Narrow n sl r)
  have eff: "s_grants (plat_effect c s) = (s_grants s)(n := (s_grants s n)(sl := map_option (\<lambda>(x, _, b). (x, r, b)) (s_grants s n sl)))"
    "s_access (plat_effect c s) = s_access s" unfolding Plat_Narrow by (simp_all add: set_grant_def set_rights_def)
  show ?thesis unfolding eff
    by (rule store_changes_shown[where h = "\<lambda>_. Some r", OF run[unfolded Plat_Narrow memory_runs.simps] held here]) (auto split: option.splits)
next
  case (Plat_Cut_Off n sl r)
  have eff: "s_grants (plat_effect c s) = (s_grants s)(n := (s_grants s n)(sl := map_option (\<lambda>(x, _, b). (x, r, b)) (s_grants s n sl)))"
    "s_access (plat_effect c s) = s_access s" unfolding Plat_Cut_Off by (simp_all add: set_grant_def set_rights_def)
  show ?thesis unfolding eff
    by (rule store_changes_shown[where h = "\<lambda>_. Some r", OF run[unfolded Plat_Cut_Off memory_runs.simps] held here]) (auto split: option.splits)
next
  case (Plat_Map n x r)
  then obtain d where d: "held' = held" "n = num d" "x \<notin> stores" "(g, g') \<in> gets x d r" using run by auto
  show ?thesis unfolding Plat_Map plat_effect.simps set_access_def d(1,2)
    using held gets_access[OF d(4) here] by (simp add: buffer_access[OF d(3)])
next
  case (Plat_Unmap n x)
  then obtain d where d: "held' = held" "n = num d" "x \<notin> stores" "(g, g') \<in> gets x d 0" using run by auto
  show ?thesis unfolding Plat_Unmap plat_effect.simps set_access_def d(1,2)
    using held gets_access[OF d(4) here] by (simp add: buffer_access[OF d(3)])
qed (use run held still_access[OF _ here] in simp_all)

text \<open>
  Each domain can reach exactly the shared pages that the core has recorded, with those rights. For a store these are the
  rights of its live grants together. No untrusted program changes this between two requests.
\<close>

theorem sel4_memory_follows: "memory_follows sel4_memory"
  unfolding memory_follows_def after_calls_def between_calls_def
proof (intro conjI allI impI, goal_cases)
  case (1 c k k' s t)
  obtain g middle held g' middle' held' where k: "k = ((g, middle), held)" "k' = ((g', middle'), held')" by (metis surj_pair)
  have "((g, held), (g', held')) \<in> memory_runs c" using 1 unfolding k sel4_memory_def memory_does_def by simp
  moreover have "held_as held (s_grants s) \<and> pages_in_place g (full_access (s_access s) held)"
    using 1 unfolding k kernel_shows_def memory_part_shown by blast
  ultimately show ?case unfolding k memory_part_shown using memory_runs_shown by blast
next
  case (2 k k' s t)
  obtain g middle held g' middle' held' where k: "k = ((g, middle), held)" "k' = ((g', middle'), held')" by (metis surj_pair)
  have "((g, middle), (g', middle')) \<in> k_quiet sel4 \<and> held' = held \<and> (fst (g, middle), fst (g', middle')) \<in> still"
    by (rule rest_below) (use 2 in \<open>simp only: k\<close>)
  then have r: "held' = held" "(g, g') \<in> still" unfolding fst_conv by blast+
  have "held_as held (s_grants s) \<and> pages_in_place g (full_access (s_access s) held)"
    using 2 unfolding k kernel_shows_def memory_part_shown by blast
  then show ?case unfolding k memory_part_shown r(1) using still_access[OF r(2)] by blast
qed

section \<open>The contents of memory\<close>

lemma leaving_step:
  assumes step: "(g, g') \<in> leaving X" and go: "may_go_on aag U g" and plan: "on_plan aag U use cn bits mt (snd (fst g))"
    and hid: "hidden (snd (fst g))"
  shows "hidden (snd (fst g')) \<and> (\<forall>x \<in> objects - X. page_bytes (snd (fst g')) x = page_bytes (snd (fst g)) x)"
proof -
  let ?me = "pasObjectAbs aag mt"
  obtain tc s k e tc' s' k' e' where g: "g = ((tc, s), k, e)" "g' = ((tc', s'), k', e')" by (metis prod.exhaust)
  obtain u where u: "u \<in> U" using mem.some by blast
  have go': "may_go_on aag U ((tc, s), k, e)" using go g by simp
  have ok: "may_run aag U s" and plan': "on_plan aag U use cn bits mt s" using go plan g by simp_all
  have pl: "(((tc, s), k, e), ((tc', s'), k', e')) \<in> planned_step aag use mt"
    and same: "k \<noteq> KernelMode \<Longrightarrow> x \<in> objects - X \<Longrightarrow> page_bytes s' x = page_bytes s x" for x
    using step unfolding leaving_def g by auto
  obtain uop where uop: "(((tc, s), k, e), ((tc', s'), k', e')) \<in> Step (ADT_A uop) ()"
    and mt: "ct_running s \<Longrightarrow> cur_thread s = mt"
    and entry: "\<And>ev r s1. k = KernelMode \<Longrightarrow> e = Some ev \<Longrightarrow> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)
          \<Longrightarrow> no_vcpu_active (arch_state s1)
            \<and> (ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1))"
    using pl unfolding planned_step_def by auto
  have calm: "calm aag ?me (page x + ucast i) (page_bytes s x i) s" if "x \<in> objects" for x i
    using hid that unfolding hidden_def calm_parts g by (simp add: page_bytes_def)
  show ?thesis
  proof (cases "k = KernelMode")
    case True
    obtain ev where ev: "e = Some ev" "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s" using go' True by auto
    have "(tc', s') \<in> fst (kernel_entry ev tc s)"
      using uop True ev(1) by (auto simp: ADT_A_def global_automaton_def kernel_call_A_def)
    from entry_split[OF this] obtain r1 s1 r where e: "(r1, s1) \<in> fst (save_registers tc (cur_thread s) s)"
        "(r, s') \<in> fst (call_kernel ev s1)" by blast
    note now = entry[OF True ev(1) e(1)]
    note saved = saved_may_run[OF ok u e(1)] saved_on_plan[OF plan' ok u e(1)]
    have run: "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s1" "ct_running s1 \<Longrightarrow> cur_thread s1 = mt" using ev(2) saved(1) mt by auto
    have run1: "may_run aag U s1" using saved(1) by blast
    note facts = u run1 saved(2) e(2) run conjunct1[OF now] conjunct2[OF now]
    have all: "calm aag ?me p m s'" if "calm aag ?me p m s" for p m
      by (rule monitor_entry_calm[OF facts use_valid[OF e(1) saved_calm that]])
    show ?thesis unfolding hidden_def g using all[OF calm] by (simp add: calm_parts page_bytes_def fun_eq_iff)
  next
    case False
    have m: "only_machine s s'"
      using uop go' by (cases rule: step_shape) (use False in blast)+
    then have h: "kheap s' = kheap s" unfolding only_machine_def by auto
    then have "auth_ipc_buffers s' = auth_ipc_buffers s" by (simp add: buffer_of_thread get_tcb_def fun_eq_iff)
    then have "hidden s'" using hid h unfolding hidden_def own_mappings_def g by simp
    then show ?thesis using same[OF False] by (simp add: g)
  qed
qed

lemma leaving_run:
  assumes "(g, g') \<in> (leaving X)\<^sup>*" "may_go_on aag U g" "on_plan aag U use cn bits mt (snd (fst g))" "hidden (snd (fst g))"
  shows "may_go_on aag U g' \<and> on_plan aag U use cn bits mt (snd (fst g')) \<and> hidden (snd (fst g'))
    \<and> (\<forall>x \<in> objects - X. page_bytes (snd (fst g')) x = page_bytes (snd (fst g)) x)"
  using assms(1)
proof (induction rule: rtrancl_induct)
  case (step h h')
  have p: "(h, h') \<in> (untrusted_step aag U \<union> planned_step aag use mt)\<^sup>*" using step.hyps(2) unfolding leaving_def by blast
  have IH: "may_go_on aag U h" "on_plan aag U use cn bits mt (snd (fst h))" "hidden (snd (fst h))" using step.IH by blast+
  show ?case using planned_run_keeps_plan[OF p IH(1,2) mem.some] leaving_step[OF step.hyps(2) IH] step.IH by simp
qed (use assms(2-4) in simp)

text \<open>
  The one condition on \<open>asks\<close>: the server that the monitor asks to drop a message leaves the pages as the core
  thinks they are. The proof about tool servers has to show it.
\<close>

definition asking_keeps_contents :: bool where
  "asking_keeps_contents \<longleftrightarrow> (\<forall>x b drain abort k k' C. (k, k') \<in> memory_does (Plat_Ask_Server x b drain abort)
     \<and> may_go_on aag U (fst (fst k)) \<and> on_plan aag U use cn bits mt (snd (fst (fst (fst k)))) \<and> shows_contents k C \<longrightarrow> shows_contents k' C)"

text \<open>A wipe empties the page. No other call of the platform changes what is in a shared page.\<close>

theorem sel4_contents_follow:
  assumes asked: "asking_keeps_contents"
  shows "contents_follow sel4_memory"
  unfolding contents_follow_def after_calls_def
proof (intro allI impI)
  fix c k k' s t assume a: "kernel_shows sel4_memory k s t \<and> (k, k') \<in> k_does sel4_memory c"
  obtain g middle held g' middle' held' where k: "k = ((g, middle), held)" "k' = ((g', middle'), held')" by (metis surj_pair)
  have part: "contents_part sel4_memory x u v = shows_contents x (s_contents u)" for x u v
    unfolding contents_part_def sel4_memory_def by simp
  have does: "(k, k') \<in> memory_does c" using a unfolding sel4_memory_def by simp
  have here: "shows_contents k (s_contents s)" using a unfolding kernel_shows_def part by blast
  have "in_place g middle (caps_in (tool_grants s))"
    by (rule shown_here(3)[OF shown_below]) (use a k in blast)
  then have plan: "may_go_on aag U g" "on_plan aag U use cn bits mt (snd (fst g))" by (auto dest: here_plan(1,2))
  have hid: "hidden (snd (fst g))" and C: "\<And>x. x \<in> objects \<Longrightarrow> s_contents s x = as_text (page_bytes (snd (fst g)) x)"
    using here unfolding k shows_contents_def by simp_all
  have run: "(g, g') \<in> contents_run c" using does unfolding k memory_does_def by simp
  have stays: "shows_contents k' (s_contents (plat_effect c s))" if "contents_run c = (leaving {})\<^sup>*" "s_contents (plat_effect c s) = s_contents s"
    using leaving_run[OF run[unfolded that(1)] plan hid] C unfolding k shows_contents_def that(2) by simp
  show "contents_part sel4_memory k' (plat_effect c s) t"
    unfolding part
  proof (cases c)
    case (Plat_Ask_Server x b drain abort)
    then have "s_contents (plat_effect c s) = s_contents s" by simp
    moreover have go: "may_go_on aag U (fst (fst k))" and planned: "on_plan aag U use cn bits mt (snd (fst (fst (fst k))))"
      using plan by (simp_all add: k)
    ultimately show "shows_contents k' (s_contents (plat_effect c s))"
      using asked[unfolded asking_keeps_contents_def, rule_format, OF conjI[OF does[unfolded Plat_Ask_Server] conjI[OF go conjI[OF planned here]]]]
      by (simp only:)
  next
    case (Plat_Wipe x)
    then have "(g, g') \<in> (leaving {x})\<^sup>*" "page_bytes (snd (fst g')) x = (\<lambda>_. 0)" using run by simp_all
    then show "shows_contents k' (s_contents (plat_effect c s))"
      using leaving_run[OF _ plan hid] C empty_text unfolding k shows_contents_def Plat_Wipe by simp
  qed (rule stays, simp, simp add: set_grant_def set_rights_def set_access_def)+
qed

end

section \<open>The conditions can hold\<close>

text \<open>
  The example of \<open>sel4_kernel_witness\<close>, with a page for a buffer, object 2. The monitor is about to suspend the agent, which has no
  access to the buffer. The page is empty. The call is one that \<open>sel4_memory\<close> can make.
\<close>

context Arch
begin

lemma example_page_apart: "belongs_to (tool_page + ucast (i :: 12 word)) \<notin> {Agent, Monitor}"
proof -
  have i: "unat (ucast i :: obj_ref) < 4096" using unat_lt2p[of i] by (simp add: unat_ucast_up_simp)
  have t: "unat (tool_page + ucast i) = unat tool_page + unat (ucast i :: obj_ref)"
    by (rule unat_plus_simple[THEN iffD1], rule no_olen_add_nat[THEN iffD2]) (use i in \<open>simp add: places\<close>)
  show ?thesis using i t unfolding belongs_to_def ptr_range_def
    by (auto simp: places word_le_nat_alt word_unat_eq_iff split: if_split_asm)
qed

lemma example_buffers: "auth_ipc_buffers (monitor_at_work c) = auth_ipc_buffers agent_at_work"
proof
  fix t
  show "auth_ipc_buffers (monitor_at_work c) t = auth_ipc_buffers agent_at_work t"
    by (cases "t = monitor_thread"; cases "t = endpoint")
       (simp_all add: buffer_of_thread get_tcb_def message_buffer_def monitor_running_def)
qed

lemma example_bytes: "underlying_memory (machine_state (monitor_at_work c)) (tool_page + ucast (i :: 12 word)) = 0"
proof (rule ccontr)
  assume "underlying_memory (machine_state (monitor_at_work c)) (tool_page + ucast i) \<noteq> 0"
  then have "(tool_page + ucast i) && ~~ mask 12 = monitor_buffer" by (intro message_in_buffer[of c]) simp
  moreover have "(tool_page + ucast i) && ~~ mask 12 = tool_page"
  proof -
    have "is_aligned tool_page 12" by (simp add: places is_aligned_def)
    moreover have "(ucast i :: obj_ref) < 2 ^ 12" by (rule order_less_le_trans[OF ucast_less]) simp_all
    ultimately show ?thesis using is_aligned_add_helper by blast
  qed
  ultimately show False by (simp add: places)
qed

theorem sel4_memory_witness:
  fixes asks :: "32 word plat_call \<Rightarrow> (unit sel4_mem \<times> unit sel4_mem) set"
  defines "ker \<equiv> sel4_memory.sel4_memory example {Agent} example_use monitor_cnode 4 monitor_thread (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode)
      (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) (\<lambda>_. tool_endpoint) {0} 1 (\<lambda>_. 1) (\<lambda>_. 3) (\<lambda>_. agent_thread)
      (\<lambda>_. 1) (\<lambda>_. 9) (\<lambda>_. Agent) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) (\<lambda>_. False) {(2, ())}
      {1} (\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written'') (\<lambda>_ :: unit. UNIV) asks (\<lambda>_ _ _. True) (\<lambda>_ (_ :: unit). True)"
  shows "sel4_memory example {Agent} example_use (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode) (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) {0} 1
      (\<lambda>_. 1) (\<lambda>_. 3) (\<lambda>_. agent_thread) (\<lambda>_. 1) (\<lambda>_. 9) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) {(2, ())}
      {1} (\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written'')"
    and "\<exists>g h s. kernel_shows ker ((g, Map.empty), Map.empty) s () \<and> (((g, Map.empty), Map.empty), ((h, Map.empty), Map.empty)) \<in> k_does ker (Plat_Suspend 1)
      \<and> \<not> k_stopped ker ((g, Map.empty), Map.empty) 1 \<and> k_stopped ker ((h, Map.empty), Map.empty) 1
      \<and> (g, h) \<in> call_step example example_use monitor_thread (Suspend 3) \<and> snd (fst g) = monitor_at_work (Suspend 3) \<and> s_queue s = (\<lambda>_. [])"
proof -
  let ?c = "Suspend 3"
  let ?g = "((call_context ?c, monitor_at_work ?c), KernelMode, Some (SyscallEvent SysCall))"
  let ?s = "\<lparr>s_running = \<lambda>_. True, s_grants = \<lambda>_ _. None, s_access = \<lambda>_ _. 0, s_contents = \<lambda>_. '''', s_queue = \<lambda>_. [],
      s_inflight = \<lambda>_. []\<rparr> :: 32 word shown"
  have listed: "listed example_use ?c" by (rule example_calls)
  note w = monitor_call_witness[OF listed]
  show planned: "sel4_memory example {Agent} example_use (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode) (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) {0} 1
      (\<lambda>_. 1) (\<lambda>_. 3) (\<lambda>_. agent_thread) (\<lambda>_. 1) (\<lambda>_. 9) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) {(2, ())}
      {1} (\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written'')"
    by (intro sel4_memory.intro sel4_kernel_witness(1) example_pages(1)[OF listed] sel4_memory_axioms.intro) simp_all
  interpret ex: sel4_memory example "{Agent}" example_use monitor_cnode 4 monitor_thread "\<lambda>_ :: unit. 4" "\<lambda>_. agent_cnode"
    "\<lambda>_. 1" "\<lambda>_. 2" "\<lambda>_. 6" "\<lambda>_. tool_endpoint" "{0}" 1 "\<lambda>_. 1" "\<lambda>_. 3" "\<lambda>_. agent_thread"
    "\<lambda>_. 1" "\<lambda>_. 9" "\<lambda>_. Agent" "\<lambda>_ _. 8" "\<lambda>_ _. 0x40000000" "\<lambda>_. tool_page" "\<lambda>_. False" "{(2, ())}"
    "{1}" "\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written''" "\<lambda>_ :: unit. UNIV" asks "\<lambda>_ _ _. True" "\<lambda>_ (_ :: unit). True"
    by (rule planned)
  have ker: "ker = ex.sel4_memory" by (simp add: ker_def)
  obtain tc s where step: "(?g, ((tc, s), UserMode, None)) \<in> library_step example example_use monitor_thread monitor_buffer"
    and before: "st_tcb_at ((=) Running) agent_thread (snd (fst ?g))" and after: "st_tcb_at ((=) Inactive) agent_thread s"
    using suspend_step by blast
  let ?h = "((tc, s), UserMode, None)"
  have carried: "no_vcpu_active (arch_state s1) \<and> carries ?c s1"
    if "(r, s1) \<in> fst (save_registers (call_context ?c) (cur_thread (monitor_at_work ?c)) (monitor_at_work ?c))" for r s1
    using w(4) that by auto
  have uop: "\<exists>uop. (?g, ?h) \<in> Step (ADT_A uop) ()" using step unfolding library_step_def by auto
  have still: "(?g, ?h) \<in> still_step example example_use monitor_thread"
    using carried listed uop unfolding still_step_def by (auto intro!: exI[of _ ?c])
  then have plan: "(?g, ?h) \<in> planned_step example example_use monitor_thread" using still_step_planned by blast
  then have call: "(?g, ?h) \<in> call_step example example_use monitor_thread ?c"
    using carried listed unfolding call_step_def by auto
  have caps: "caps_of_state (monitor_at_work ?c) = caps_of_state agent_at_work" using same_view by (simp add: view_def)
  have held: "ex.threads_held (caps_of_state (monitor_at_work ?c))"
    unfolding ex.threads_held_def by (simp add: caps example_places monitor_slots)
  have place: "ex.in_place ?g Map.empty Map.empty" using example_in_place[OF listed] by simp
  have empty: "ex.caps_in (\<lambda>_ _. None) = Map.empty" by (auto simp: ex.caps_in_def fun_eq_iff)
  have none: "grants_of P (\<lambda>_ _. None) = (\<lambda>_ _. None)" for P :: "32 word \<Rightarrow> bool" by (simp add: grants_of_def fun_eq_iff)
  have pages: "ex.pages_in_place ?g (\<lambda>_ _. 0)" using example_pages(2)[OF listed, of 2] by simp
  have "stops_part ex.sel4_memory ((?g, Map.empty), Map.empty) ?s ()" unfolding ex.first_parts ex.shown_parts by simp
  moreover have "tools_part ex.sel4_memory ((?g, Map.empty), Map.empty) ?s ()"
    unfolding ex.first_parts ex.shown_parts ex.shows_tools_def using place held by (simp add: none empty)
  moreover have "Agentic_Kernel_View.memory_part ex.sel4_memory ((?g, Map.empty), Map.empty) ?s ()"
  proof -
    have "ex.full_access (\<lambda>_ _. 0) Map.empty = (\<lambda>_ _. 0)" by (simp add: ex.full_access_def ex.store_rights_def fun_eq_iff)
    then show ?thesis unfolding ex.memory_part_shown using pages by (simp add: ex.held_as_def)
  qed
  moreover have "contents_part ex.sel4_memory ((?g, Map.empty), Map.empty) ?s ()"
  proof -
    have "tool_page + ucast i \<notin> auth_ipc_buffers (monitor_at_work ?c) t" for i :: "12 word" and t
      using example_out_of_reach[OF example_page_apart[of i]] unfolding example_buffers out_of_reach_def by blast
    then have "ex.hidden (monitor_at_work ?c)" unfolding ex.hidden_def using w(1) by blast
    moreover have "ex.page_bytes (monitor_at_work ?c) x = (\<lambda>_. 0)" for x
      unfolding ex.page_bytes_def using example_bytes by (simp only:)
    ultimately show ?thesis unfolding contents_part_def ex.sel4_memory_def ex.shows_contents_def by simp
  qed
  moreover have "messages_part ex.sel4_memory ((?g, Map.empty), Map.empty) ?s ()" "told_part ex.sel4_memory ((?g, Map.empty), Map.empty) ?s ()"
    unfolding messages_part_def told_part_def ex.sel4_memory_def by simp_all
  ultimately have fits: "kernel_shows ker ((?g, Map.empty), Map.empty) ?s ()" unfolding ker kernel_shows_def by blast
  have "((?g, Map.empty), (?h, Map.empty)) \<in> ex.thread_does ?c" unfolding ex.thread_does_def using call by blast
  then have a: "((?g, Map.empty), (?h, Map.empty)) \<in> ex.sel4_does (Plat_Suspend 1)" by simp
  have b: "(?g, ?h) \<in> ex.still" using still by blast
  have "(?g, ?h) \<in> ex.leaving {}" unfolding ex.leaving_def using plan by simp
  then have "(?g, ?h) \<in> ex.contents_run (Plat_Suspend 1)" by auto
  then have does: "(((?g, Map.empty), Map.empty), ((?h, Map.empty), Map.empty)) \<in> k_does ker (Plat_Suspend 1)"
    unfolding ker ex.sel4_memory_def ex.memory_does_def using a b by simp
  have "\<not> k_stopped ker ((?g, Map.empty), Map.empty) 1" "k_stopped ker ((?h, Map.empty), Map.empty) 1"
    unfolding ker ex.sel4_memory_def ex.sel4_def using before after by (auto simp: stopped_def states_def pred_tcb_at_def obj_at_def get_tcb_def)
  moreover have "snd (fst ?g) = monitor_at_work ?c" "s_queue ?s = (\<lambda>_. [])" by simp_all
  ultimately show "\<exists>g h s. kernel_shows ker ((g, Map.empty), Map.empty) s () \<and> (((g, Map.empty), Map.empty), ((h, Map.empty), Map.empty)) \<in> k_does ker (Plat_Suspend 1)
      \<and> \<not> k_stopped ker ((g, Map.empty), Map.empty) 1 \<and> k_stopped ker ((h, Map.empty), Map.empty) 1
      \<and> (g, h) \<in> call_step example example_use monitor_thread ?c \<and> snd (fst g) = monitor_at_work ?c \<and> s_queue s = (\<lambda>_. [])"
    using fits does call by blast
qed

end

end
