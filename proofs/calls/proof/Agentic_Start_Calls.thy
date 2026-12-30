(*
 * start.c makes only the kernel calls on the list, and tells the monitor only what fits the plan.
 *)

theory Agentic_Start_Calls
  imports Agentic_seL4_Platform_C.Agentic_Start_C
begin

section \<open>Tables that fit the plan\<close>

text \<open>
  \<open>tables_fit\<close> is what the proof asks of the tables that \<open>agentic_start\<close> points to. Each number in them
  names a slot of the kind that the entry is for, and the pointers are ones that C may use. The tables
  come from the image's description, as the plan does.
\<close>

definition rows :: "'a :: c_type ptr \<Rightarrow> 32 word \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> (addr \<Rightarrow> byte) \<Rightarrow> bool" where
  "rows p n fit m \<longleftrightarrow> (\<forall>i < unat n. c_guard (p +\<^sub>p int i) \<and> fit (h_val m (p +\<^sub>p int i)))"

definition fits_domain :: "(cptr \<Rightarrow> slot_use) \<Rightarrow> agentic_start_domain_C \<Rightarrow> bool" where
  "fits_domain use d \<longleftrightarrow> use (thread_C d) = Thread \<and> (cnode_C d \<noteq> 0 \<longrightarrow> use (cnode_C d) = DomainCNode 64 8)"

definition fits_object :: "(cptr \<Rightarrow> slot_use) \<Rightarrow> agentic_start_object_C \<Rightarrow> bool" where
  "fits_object use ob \<longleftrightarrow>
     (endpoint_C ob \<noteq> 0 \<longrightarrow> use (endpoint_C ob) = Endpoint \<and> use (signal_C ob) = Notification
        \<and> c_guard (PTR(agentic_tool_mailbox_C) (box_C ob)))
   \<and> (view_C ob \<noteq> 0 \<longrightarrow> (\<forall>i. 0 \<le> i \<and> i < 512 \<longrightarrow> c_guard (PTR(64 word) (view_C ob) +\<^sub>p i)))"

definition fits_window :: "(cptr \<Rightarrow> slot_use) \<Rightarrow> agentic_start_window_C \<Rightarrow> bool" where
  "fits_window use w \<longleftrightarrow> (frame_C w \<noteq> 0 \<longrightarrow> use (frame_C w) = Frame \<and> use (vspace_C w) = AddressSpace)"

definition tables_fit :: "(cptr \<Rightarrow> slot_use) \<Rightarrow> agentic_start_C \<Rightarrow> (addr \<Rightarrow> byte) \<Rightarrow> bool" where
  "tables_fit use a m \<longleftrightarrow>
     rows (domains_C a) (domain_count_C a) (fits_domain use) m
   \<and> rows (objects_C a) (object_count_C a) (fits_object use) m
   \<and> rows (setups_C a) (object_count_C a) (\<lambda>_. True) m
   \<and> rows (windows_C a) (window_count_C a) (fits_window use) m
   \<and> (\<forall>i < grant_slot_count_C a. use (first_grant_slot_C a + UCAST(32 \<rightarrow> 64) i) = Spare)
   \<and> use 0 = Unused \<and> use (control_C a) = Control
   \<and> (flags_C a \<noteq> 0 \<longrightarrow> c_guard (PTR(64 word) (flags_C a)))"

section \<open>Events that fit the plan\<close>

text \<open>
  For what the start tells the monitor, \<open>fine\<close> asks for the same as \<open>told\<close> in \<open>Agentic_Platform_Calls\<close>,
  which is where the proof about \<open>platform_sel4.c\<close> begins.
\<close>

fun fine :: "(cptr \<Rightarrow> slot_use) \<Rightarrow> start_event \<Rightarrow> bool" where
  "fine use (Makes c) = listed use c"
| "fine use (Tells_Thread pd tcb) = (tcb \<noteq> 0 \<longrightarrow> use tcb = Thread)"
| "fine use (Tells_CNode pd cnode bits first) = ((cnode \<noteq> 0 \<longrightarrow> use cnode = DomainCNode first bits) \<and> bits < 64)"
| "fine use (Tells_Slot sl) = (use sl = Spare)"
| "fine use (Tells_Endpoint ob ep signal box) =
     (ep \<noteq> 0 \<longrightarrow> use ep = Endpoint \<and> use signal = Notification \<and> c_guard (PTR(agentic_tool_mailbox_C) box))"
| "fine use (Tells_Buffer ob view) =
     (view \<noteq> 0 \<longrightarrow> (\<forall>i. 0 \<le> i \<and> i < 512 \<longrightarrow> c_guard (PTR(64 word) view +\<^sub>p i)))"
| "fine use (Tells_Store ob) = True"
| "fine use (Tells_Frame ob pd frame space vaddr) =
     (frame \<noteq> 0 \<longrightarrow> use frame = Frame \<and> use space = AddressSpace)"
| "fine use (Maps pd ob rights) = True"
| "fine use (Serves e) = False"

context start_global_addresses begin

abbreviation mem :: "globals \<Rightarrow> addr \<Rightarrow> byte" where "mem s \<equiv> hrs_mem (t_hrs_' s)"
abbreviation unused :: "globals \<Rightarrow> addr set" where "unused s \<equiv> stack_free (hrs_htd (t_hrs_' s))"

section \<open>What stays true while the start runs\<close>

text \<open>
  \<open>on_track use b s\<close>: since the state \<open>b\<close>, the start has done only fine things, and the tables have not
  changed. The part of the stack that is free is apart from the tables, so a local variable of a
  function cannot overwrite them.
\<close>

definition on_track :: "(cptr \<Rightarrow> slot_use) \<Rightarrow> globals \<Rightarrow> globals \<Rightarrow> bool" where
  "on_track use b s \<longleftrightarrow> (\<forall>x \<in> tables (start_of b). mem s x = mem b x)
     \<and> tables (start_of b) \<inter> unused s = {}
     \<and> (\<exists>es. phantom_machine_state_' s = phantom_machine_state_' b @ es \<and> list_all (fine use) es)"

lemma same_value:
  assumes "\<forall>x \<in> ptr_span (p :: 'a :: mem_type ptr). m x = m' x"
  shows "h_val m p = h_val m' p"
  unfolding h_val_def using assms by (intro arg_cong[where f=from_bytes] heap_list_h_eq2) (auto simp: intvl_def)

lemma on_track_start [simp]: "on_track use b s \<Longrightarrow> h_val (mem s) agentic_start_' = start_of b"
  unfolding start_of_def by (rule same_value) (auto simp: on_track_def tables_def start_of_def)

lemma table_row: "i < n \<Longrightarrow> ptr_span (p +\<^sub>p uint i) \<subseteq> table p n"
  unfolding table_def uint_nat by (rule UN_upper[of "unat i"]) (simp add: word_less_nat_alt)

lemma row:
  fixes p :: "'a :: mem_type ptr"
  assumes "on_track use b s" "rows p n fit (mem b)" "table p n \<subseteq> tables (start_of b)" "i < n"
  shows "c_guard (p +\<^sub>p uint i)" "h_val (mem s) (p +\<^sub>p uint i) = h_val (mem b) (p +\<^sub>p uint i)" "fit (h_val (mem b) (p +\<^sub>p uint i))"
proof -
  have i: "unat i < unat n" using assms(4) by (simp add: word_less_nat_alt)
  from assms(2) i show "c_guard (p +\<^sub>p uint i)" "fit (h_val (mem b) (p +\<^sub>p uint i))"
    unfolding rows_def by (metis uint_nat)+
  show "h_val (mem s) (p +\<^sub>p uint i) = h_val (mem b) (p +\<^sub>p uint i)"
    using assms(1,3) table_row[OF assms(4), of p] by (intro same_value) (auto simp: on_track_def)
qed

lemma tables_in:
  "table (domains_C a) (domain_count_C a) \<subseteq> tables a" "table (setups_C a) (agentic_start_C.object_count_C a) \<subseteq> tables a"
  "table (agentic_start_C.objects_C a) (agentic_start_C.object_count_C a) \<subseteq> tables a"
  "table (windows_C a) (window_count_C a) \<subseteq> tables a"
  unfolding tables_def by auto

text \<open>A function of another file, or a kernel call, keeps this if what it adds to the list is fine.\<close>

lemma on_track_others:
  assumes "on_track use b s" "others_ran es s t" "list_all (fine use) es"
  shows "on_track use b t"
proof -
  have "start_of s = start_of b" using on_track_start[OF assms(1)] by (simp add: start_of_def)
  with assms show ?thesis unfolding on_track_def others_ran_def by (auto simp: hrs_mem_update)
qed

lemma others_ran_nothing: "others_ran [] s t \<Longrightarrow> on_track use b s \<Longrightarrow> on_track use b t"
  using on_track_others[of use b s "[]" t] by simp

lemma told_or_made:
  "agentic_console_open' page \<bullet> s \<lbrace>\<lambda>Res r t. others_ran [] s t\<rbrace>"
  "agentic_set_up' m pds setups obs labels \<bullet> s \<lbrace>\<lambda>Res r t. others_ran [] s t\<rbrace>"
  "agentic_plat_set_tcb' pd tcb \<bullet> s \<lbrace>\<lambda>Res r t. others_ran [Tells_Thread pd tcb] s t\<rbrace>"
  "agentic_plat_set_cspace' pd cnode bits first \<bullet> s \<lbrace>\<lambda>Res r t. others_ran [Tells_CNode pd cnode bits first] s t\<rbrace>"
  "agentic_plat_add_slot' sl \<bullet> s \<lbrace>\<lambda>Res r t. others_ran [Tells_Slot sl] s t\<rbrace>"
  "agentic_plat_set_endpoint' ob ep signal box \<bullet> s \<lbrace>\<lambda>Res r t. others_ran [Tells_Endpoint ob ep signal (ptr_val box)] s t\<rbrace>"
  "agentic_plat_set_buffer' ob view \<bullet> s \<lbrace>\<lambda>Res r t. others_ran [Tells_Buffer ob (ptr_val view)] s t\<rbrace>"
  "agentic_plat_set_store' ob \<bullet> s \<lbrace>\<lambda>Res r t. others_ran [Tells_Store ob] s t\<rbrace>"
  "agentic_plat_set_frame' ob pd frame space vaddr \<bullet> s \<lbrace>\<lambda>Res r t. others_ran [Tells_Frame ob pd frame space vaddr] s t\<rbrace>"
  "agentic_plat_map' pd ob rights \<bullet> s \<lbrace>\<lambda>Res r t. others_ran [Maps pd ob rights] s t\<rbrace>"
  "agentic_serve' m control \<bullet> s \<lbrace>\<lambda>Res r t. others_ran [Serves control] s t\<rbrace>"
  "seL4_CNode_Copy' root i k source j l r' \<bullet> s \<lbrace>\<lambda>Res r t. others_ran [Makes (Copy root i k source j l (rights_word r'))] s t\<rbrace>"
  unfolding agentic_console_open'_def agentic_set_up'_def agentic_plat_set_tcb'_def agentic_plat_set_cspace'_def
    agentic_plat_add_slot'_def agentic_plat_set_endpoint'_def agentic_plat_set_buffer'_def agentic_plat_set_store'_def
    agentic_plat_set_frame'_def agentic_plat_map'_def agentic_serve'_def seL4_CNode_Copy'_def
  by (auto simp: runs_to_iff)

lemma snapshots_do_nothing [runs_to_vcg]:
  "agentic_snapshot_domains' \<bullet> s \<lbrace>\<lambda>Res r t. t = s\<rbrace>"
  "agentic_snapshot_self' slots \<bullet> s \<lbrace>\<lambda>Res r t. t = s\<rbrace>"
  unfolding agentic_snapshot_domains'_def agentic_snapshot_self'_def by (auto simp: runs_to_iff)

lemma keeps:
  assumes "f \<bullet> s \<lbrace>\<lambda>Res _ t. others_ran [e] s t\<rbrace>" "on_track use b s" "fine use e"
  shows "f \<bullet> s \<lbrace>\<lambda>Res _ t. on_track use b t\<rbrace>"
  using assms(1) by (rule runs_to_weaken) (use assms on_track_others in fastforce)

lemmas told_or_made_on_track = told_or_made(3-10)[THEN keeps] told_or_made(12)[THEN keeps]

text \<open>
  Reading a thread's registers writes to a place that the caller names. A function borrows that place
  on the free part of the stack, for a local variable, and then gives it back.
\<close>

lemma reads_registers:
  assumes "on_track use b s" "c_guard regs" "ptr_span regs \<inter> tables (start_of b) = {}" "use tcb = Thread"
  shows "seL4_TCB_ReadRegisters' tcb 0 flags n regs \<bullet> s \<lbrace>\<lambda>Res r t. on_track use b t\<rbrace>"
proof -
  have "heap_update regs v m x = m x" if "x \<in> tables (start_of b)" for v m x
    unfolding heap_update_def using that assms(3) by (subst heap_update_nmem_same) auto
  with assms show ?thesis
    unfolding seL4_TCB_ReadRegisters'_def on_track_def by (auto simp: runs_to_iff hrs_mem_update)
qed

lemma borrowed:
  fixes f :: "'a :: {mem_type, stack_type} ptr \<Rightarrow> (unit, unit, globals) spec_monad"
  assumes s: "on_track use b s"
    and f: "\<And>p u. c_guard p \<Longrightarrow> ptr_span p \<inter> tables (start_of b) = {} \<Longrightarrow> on_track use b u \<Longrightarrow> f p \<bullet> u \<lbrace>\<lambda>Res _ t. on_track use b t\<rbrace>"
  shows "globals.with_fresh_stack_ptr 1 init f \<bullet> s \<lbrace>\<lambda>Res _ t. on_track use b t\<rbrace>"
  unfolding globals.with_fresh_stack_ptr_def on_exit_def
  apply runs_to_vcg
  subgoal premises p for v d vs bs
  proof -
    have guard: "c_guard v" using p(1) by (rule stack_allocs_cases) simp
    have apart: "ptr_span v \<inter> tables (start_of b) = {}"
      using stack_allocs_stack_subset_stack_free[OF p(1)] s unfolding on_track_def by auto
    have other: "heap_update_list (ptr_val v) bs m x = m x" if "x \<in> tables (start_of b)" "length bs = size_of TYPE('a)" for bs m x
      using that apart by (subst heap_update_nmem_same) auto
    have start: "on_track use b (t_hrs_'_update (hrs_mem_update (heap_update_padding v w (take (size_of TYPE('a)) bs)) \<circ> hrs_htd_update (\<lambda>_. d)) s)" for w
      using s p(4) stack_free_stack_allocs[OF p(1)] unfolding on_track_def heap_update_padding_def
      by (auto simp: hrs_mem_update hrs_htd_update other)
    have end': "on_track use b (t_hrs_'_update (hrs_mem_update (heap_update_list (ptr_val v) bs) \<circ> hrs_htd_update (stack_releases (Suc 0) v)) t)"
      if "on_track use b t" "length bs = size_of TYPE('a)" for t bs
      using that apart stack_free_stack_releases[of "Suc 0" v] guard[unfolded c_guard_def]
      unfolding on_track_def by (auto simp: hrs_mem_update hrs_htd_update other)
    show ?thesis
      by (rule runs_to_weaken[OF f[OF guard apart start]])
        (auto simp: runs_to_iff split: exception_or_result_splits intro!: end' Ex_list_of_length)
  qed
  done

section \<open>What each function does\<close>

text \<open>\<open>ready use b\<close>: the linker placed the two global objects as C asks, and the tables fit the plan.\<close>

definition ready :: "(cptr \<Rightarrow> slot_use) \<Rightarrow> globals \<Rightarrow> bool" where
  "ready use b \<longleftrightarrow> c_guard agentic_start_' \<and> c_guard monitor_' \<and> tables_fit use (start_of b) (mem b)"

lemma readyD:
  assumes "ready use b"
  shows "c_guard agentic_start_'" "c_guard monitor_'"
    "rows (domains_C (start_of b)) (domain_count_C (start_of b)) (fits_domain use) (mem b)"
    "rows (agentic_start_C.objects_C (start_of b)) (agentic_start_C.object_count_C (start_of b)) (fits_object use) (mem b)"
    "rows (setups_C (start_of b)) (agentic_start_C.object_count_C (start_of b)) (\<lambda>_. True) (mem b)"
    "rows (windows_C (start_of b)) (window_count_C (start_of b)) (fits_window use) (mem b)"
    "i < grant_slot_count_C (start_of b) \<Longrightarrow> use (first_grant_slot_C (start_of b) + UCAST(32 \<rightarrow> 64) i) = Spare"
    "use 0 = Unused" "use (control_C (start_of b)) = Control"
    "flags_C (start_of b) \<noteq> 0 \<Longrightarrow> c_guard (PTR(64 word) (flags_C (start_of b)))"
  using assms unfolding ready_def tables_fit_def by blast+

context
  fixes use b
  assumes b: "ready use b"
begin

lemmas domain_row = row[OF _ readyD(3)[OF b] tables_in(1)]
lemmas object_row = row[OF _ readyD(4)[OF b] tables_in(3)]
lemmas setup_row = row[OF _ readyD(5)[OF b] tables_in(2)]
lemmas window_row = row[OF _ readyD(6)[OF b] tables_in(4)]
lemmas other_calls [runs_to_vcg] =
  told_or_made_on_track[where use=use and b=b] reads_registers[where use=use and b=b]

lemma one_more:
  assumes "i < (n :: 'a :: len word)"
  shows "unat n - unat (i + 1) < unat n - unat i"
proof -
  have "Suc (unat i) \<le> unat n" using assms by (simp add: word_less_nat_alt Suc_le_eq)
  also have "\<dots> < 2 ^ LENGTH('a)" by (rule unat_lt2p)
  finally have "Suc (unat i) < 2 ^ LENGTH('a)" .
  with assms show ?thesis by (simp add: word_less_nat_alt unat_word_ariths)
qed

text \<open>Every loop but one goes through a table, from its first row to its last.\<close>

lemma each_row:
  fixes n :: "32 word" and f :: "32 word \<Rightarrow> (unit, 32 word, globals) spec_monad"
  assumes left: "\<And>i t. on_track use b t \<Longrightarrow> C i t \<longleftrightarrow> i < n"
    and s: "on_track use b s"
    and step: "\<And>i t. on_track use b t \<Longrightarrow> i < n \<Longrightarrow> f i \<bullet> t \<lbrace>\<lambda>Res r u. r = i + 1 \<and> on_track use b u\<rbrace>"
    and rest: "\<And>r t. on_track use b t \<Longrightarrow> Q r t"
  shows "whileLoop C f k \<bullet> s \<lbrace>\<lambda>Res r t. Q r t\<rbrace>"
  apply (rule runs_to_whileLoop_res[where I="\<lambda>_ t. on_track use b t" and R="measure (\<lambda>(i, _). unat n - unat i)"])
     apply (rule runs_to_weaken[OF step])
       apply (auto simp: s left one_more rest)
  done

lemma has_labels_on_track [runs_to_vcg]:
  "on_track use b s \<Longrightarrow> has_labels' \<bullet> s \<lbrace>\<lambda>Res r t. t = s\<rbrace>"
  unfolding has_labels'_def
  apply runs_to_vcg
  using readyD[OF b] by auto

lemma name_capabilities_on_track [runs_to_vcg]:
  assumes s: "on_track use b s"
  shows "name_capabilities' \<bullet> s \<lbrace>\<lambda>Res r t. on_track use b t\<rbrace>"
  unfolding name_capabilities'_def
  apply runs_to_vcg
  subgoal by (rule readyD[OF b])
  apply (rule each_row[where n="domain_count_C (start_of b)"])
     apply simp
    apply (rule s)
   subgoal by runs_to_vcg (auto simp: domain_row domain_row(3)[unfolded fits_domain_def] seL4_CapNull_def)
  apply runs_to_vcg
  apply (rule each_row[where n="agentic_start_C.object_count_C (start_of b)"])
     apply simp
    apply assumption
   subgoal by runs_to_vcg (auto simp: object_row setup_row object_row(3)[unfolded fits_object_def] seL4_CapNull_def)
  apply runs_to_vcg
  apply (rule each_row[where n="window_count_C (start_of b)"])
     apply simp
    apply assumption
   subgoal by runs_to_vcg (auto simp: window_row window_row(3)[unfolded fits_window_def])
  apply runs_to_vcg
  apply (rule each_row[where n="grant_slot_count_C (start_of b)"])
     apply simp
    apply assumption
   subgoal by runs_to_vcg (auto simp: readyD(7)[OF b])
  apply runs_to_vcg
  done

lemma count_slots_on_track [runs_to_vcg]:
  assumes s: "on_track use b s"
  shows "count_slots' \<bullet> s \<lbrace>\<lambda>Res r t. on_track use b t\<rbrace>"
  unfolding count_slots'_def seL4_CapRights_new'_def
  apply runs_to_vcg
  subgoal by (rule readyD[OF b])
  apply (rule runs_to_whileLoop_res[where I="\<lambda>_ t. on_track use b t" and R="measure (\<lambda>((_, sl), _). unat (agentic_start_C.slots_C (start_of b)) - unat sl)"])
     apply (clarsimp split: prod.splits)
     apply runs_to_vcg
  using s
      apply (auto simp: one_more readyD(8)[OF b] own_cnode_def seL4_CapInitThreadCNode_def seL4_CapNull_def)
  done

lemma map_for_servers_on_track [runs_to_vcg]:
  assumes s: "on_track use b s"
  shows "map_for_servers' \<bullet> s \<lbrace>\<lambda>Res r t. on_track use b t\<rbrace>"
  unfolding map_for_servers'_def
  apply runs_to_vcg
  subgoal by (rule readyD[OF b])
  apply (rule each_row[where n="window_count_C (start_of b)"])
     apply simp
    apply (rule s)
   apply runs_to_vcg
     apply (auto simp: window_row)
  done

lemma check_nothing_ran_on_track [runs_to_vcg]:
  assumes s: "on_track use b s"
  shows "check_nothing_ran' \<bullet> s \<lbrace>\<lambda>Res r t. on_track use b t\<rbrace>"
  unfolding check_nothing_ran'_def sel4utils_get_instruction_pointer'_def
  apply runs_to_vcg
  subgoal by (rule readyD[OF b])
  apply (rule each_row[where n="domain_count_C (start_of b)"])
     apply simp
    apply (rule s)
   apply runs_to_vcg
    apply (simp add: domain_row(1))
   apply (rule runs_to_weaken)
    apply (rule borrowed, assumption)
    apply runs_to_vcg
         apply (auto simp: domain_row domain_row(3)[unfolded fits_domain_def])
  done

end

section \<open>The whole of the start\<close>

text \<open>
  \<open>main\<close> first opens the console and sets up the core. Then it does the above, and it ends by waiting for
  requests, which \<open>Agentic_Serve_Calls\<close> follows. Nothing it does before that is undefined in C.
\<close>

theorem start_makes_listed_calls:
  assumes "ready use s" "tables (start_of s) \<inter> unused s = {}"
  shows "main' \<bullet> s \<lbrace>\<lambda>Res _ t. \<exists>es. phantom_machine_state_' t
     = phantom_machine_state_' s @ es @ [Serves (control_C (start_of s))] \<and> list_all (fine use) es\<rbrace>"
proof -
  have s: "on_track use s s" using assms(2) by (simp add: on_track_def)
  note [runs_to_vcg] = name_capabilities_on_track[OF assms(1)] count_slots_on_track[OF assms(1)]
    map_for_servers_on_track[OF assms(1)] check_nothing_ran_on_track[OF assms(1)] has_labels_on_track[OF assms(1)]
    told_or_made(1,2,11)
  show ?thesis
    unfolding main'_def
    apply runs_to_vcg
    using s others_ran_nothing[of _ _ use s] readyD[OF assms(1)] apply (blast+)[4]
    apply (auto simp: on_track_def others_ran_def)
    done
qed

text \<open>
  There is a state that meets these conditions, with one domain and one slot for grants, and with
  space left for local variables. Where the linker
  puts the two global objects is not fixed in this model, so that part stays a condition.
\<close>

lemma room_for_a_row:
  fixes p :: "agentic_start_C ptr"
  assumes "c_guard p"
  obtains q :: "agentic_start_domain_C ptr" where "c_guard q" "ptr_span q \<inter> ptr_span p = {}"
proof -
  have guard: "c_guard (PTR(agentic_start_domain_C) 0x1000)" "c_guard (PTR(agentic_start_domain_C) 0x2000)"
    by (auto simp: c_guard_def c_null_guard_def ptr_aligned_def align_of_def dest!: intvlD)
      (auto dest!: arg_cong[where f=unat] simp: unat_word_ariths unat_of_nat)
  have "{0x1000..+24} \<inter> ptr_span p = {} \<or> {0x2000..+24} \<inter> ptr_span p = {}"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    then obtain x y where "x \<in> {0x1000..+24}" "x \<in> {ptr_val p..+104}" "y \<in> {0x2000..+24}" "y \<in> {ptr_val p..+104}" by auto
    then obtain i j k l where near: "i < 24" "j < 24" "k < 104" "l < 104"
      and at: "0x1000 + of_nat i = ptr_val p + of_nat k" "0x2000 + of_nat j = ptr_val p + of_nat l"
      by (metis intvlD)
    have "0x2000 + of_nat j + of_nat k = (0x1000 + of_nat i + of_nat l :: 64 word)" using at by (simp add: algebra_simps)
    with near show False by (auto dest!: arg_cong[where f=unat] simp: unat_word_ariths unat_of_nat)
  qed
  with guard that show thesis by fastforce
qed

theorem start_witness:
  assumes "c_guard agentic_start_'" "c_guard monitor_'"
  shows "\<exists>use s. ready use s \<and> unused s = - {0} - tables (start_of s)
     \<and> domain_count_C (start_of s) = 1 \<and> grant_slot_count_C (start_of s) = 1"
proof -
  obtain q :: "agentic_start_domain_C ptr" where q: "c_guard q" "ptr_span q \<inter> ptr_span agentic_start_' = {}"
    using room_for_a_row[OF assms(1)] .
  define use :: "cptr \<Rightarrow> slot_use" where
    "use = (\<lambda>c. if c = 0 then Unused else if c = 5 then Control else if c = 6 then Thread else Spare)"
  define a where "a = agentic_start_C q NULL NULL NULL 1 0 0 5 7 1 0 0 8 2"
  define d where "d = agentic_start_domain_C 6 0 0"
  define m where "m = heap_update q d (heap_update agentic_start_' a (\<lambda>_. 0))"
  let ?S = "- {0} - tables a"
  let ?d = "\<lambda>x. (x \<in> ?S, if x \<in> ?S then list_map (typ_slice_t (typ_uinfo_t TYPE(stack_byte)) 0) else Map.empty)"
  define s where "s = (undefined :: globals)\<lparr>t_hrs_' := (m, ?d)\<rparr>"
  have mem: "mem s = m" by (simp add: s_def hrs_mem_def)
  have "h_val m agentic_start_' = h_val (heap_update agentic_start_' a (\<lambda>_. 0)) agentic_start_'"
    unfolding m_def by (rule same_value) (use q(2) in \<open>auto simp: heap_update_def[of q] intro!: heap_update_nmem_same\<close>)
  then have a: "start_of s = a" by (simp add: start_of_def mem h_val_heap_update)
  have d: "h_val m q = d" by (simp add: m_def h_val_heap_update)
  have "unused s = ?S"
    unfolding stack_free_def root_ptr_valid_def valid_root_footprint_def s_def
    by (auto simp: hrs_htd_def Let_def c_guard_def c_null_guard_def ptr_aligned_def intvl_def)
  moreover have "ready use s"
    unfolding ready_def tables_fit_def rows_def using assms q(1) by (simp add: a mem d a_def) (simp add: use_def d_def fits_domain_def)
  ultimately show ?thesis by (intro exI[of _ use] exI[of _ s]) (simp add: a a_def)
qed

end

end
