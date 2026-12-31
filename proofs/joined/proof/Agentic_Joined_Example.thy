(*
 * An example that meets every hypothesis of sel4_confidentiality, with a run in which the agent takes a step.
 * So the theorem does say something of seL4. The C monitor has set up its table, and seL4 is in a state that shows what the table says.
 *)

theory Agentic_Joined_Example
  imports Agentic_Joined_Covers
begin

section \<open>What the monitor takes for granted at the start\<close>

text \<open>Both domains run, no message waits, nobody has a grant or can reach a buffer, and memory is empty.\<close>

definition at_start :: "32 word shown" where
  "at_start = \<lparr>s_running = \<lambda>_. True, s_grants = \<lambda>_ _. None, s_access = \<lambda>_ _. 0, s_contents = \<lambda>_. '''', s_queue = \<lambda>_. [],
    s_inflight = \<lambda>_. []\<rparr>"

lemma table_boots:
  "\<exists>a. boots (w_sys 2) (w_data '''') a \<and> shown_of (c_plat a) = at_start \<and> told_of a = (\<lambda>_. [], \<lambda>_. [], \<lambda>_. '''')"
proof -
  obtain a where "boots (w_sys 2) (w_data '''') a" using w_boots by blast
  then obtain r t where a: "zeroed w_cfg w_mon t_state" "rows_ok t_state t_rows 2" "can_end (agentic_set_up' w_mon 2 t_rows 2 1) t_state r t" "r \<noteq> 0"
    unfolding boots_def c_starts_def w_sys_def system.simps by blast
  let ?ps = "\<lparr>plat_ok = True, plat_can_stop = True, plat_running = \<lambda>_. True, plat_contents = \<lambda>_. '''', plat_queue = \<lambda>_. [],
      plat_inflight = \<lambda>_. [], plat_access = \<lambda>_ _. 0, plat_caps = \<lambda>_ _. None\<rparr>"
  let ?a = "\<lparr>c_mem = put_plat ?ps t, c_seen = \<lambda>_. [], c_recv = \<lambda>_. [],
      c_resp = \<lambda>x. if \<exists>i < unat (2 :: 32 word). x = c_obj_name w_cfg (of_nat i) then v_response (w_data '''') x else ''''\<rparr>"
  have "ready_table 2 (row t_state t_rows) 2 ?ps" unfolding ready_table_def by simp
  moreover have "\<forall>i < unat (2 :: 32 word). plat_contents ?ps (of_nat i) = v_contents (w_data '''') (c_obj_name w_cfg (of_nat i))"
    by (simp add: w_data_def)
  ultimately have "boots (w_sys 2) (w_data '''') ?a" using a unfolding boots_def c_starts_def w_sys_def system.simps by fastforce
  moreover have "shown_of (c_plat ?a) = at_start" by (simp add: shown_of_def at_start_def)
  moreover have "told_of ?a = (\<lambda>_. [], \<lambda>_. [], \<lambda>_. '''')" by (simp add: told_of_def w_data_def fun_eq_iff)
  ultimately show ?thesis by blast
qed

lemma table_tight: "tight_config (config_of (w_sys 2))"
  unfolding w_config_of tight_config_def open_sanitisers_def covering_buffers_def by (auto simp: w_config_def split: if_splits)

section \<open>seL4 in a state that shows this\<close>

text \<open>
  The example of \<open>programs_witness\<close>, with the numbers that the monitor's table has: object 0 is the buffer, object 1 is the sanitiser,
  which the kernel sees as a tool with an endpoint, and the agent is domain 0. Domain 1 serves both objects.
\<close>

context Arch
begin

abbreviation "example_kernel said \<equiv> sel4_served.sel4_served example {Agent} example_use monitor_cnode 4 monitor_thread (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode)
    (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) (\<lambda>_. tool_endpoint) {1} 1 (\<lambda>_. 0) (\<lambda>_. 3) (\<lambda>_. agent_thread)
    (\<lambda>_. 1) (\<lambda>_. 9) (\<lambda>_. Agent) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) (\<lambda>_. False) {(0, ())}
    {} (\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written'') {} (\<lambda>_. c_pd_name w_cfg 0) said"

lemma example_served:
  "sel4_served example {Agent} example_use (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode) (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) (\<lambda>_. tool_endpoint) {1} 1
    (\<lambda>_. 0) (\<lambda>_. 3) (\<lambda>_. agent_thread) (\<lambda>_. 1) (\<lambda>_. 9) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) {(0, ())}
    {} (\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written'') {} (\<lambda>_. c_pd_name w_cfg 0)"
proof -
  have grants: "grant_slots_planned {Agent} example_use (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode) (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) {1} 1"
    by unfold_locales (simp_all add: example_use_def inj_on_def)
  have kernel: "sel4_kernel example {Agent} example_use (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode) (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) {1} 1
      (\<lambda>_. 0) (\<lambda>_. 3) (\<lambda>_. agent_thread)"
    by (rule sel4_kernel.intro[OF grants], unfold_locales) (simp_all add: example_use_def inj_on_def)
  have listed: "listed example_use (Suspend 3)" by (rule example_calls)
  have "sel4_memory example {Agent} example_use (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode) (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) {1} 1
      (\<lambda>_. 0) (\<lambda>_. 3) (\<lambda>_. agent_thread) (\<lambda>_. 1) (\<lambda>_. 9) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) {(0, ())}
      {} (\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written'')"
    by (intro sel4_memory.intro kernel example_pages(1)[OF listed] sel4_memory_axioms.intro) simp_all
  then show ?thesis by (intro sel4_served.intro sel4_served_axioms.intro) simp_all
qed

text \<open>The agent is about to run. \<open>programs_witness\<close> has the same state, with other numbers for the objects.\<close>

lemma example_stands:
  fixes told :: told and tc :: user_context
  defines "g \<equiv> ((tc, agent_at_work), UserMode, None)"
  shows "kernel_shows (example_kernel said) (((g, Map.empty), Map.empty), (\<lambda>_. []), told) at_start told"
    and "\<exists>g'. (g, g') \<in> sel4_memory.small_steps example {Agent} (\<lambda>_ :: unit. agent_thread) (\<lambda>_. tool_page) {(0, ())} UNIV"
proof -
  let ?wording = "\<lambda>f :: 12 word \<Rightarrow> 8 word. if f = (\<lambda>_. 0) then '''' else ''written''"
  interpret ex: sel4_served example "{Agent}" example_use monitor_cnode 4 monitor_thread "\<lambda>_ :: unit. 4" "\<lambda>_. agent_cnode"
    "\<lambda>_. 1" "\<lambda>_. 2" "\<lambda>_. 6" "\<lambda>_. tool_endpoint" "{1}" 1 "\<lambda>_. 0" "\<lambda>_. 3" "\<lambda>_. agent_thread"
    "\<lambda>_. 1" "\<lambda>_. 9" "\<lambda>_. Agent" "\<lambda>_ _. 8" "\<lambda>_ _. 0x40000000" "\<lambda>_. tool_page" "\<lambda>_. False" "{(0, ())}"
    "{}" ?wording "{}" "\<lambda>_. c_pd_name w_cfg 0" said
    by (rule example_served)
  interpret old: sel4_memory example "{Agent}" example_use monitor_cnode 4 monitor_thread "\<lambda>_ :: unit. 4" "\<lambda>_. agent_cnode"
    "\<lambda>_. 1" "\<lambda>_. 2" "\<lambda>_. 6" "\<lambda>_. tool_endpoint" "{0}" 1 "\<lambda>_. 1" "\<lambda>_. 3" "\<lambda>_. agent_thread"
    "\<lambda>_. 1" "\<lambda>_. 9" "\<lambda>_. Agent" "\<lambda>_ _. 8" "\<lambda>_ _. 0x40000000" "\<lambda>_. tool_page" "\<lambda>_. False" "{(2, ())}"
    "{1}" ?wording "\<lambda>_ :: unit. UNIV" "\<lambda>_. {}" "\<lambda>_ _ _. True" "\<lambda>_ (_ :: unit). True"
    by (rule sel4_memory_witness(1))
  note w = programs_witness(1)[of "''''" said tc, folded g_def] and moves = programs_witness(3)[of tc, folded g_def]
  have shown: "old.shows_all (\<lambda>_. '''') said ((g, Map.empty), Map.empty) at_start" using w unfolding at_start_def .
  have empty: "ex.caps_in (\<lambda>_ _. None) = Map.empty" "old.caps_in (\<lambda>_ _. None) = Map.empty" by (auto simp: ex.caps_in_def old.caps_in_def fun_eq_iff)
  have none: "grants_of P (\<lambda>_ _. None) = (\<lambda>_ _. None)" for P :: "32 word \<Rightarrow> bool" by (simp add: grants_of_def fun_eq_iff)
  have access: "ex.full_access (\<lambda>_ _. 0) Map.empty = (\<lambda>_ _. 0)" "old.full_access (\<lambda>_ _. 0) Map.empty = (\<lambda>_ _. 0)"
    by (simp_all add: ex.full_access_def old.full_access_def ex.store_rights_def old.store_rights_def fun_eq_iff)
  have a: "old.in_place g Map.empty Map.empty" "old.threads_held (caps_of_state (snd (fst g)))" "old.pages_in_place g (\<lambda>_ _. 0)"
    "old.hidden (snd (fst g))" "''''  = ?wording (old.page_bytes (snd (fst g)) 2)"
    "old.messages_shown (\<lambda>_. '''') said (snd (fst g)) (\<lambda>_. []) (\<lambda>_. [])" "old.only_by_grant (snd (fst g))"
    using shown unfolding old.shows_all_def old.shows_messages_def old.shows_tools_def old.shows_contents_def at_start_def
    by (simp_all add: none empty access old.objects_def)
  have "ex.in_place g Map.empty Map.empty" using a(1) unfolding ex.in_place_def old.in_place_def ex.tools_held_def old.tools_held_def by simp
  moreover have "ex.threads_held (caps_of_state (snd (fst g)))" using a(2) unfolding ex.threads_held_def old.threads_held_def .
  ultimately have tools: "ex.shows_tools (g, Map.empty) (\<lambda>_ _. None)" unfolding ex.shows_tools_def by (simp add: empty)
  have pages: "ex.pages_in_place g (\<lambda>_ _. 0)"
    using a(3) unfolding ex.pages_in_place_def old.pages_in_place_def ex.placed_def old.placed_def ex.unshared_def old.unshared_def
      ex.space_held_def old.space_held_def ex.frame_held_def old.frame_held_def by simp
  have hid: "ex.hidden (snd (fst g))" using a(4) unfolding ex.hidden_def old.hidden_def ex.objects_def old.objects_def by simp
  have bytes: "?wording (ex.page_bytes (snd (fst g)) x) = ''''" for x using a(5) unfolding ex.page_bytes_def old.page_bytes_def by simp
  have quiet: "\<not> queued (snd (fst g)) x tool_endpoint p r" for x p r using a(6) unfolding old.messages_shown_def by auto
  have only: "ex.only_by_grant (snd (fst g))" using a(7) unfolding ex.only_by_grant_def old.only_by_grant_def ex.call_slot_def old.call_slot_def
      ex.send_slot_def old.send_slot_def ex.keys_def old.keys_def by simp
  let ?k = "((g, Map.empty), Map.empty)"
  have "stops_part ex.sel4_memory ?k at_start ()" unfolding ex.first_parts ex.shown_parts by (simp add: at_start_def)
  moreover have "tools_part ex.sel4_memory ?k at_start ()"
    unfolding ex.first_parts ex.shown_parts using tools by (simp add: at_start_def none)
  moreover have "Agentic_Kernel_View.memory_part ex.sel4_memory ?k at_start ()"
    unfolding ex.memory_part_shown using pages by (simp add: at_start_def ex.held_as_def access)
  moreover have "contents_part ex.sel4_memory ?k at_start ()"
    unfolding contents_part_def ex.sel4_memory_def ex.shows_contents_def using hid bytes by (simp add: at_start_def)
  moreover have "ex.shows_waiting (?k, (\<lambda>_. []), told) (s_queue at_start) (s_inflight at_start)"
    unfolding ex.shows_waiting_def using quiet only by (simp add: ex.messages_shown_def ex.others_cannot_send_def)
  ultimately show "kernel_shows ex.sel4_served (?k, (\<lambda>_. []), told) at_start told"
    unfolding kernel_shows_def ex.served_parts by simp
  obtain g' where "(g, g') \<in> old.small_steps {()}" using moves by blast
  then have "(g, g') \<in> ex.small_steps UNIV"
    unfolding ex.small_steps_def old.small_steps_def ex.domain_steps_def old.domain_steps_def ex.one_page_def old.one_page_def ex.objects_def old.objects_def by auto
  then show "\<exists>g'. (g, g') \<in> ex.small_steps UNIV" by blast
qed

section \<open>The hypotheses hold\<close>

text \<open>
  The agent takes one step, and the run has the event that covers it. It has the same data in both runs, since the pages of this state are
  empty. \<open>kernel_confidentiality_nonvacuous\<close> has longer runs with different secrets, on a kernel that is not seL4.
\<close>

theorem sel4_confidentiality_nonvacuous:
  fixes L :: label and pool :: nat and said :: "(register \<Rightarrow> 64 word) \<Rightarrow> string"
  defines "i \<equiv> w_sys 2" and "v \<equiv> w_data ''''"
  defines "ker \<equiv> sel4_served.c_sel4 example {Agent} example_use monitor_cnode 4 monitor_thread (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode)
    (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) (\<lambda>_. tool_endpoint) {1} 1 (\<lambda>_. 0) (\<lambda>_. 3) (\<lambda>_. agent_thread)
    (\<lambda>_. 1) (\<lambda>_. 9) (\<lambda>_. Agent) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) (\<lambda>_. False) {(0, ())}
    {} (\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written'') {} (\<lambda>_. c_pd_name w_cfg 0) said i"
  shows "tight_config (config_of i)"
    and "\<exists>prog e c k. run_fits (config_of i) (limits_of i pool) prog [e] (see_run (model_of i v)) \<and> real_run i (ker prog) prog [e] v c k"
    and "ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v))"
proof -
  interpret ex: sel4_served example "{Agent}" example_use monitor_cnode 4 monitor_thread "\<lambda>_ :: unit. 4" "\<lambda>_. agent_cnode"
    "\<lambda>_. 1" "\<lambda>_. 2" "\<lambda>_. 6" "\<lambda>_. tool_endpoint" "{1}" 1 "\<lambda>_. 0" "\<lambda>_. 3" "\<lambda>_. agent_thread"
    "\<lambda>_. 1" "\<lambda>_. 9" "\<lambda>_. Agent" "\<lambda>_ _. 8" "\<lambda>_ _. 0x40000000" "\<lambda>_. tool_page" "\<lambda>_. False" "{(0, ())}"
    "{}" "\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written''" "{}" "\<lambda>_. c_pd_name w_cfg 0" said
    by (rule example_served)
  have ker: "ker = ex.c_sel4 i" unfolding ker_def ..
  show "tight_config (config_of i)" unfolding i_def by (rule table_tight)
  show "ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v))" unfolding i_def v_def w_see[OF disjI1, OF refl] by (rule ylow_boot) simp
  have "c_pd_name w_cfg 0 \<noteq> ''d1''" using pd_name_eq[OF w_cfg_ok, of 0 1] unfolding w_names by simp
  then have numbers: "ex.same_numbers i"
    unfolding ex.same_numbers_def i_def w_config_of by (simp add: w_sys_def w_names w_config_def)
  obtain a where a: "boots i v a" "shown_of (c_plat a) = at_start" using table_boots unfolding i_def v_def by blast
  let ?g = "((undefined :: user_context, agent_at_work), UserMode, None)"
  have start: "reached i (ex.c_sel4 i) pool v (\<lambda>_ _ _ _. DIdle) [] a (((?g, Map.empty), Map.empty), (\<lambda>_. []), told_of a) \<and> ex.in_reach (shown_of (c_plat a))"
    by (rule ex.start_covered[OF numbers a(1)]) (simp_all add: a(2) example_stands(1), simp add: at_start_def)
  obtain g' where g': "(?g, g') \<in> ex.small_steps UNIV" using example_stands(2) by blast
  obtain prog e c t where "reached i (ex.c_sel4 i) pool v prog ([] @ [e]) c (((g', Map.empty), Map.empty), (\<lambda>_. []), t)"
    using ex.domain_step_event[OF numbers conjunct1[OF start] conjunct2[OF start] g'] by blast
  from reached_run[OF this[unfolded append_Nil]] show "\<exists>prog e c k. run_fits (config_of i) (limits_of i pool) prog [e] (see_run (model_of i v)) \<and> real_run i (ker prog) prog [e] v c k"
    unfolding ker by (intro exI conjI)
qed

end

end
