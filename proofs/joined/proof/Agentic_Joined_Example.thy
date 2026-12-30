(*
 * An example that meets every hypothesis of sel4_confidentiality, so the theorem does say something of
 * seL4. The C monitor has set up its table, and seL4 is in a state that shows what the table says.
 *)

theory Agentic_Joined_Example
  imports Agentic_Joined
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
  The example of \<open>sel4_served_witness\<close>, with the numbers that the monitor's table has: object 0 is the buffer, object 1 is the sanitiser,
  which the kernel sees as a tool with an endpoint, and the agent is domain 1.
\<close>

context Arch
begin

abbreviation "example_kernel said \<equiv> sel4_served.sel4_served example {Agent} example_use monitor_cnode 4 monitor_thread (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode)
    (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) (\<lambda>_. tool_endpoint) {1} 1 (\<lambda>_. 1) (\<lambda>_. 3) (\<lambda>_. agent_thread)
    (\<lambda>_. 1) (\<lambda>_. 9) (\<lambda>_. Agent) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) (\<lambda>_. False) {(0, ())}
    {} (\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written'') {} (\<lambda>_. ''d1'') said"

lemma example_served:
  "sel4_served example {Agent} example_use (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode) (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) (\<lambda>_. tool_endpoint) {1} 1
    (\<lambda>_. 1) (\<lambda>_. 3) (\<lambda>_. agent_thread) (\<lambda>_. 1) (\<lambda>_. 9) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) {(0, ())}
    {} (\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written'') {} (\<lambda>_. ''d1'')"
proof -
  have grants: "grant_slots_planned {Agent} example_use (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode) (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) {1} 1"
    by unfold_locales (simp_all add: example_use_def inj_on_def)
  have kernel: "sel4_kernel example {Agent} example_use (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode) (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) {1} 1
      (\<lambda>_. 1) (\<lambda>_. 3) (\<lambda>_. agent_thread)"
    by (rule sel4_kernel.intro[OF grants], unfold_locales) (simp_all add: example_use_def inj_on_def)
  have listed: "listed example_use (Suspend 3)" by (rule example_calls)
  have "sel4_memory example {Agent} example_use (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode) (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) {1} 1
      (\<lambda>_. 1) (\<lambda>_. 3) (\<lambda>_. agent_thread) (\<lambda>_. 1) (\<lambda>_. 9) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) {(0, ())}
      {} (\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written'')"
    by (intro sel4_memory.intro kernel example_pages(1)[OF listed] sel4_memory_axioms.intro) simp_all
  then show ?thesis by (intro sel4_served.intro sel4_served_axioms.intro) simp_all
qed

lemma example_stands:
  fixes told :: told
  shows "\<exists>k. kernel_shows (example_kernel said) k at_start told"
proof -
  let ?c = "Suspend 3"
  let ?g = "((call_context ?c, monitor_at_work ?c), KernelMode, Some (SyscallEvent SysCall))"
  let ?k = "(((?g, Map.empty), Map.empty), (\<lambda>_. []), told)"
  interpret ex: sel4_served example "{Agent}" example_use monitor_cnode 4 monitor_thread "\<lambda>_ :: unit. 4" "\<lambda>_. agent_cnode"
    "\<lambda>_. 1" "\<lambda>_. 2" "\<lambda>_. 6" "\<lambda>_. tool_endpoint" "{1}" 1 "\<lambda>_. 1" "\<lambda>_. 3" "\<lambda>_. agent_thread"
    "\<lambda>_. 1" "\<lambda>_. 9" "\<lambda>_. Agent" "\<lambda>_ _. 8" "\<lambda>_ _. 0x40000000" "\<lambda>_. tool_page" "\<lambda>_. False" "{(0, ())}"
    "{}" "\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written''" "{}" "\<lambda>_. ''d1''" said
    by (rule example_served)
  interpret old: grant_slots_planned example "{Agent}" example_use monitor_cnode 4 monitor_thread "\<lambda>_ :: unit. 4" "\<lambda>_. agent_cnode"
    "\<lambda>_. 1" "\<lambda>_. 2" "\<lambda>_. 6" "\<lambda>_. tool_endpoint" "{0}" 1 by (rule example_planned)
  have listed: "listed example_use ?c" by (rule example_calls)
  note w = monitor_call_witness[OF listed]
  have view: "Agentic_Monitor_Plan.view (monitor_at_work ?c) = Agentic_Monitor_Plan.view agent_at_work" by (rule same_view)
  have caps: "caps_of_state (monitor_at_work ?c) = caps_of_state agent_at_work" and tcbs: "(\<lambda>p. tcb_at p (monitor_at_work ?c)) = (\<lambda>p. tcb_at p agent_at_work)"
    using view by (simp_all add: Agentic_Monitor_Plan.view_def fun_eq_iff)
  have place: "ex.in_place ?g Map.empty Map.empty"
    using example_in_place[OF listed] unfolding ex.in_place_def old.in_place_def ex.tools_held_def old.tools_held_def by simp
  have held: "ex.threads_held (caps_of_state (monitor_at_work ?c))"
    unfolding ex.threads_held_def by (simp add: caps example_places monitor_slots)
  have empty: "ex.caps_in (\<lambda>_ _. None) = Map.empty" by (auto simp: ex.caps_in_def fun_eq_iff)
  have none: "grants_of P (\<lambda>_ _. None) = (\<lambda>_ _. None)" for P :: "32 word \<Rightarrow> bool" by (simp add: grants_of_def fun_eq_iff)
  have pages: "ex.pages_in_place ?g (\<lambda>_ _. 0)" using example_pages(2)[OF listed, of 0] by simp
  have "stops_part ex.sel4_memory ((?g, Map.empty), Map.empty) at_start ()" unfolding ex.first_parts ex.shown_parts by (simp add: at_start_def)
  moreover have "tools_part ex.sel4_memory ((?g, Map.empty), Map.empty) at_start ()"
    unfolding ex.first_parts ex.shown_parts ex.shows_tools_def using place held by (simp add: at_start_def none empty)
  moreover have "Agentic_Kernel_View.memory_part ex.sel4_memory ((?g, Map.empty), Map.empty) at_start ()"
  proof -
    have "ex.full_access (\<lambda>_ _. 0) Map.empty = (\<lambda>_ _. 0)" by (simp add: ex.full_access_def ex.store_rights_def fun_eq_iff)
    then show ?thesis unfolding ex.memory_part_shown using pages by (simp add: at_start_def ex.held_as_def)
  qed
  moreover have "contents_part ex.sel4_memory ((?g, Map.empty), Map.empty) at_start ()"
  proof -
    have "tool_page + ucast i \<notin> auth_ipc_buffers (monitor_at_work ?c) t" for i :: "12 word" and t
      using example_out_of_reach[OF example_page_apart[of i]] unfolding example_buffers out_of_reach_def by blast
    then have "ex.hidden (monitor_at_work ?c)" unfolding ex.hidden_def using w(1) by blast
    moreover have "ex.page_bytes (monitor_at_work ?c) x = (\<lambda>_. 0)" for x
      unfolding ex.page_bytes_def using example_bytes by (simp only:)
    ultimately show ?thesis unfolding contents_part_def ex.sel4_memory_def ex.shows_contents_def by (simp add: at_start_def)
  qed
  moreover have "ex.shows_waiting ?k (s_queue at_start) (s_inflight at_start)"
  proof -
    have quiet: "\<not> queued (monitor_at_work ?c) x e p r" for x e p r
      unfolding queued_heap by (auto simp: agent_tcb_def monitor_running_def monitor_tcb_def default_tcb_def init_idle_tcb_def
          split: if_split_asm dest!: init_kheap_TCB elim!: heap_cases objects_cases)
    have "ex.only_by_grant agent_at_work" unfolding ex.only_by_grant_def
    proof (intro allI impI, elim conjE)
      fix d q i obj b R assume q: "pasObjectAbs example q = pasObjectAbs example agent_cnode"
        and c: "caps_of_state agent_at_work (q, i) = Some (EndpointCap tool_endpoint b R)"
      have "tool_endpoint \<noteq> endpoint" by (simp add: places)
      then have "q = monitor_cnode" using every_cap[OF c] by (simp add: cap_defs)
      then have False using q by simp
      then show "(q, i) \<in> ex.call_slot ` ex.keys \<union> ex.send_slot ` ex.keys" ..
    qed
    then have "ex.only_by_grant (monitor_at_work ?c)" unfolding ex.only_by_grant_def caps fun_cong[OF tcbs] .
    moreover have "ex.others_cannot_send (monitor_at_work ?c)" unfolding ex.others_cannot_send_def by simp
    ultimately show ?thesis unfolding ex.shows_waiting_def by (simp add: quiet ex.messages_shown_def)
  qed
  ultimately have "kernel_shows ex.sel4_served ?k at_start told"
    unfolding kernel_shows_def ex.served_parts by simp
  then show ?thesis by blast
qed

section \<open>The hypotheses hold\<close>

text \<open>
  The run ends where it starts, before the first request. It has the same data in both runs, since the pages of this state are
  empty. \<open>kernel_confidentiality_nonvacuous\<close> has longer runs with different secrets, on a kernel that is not seL4.
\<close>

theorem sel4_confidentiality_nonvacuous:
  fixes prog :: "pd_id \<Rightarrow> program" and L :: label and pool :: nat and said :: "(register \<Rightarrow> 64 word) \<Rightarrow> string"
  defines "i \<equiv> w_sys 2" and "v \<equiv> w_data ''''"
  defines "ker \<equiv> sel4_served.c_sel4 example {Agent} example_use monitor_cnode 4 monitor_thread (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode)
    (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) (\<lambda>_. tool_endpoint) {1} 1 (\<lambda>_. 1) (\<lambda>_. 3) (\<lambda>_. agent_thread)
    (\<lambda>_. 1) (\<lambda>_. 9) (\<lambda>_. Agent) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) (\<lambda>_. False) {(0, ())}
    {} (\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written'') {} (\<lambda>_. ''d1'') said i prog"
  shows "tight_config (config_of i)" and "run_fits (config_of i) (limits_of i pool) prog [] (see_run (model_of i v))"
    and "\<exists>c k. real_run i ker prog [] v c k"
    and "ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v))"
proof -
  interpret ex: sel4_served example "{Agent}" example_use monitor_cnode 4 monitor_thread "\<lambda>_ :: unit. 4" "\<lambda>_. agent_cnode"
    "\<lambda>_. 1" "\<lambda>_. 2" "\<lambda>_. 6" "\<lambda>_. tool_endpoint" "{1}" 1 "\<lambda>_. 1" "\<lambda>_. 3" "\<lambda>_. agent_thread"
    "\<lambda>_. 1" "\<lambda>_. 9" "\<lambda>_. Agent" "\<lambda>_ _. 8" "\<lambda>_ _. 0x40000000" "\<lambda>_. tool_page" "\<lambda>_. False" "{(0, ())}"
    "{}" "\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written''" "{}" "\<lambda>_. ''d1''" said
    by (rule example_served)
  show "tight_config (config_of i)" unfolding i_def by (rule table_tight)
  show "run_fits (config_of i) (limits_of i pool) prog [] (see_run (model_of i v))" by simp
  show "ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v))" unfolding i_def v_def w_see[OF disjI1, OF refl] by (rule ylow_boot) simp
  obtain a where a: "boots i v a" "shown_of (c_plat a) = at_start" using table_boots unfolding i_def v_def by blast
  obtain k where "kernel_shows ex.sel4_served k at_start (told_of a)" using example_stands by blast
  then have "stands ker k a"
    unfolding stands_def ker_def ex.c_sel4_def on_c_parts a(2) .
  then have "real_run i ker prog [] v a k" unfolding real_run_def crun.simps using a(1) by blast
  then show "\<exists>c k. real_run i ker prog [] v c k" by blast
qed

end

end
