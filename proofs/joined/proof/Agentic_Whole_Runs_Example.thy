(*
 * An example of two runs with different secrets that meets the assumptions of Agentic_Whole_Runs.
 *)

theory Agentic_Whole_Runs_Example
  imports Agentic_Whole_Runs
begin

section \<open>Two secrets\<close>

text \<open>
  The secret is what the server of the buffer \<open>o\<close> will answer. The buffer has the label \<open>l\<close>. In one run the answer is empty, in the other it is not.
  The rest is the start of \<open>sel4_confidentiality_nonvacuous\<close>.
\<close>

definition answers :: "string \<Rightarrow> secrets" where
  "answers r = \<lparr>v_contents = \<lambda>_. '''', v_response = \<lambda>x. if x = ''o'' then r else ''''\<rparr>"

lemma answers_differ: "answers '''' \<noteq> answers ''secret''"
  by (auto simp: answers_def fun_eq_iff)

lemma answers_boot: "\<exists>a. boots (w_sys 2) (answers r) a \<and> shown_of (c_plat a) = at_start"
proof -
  obtain a where "boots (w_sys 2) (answers r) a" using w_boots by blast
  then obtain q t where a: "zeroed w_cfg w_mon t_state" "rows_ok t_state t_rows 2" "can_end (agentic_set_up' w_mon 2 t_rows 2 1) t_state q t" "q \<noteq> 0"
    unfolding boots_def c_starts_def w_sys_def system.simps by blast
  let ?ps = "\<lparr>plat_ok = True, plat_can_stop = True, plat_running = \<lambda>_. True, plat_contents = \<lambda>_. '''', plat_queue = \<lambda>_. [],
      plat_inflight = \<lambda>_. [], plat_access = \<lambda>_ _. 0, plat_caps = \<lambda>_ _. None\<rparr>"
  let ?a = "\<lparr>c_mem = put_plat ?ps t, c_seen = \<lambda>_. [], c_recv = \<lambda>_. [],
      c_resp = \<lambda>x. if \<exists>i < unat (2 :: 32 word). x = c_obj_name w_cfg (of_nat i) then v_response (answers r) x else ''''\<rparr>"
  have "ready_table 2 (row t_state t_rows) 2 ?ps" unfolding ready_table_def by simp
  moreover have "\<forall>i < unat (2 :: 32 word). plat_contents ?ps (of_nat i) = v_contents (answers r) (c_obj_name w_cfg (of_nat i))"
    by (simp add: answers_def)
  ultimately have "boots (w_sys 2) (answers r) ?a" using a unfolding boots_def c_starts_def w_sys_def system.simps by fastforce
  moreover have "shown_of (c_plat ?a) = at_start" by (simp add: shown_of_def at_start_def)
  ultimately show ?thesis by blast
qed

lemma answers_see: "see_run (model_of (w_sys 2) (answers r)) = yboot (\<lambda>_. '''') (\<lambda>x. if x = ''o'' then r else '''')"
proof -
  have o: "obj_field (c_boot w_cfg 1 (row t_state t_rows) (unat (2 :: 32 word)) w_tools (answers r)) '''' o_contents = (\<lambda>_. '''')"
    "obj_field (c_boot w_cfg 1 (row t_state t_rows) (unat (2 :: 32 word)) w_tools (answers r)) '''' o_response = (\<lambda>x. if x = ''o'' then r else '''')"
    by (auto simp: obj_field_def w_objects w_object_def answers_def a_store_def fun_eq_iff)
  have n: "unat (2 :: 32 word) \<le> 32" by simp
  show ?thesis unfolding model_of_def w_sys_def system.simps fst_conv snd_conv
    unfolding booted_linked(2)[OF c_boot_objects(1)[OF w_cfg_ok n] c_boot_badges[OF w_cfg_ok n]] o ..
qed

lemma answers_low: "''l'' \<notin> L \<Longrightarrow> ylow (config_of (w_sys 2)) L (see_run (model_of (w_sys 2) (answers r))) (see_run (model_of (w_sys 2) (answers r')))"
  unfolding answers_see by (rule ylow_boot) (auto simp: w_config_of w_config_def split: if_splits)

section \<open>Two runs that meet the assumptions\<close>

context Arch
begin

text \<open>The agent's program does nothing: it goes on with the same registers and writes nothing.\<close>

definition idles :: user_transition where
  "idles = (\<lambda>_ _ _ (tc, _). ({(None, tc, Map.empty, Map.empty)}, False))"

lemma idles_runs: "\<exists>s'. ((None, tc), s') \<in> fst (do_user_op idles tc agent_at_work)"
  unfolding do_user_op_def idles_def
  by (auto simp: in_monad select_def select_f_def do_machine_op_def user_memory_update_def device_memory_update_def simpler_modify_def split_def)

text \<open>
  The two runs start as a pair, with two different secrets (\<open>answers_differ\<close>), and nobody is in \<open>W\<close>. The agent's domain is within \<open>L\<close>, and \<open>L\<close> does not have
  the label of the secret. The agent's program then runs in both, by the rule \<open>compute\<close>, and still nobody is in \<open>W\<close>. So every assumption of \<open>pair_covered\<close> can
  hold at once. The example does not show a request to the kernel or to the monitor.
\<close>

theorem pair_nonvacuous:
  fixes L :: label and pool :: nat and said :: "(register \<Rightarrow> 64 word) \<Rightarrow> string"
  assumes secret: "''l'' \<notin> L"
  defines "i \<equiv> w_sys 2"
  defines "both \<equiv> sel4_served.pair example {Agent} example_use monitor_cnode 4 monitor_thread (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode)
    (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) (\<lambda>_. tool_endpoint) {1} 1 (\<lambda>_. 0) (\<lambda>_. 3) (\<lambda>_. agent_thread)
    (\<lambda>_. 1) (\<lambda>_. 9) (\<lambda>_. Agent) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) (\<lambda>_. False) {(0, ())}
    {} (\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written'') {} (\<lambda>_. c_pd_name w_cfg 0) said i pool L (answers '''') (answers ''secret'')"
    and "both_step \<equiv> sel4_served.pair_step example {Agent} example_use monitor_cnode 4 monitor_thread (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode)
    (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) (\<lambda>_. tool_endpoint) {1} 1 (\<lambda>_. 0) (\<lambda>_. 3) (\<lambda>_. agent_thread)
    (\<lambda>_. 1) (\<lambda>_. 9) (\<lambda>_. Agent) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) (\<lambda>_. False) {(0, ())}
    {} (\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written'') {} (\<lambda>_. c_pd_name w_cfg 0) said i"
    and "low \<equiv> sel4_served.low_domains (\<lambda>_ :: unit. c_pd_name w_cfg 0) i L"
    and "mapped \<equiv> sel4_served.reads_mapped (\<lambda>_ :: unit. 0) {(0, ())} {}"
  shows "sel4_served.same_numbers {1} (\<lambda>_ :: unit. 0) {(0, ())} {} (\<lambda>_. c_pd_name w_cfg 0) i" and "tight_config (config_of i)"
    and "\<exists>a a' k k1 t t'. both {} a (k, \<lambda>_. [], t) a' (k, \<lambda>_. [], t') \<and> low a = {()}
      \<and> (\<forall>d \<in> low a. mapped (shown_of (c_plat a)) d \<and> mapped (shown_of (c_plat a')) d)
      \<and> both_step (low a) (sel4_served.low_tools i L) ((k, \<lambda>_. []), (k, \<lambda>_. []), {}) ((k1, \<lambda>_. []), (k1, \<lambda>_. []), {})"
proof -
  interpret ex: sel4_served example "{Agent}" example_use monitor_cnode 4 monitor_thread "\<lambda>_ :: unit. 4" "\<lambda>_. agent_cnode"
    "\<lambda>_. 1" "\<lambda>_. 2" "\<lambda>_. 6" "\<lambda>_. tool_endpoint" "{1}" 1 "\<lambda>_. 0" "\<lambda>_. 3" "\<lambda>_. agent_thread"
    "\<lambda>_. 1" "\<lambda>_. 9" "\<lambda>_. Agent" "\<lambda>_ _. 8" "\<lambda>_ _. 0x40000000" "\<lambda>_. tool_page" "\<lambda>_. False" "{(0, ())}"
    "{}" "\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written''" "{}" "\<lambda>_. c_pd_name w_cfg 0" said
    by (rule example_served)
  have "c_pd_name w_cfg 0 \<noteq> ''d1''" using pd_name_eq[OF w_cfg_ok, of 0 1] unfolding w_names by simp
  then show numbers: "ex.same_numbers i"
    unfolding ex.same_numbers_def i_def w_config_of by (simp add: w_sys_def w_names w_config_def)
  show tight: "tight_config (config_of i)" unfolding i_def by (rule table_tight)
  obtain a where a: "boots i (answers '''') a" "shown_of (c_plat a) = at_start" using answers_boot unfolding i_def by blast
  obtain a' where a': "boots i (answers ''secret'') a'" "shown_of (c_plat a') = at_start" using answers_boot unfolding i_def by blast
  let ?g = "((undefined :: user_context, agent_at_work), UserMode, None)"
  let ?k = "((?g, Map.empty), Map.empty)"
  have seen: "kernel_shows ex.sel4_served (?k, (\<lambda>_. []), t) (shown_of (c_plat a)) t" "kernel_shows ex.sel4_served (?k, (\<lambda>_. []), t) (shown_of (c_plat a')) t" for t :: told
    by (simp_all add: a(2) a'(2) example_stands(1))
  have none: "s_grants (shown_of (c_plat a)) = (\<lambda>_ _. None)" "s_grants (shown_of (c_plat a')) = (\<lambda>_ _. None)" unfolding a(2) a'(2) by (simp_all add: at_start_def)
  have stands: "stands (ex.c_sel4 i q) (?k, (\<lambda>_. []), told_of a) a" for q
    unfolding stands_def ex.c_sel4_def on_c_parts set_aside_shows ex.looking_parts using seen(1) but_at_refl by blast
  have same: "ex.alike d ?g ?g" for d by (rule ex.alike_refl_low[OF numbers tight stands])
  have pair: "ex.pair i pool L (answers '''') (answers ''secret'') {} a (?k, (\<lambda>_. []), told_of a) a' (?k, (\<lambda>_. []), told_of a')"
    by (rule ex.pair_starts[OF numbers tight a(1) none(1) seen(1) a'(1) none(2) seen(2)])
      (simp_all add: i_def answers_low[OF secret] same)
  obtain x where x: "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) a x" "see_run x = see_run (model_of i (answers ''''))"
    using led_state[OF ex.c_sel4_follows led_start[where kern="ex.c_sel4 i" and pool=pool, OF a(1) none(1) stands]] by metis
  have low: "ex.low_domains i L a = {()}"
    unfolding ex.low_domains_def[OF numbers tight] c_rel_taint[OF x(1)] x(2) unfolding i_def answers_see by (auto simp: yboot_def)
  have mapped: "ex.reads_mapped at_start d" for d unfolding ex.reads_mapped_def by (simp add: at_start_def)
  obtain s' where s': "((None, undefined), s') \<in> fst (do_user_op idles undefined agent_at_work)" using idles_runs by blast
  let ?g1 = "((undefined :: user_context, s'), UserMode, None)"
  have go: "may_go_on example {Agent} ?g" using domains_witness by blast
  have "(?g, ?g1) \<in> Step (ADT_A idles) ()"
    using s' go by (auto simp: ADT_A_def global_automaton_def do_user_op_A_def monad_to_transition_def)
  moreover have "pasObjectAbs example (cur_thread agent_at_work) = Agent" by simp
  ultimately have "(?g, ?g1) \<in> untrusted_step example {Agent}" unfolding untrusted_step_def by auto
  moreover have "ex.one_page ?g ?g1" unfolding ex.one_page_def ex.objects_def by auto
  moreover have "no_vcpu_active (arch_state (snd (fst ?g)))" using domain_changes_witness(3)[where tc=undefined] by simp
  ultimately have step: "(?g, ?g1) \<in> ex.small_steps {()}" unfolding ex.small_steps_def ex.domain_steps_def by auto
  have run: "ex.computes idles () ?g ?g1" unfolding ex.computes_def using step s' go by (auto simp: may_run_def)
  have settled: "ex.settled_program idles" unfolding ex.settled_program_def idles_def by auto
  have "ex.pair_step i {()} X ((?k, \<lambda>_. []), (?k, \<lambda>_. []), {}) ((((?g1, Map.empty), Map.empty), \<lambda>_. []), (((?g1, Map.empty), Map.empty), \<lambda>_. []), {})" for X
    by (rule ex.pair_step.compute[OF _ _ settled run run]) (simp_all add: ex.same_place_too_def ex.wording_tells_def)
  then show "\<exists>a a' k k1 t t'. both {} a (k, \<lambda>_. [], t) a' (k, \<lambda>_. [], t') \<and> low a = {()}
      \<and> (\<forall>d \<in> low a. mapped (shown_of (c_plat a)) d \<and> mapped (shown_of (c_plat a')) d)
      \<and> both_step (low a) (sel4_served.low_tools i L) ((k, \<lambda>_. []), (k, \<lambda>_. []), {}) ((k1, \<lambda>_. []), (k1, \<lambda>_. []), {})"
    unfolding both_def both_step_def low_def mapped_def using pair low mapped a(2) a'(2)
    by (intro exI[of _ a] exI[of _ a'] exI[of _ ?k] exI[of _ "((?g1, Map.empty), Map.empty)"] exI[of _ "told_of a"] exI[of _ "told_of a'"]) simp
qed

end

end
