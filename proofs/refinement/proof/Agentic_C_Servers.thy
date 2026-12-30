(*
 * What a tool server in the C proof can do to buffers and messages, in the words that the proof about seL4
 * uses: server_effect in Agentic_Kernel_View.thy. A server makes no other change. With Agentic_C_Domains.thy, this
 * reduces programs_follow, the sixth condition of THM-18, to one about what a kernel shows.
 *)

theory Agentic_C_Servers
  imports Agentic_C_Domains Agentic_C_Kernel
begin

setup \<open>Cached_Theory_Simproc.init_thy\<close>

section \<open>What a server can do, as the proof about seL4 sees it\<close>

text \<open>\<open>c_fills\<close>: the object \<open>ob\<close> is a buffer of the server of the tool \<open>x\<close>.\<close>

definition c_fills :: "Agentic_Flow_System.config \<Rightarrow> c_cfg \<Rightarrow> obj_id \<Rightarrow> 32 word \<Rightarrow> bool" where
  "c_fills g cf x ob \<longleftrightarrow> g_kind g x = Some Tool \<and> g_kind g (c_obj_name cf ob) = Some Buffer \<and> g_server g x \<noteq> None
     \<and> g_server g (c_obj_name cf ob) = g_server g x"

fun may_fill :: "('n \<Rightarrow> bool) \<Rightarrow> 'n server_act \<Rightarrow> bool" where
  "may_fill F (Fills y _) = F y"
| "may_fill F _ = True"

lemma c_ob_name:
  assumes "c_cfg_ok cf" "obj_cnt (c_mem c) m \<le> 32" "c_ob cf m c x = Some ob"
  shows "c_obj_name cf ob = x"
  by (rule c_ob_cases[OF assms(1,2), of x]) (use assms(3) in simp_all)

theorem c_server_does:
  assumes ok: "c_cfg_ok cf" "obj_cnt (c_mem c) m \<le> 32" and "c_outside g cf m prog (Serve x server) c c'"
  shows "shown_of (c_plat c') = shown_of (c_plat c)
    \<or> (\<exists>ob act. may_fill (c_fills g cf x) act \<and> shown_of (c_plat c') = server_effect ob act (shown_of (c_plat c)) \<and>
        (c_ob cf m c x = Some ob \<or> (\<exists>y t. act = Fills y t)))"
proof -
  define a where "a = server (c_view g cf m c (g_label g x))"
  have c': "c' = srv_does g cf m x a c" using assms(3) unfolding c_outside_def by (simp add: a_def)
  let ?s = "shown_of (c_plat c)"
  have lists: "s_queue ?s = plat_queue (c_plat c)" "s_inflight ?s = plat_inflight (c_plat c)" by (simp_all add: shown_of_def)
  have act: ?thesis if "c_ob cf m c x = Some ob" "may_fill (c_fills g cf x) act" "shown_of (c_plat c') = server_effect ob act ?s" for ob act
    using that by blast
  show ?thesis
  proof (cases a)
    case VTake
    show ?thesis
    proof (cases "c_ob cf m c x")
      case (Some ob)
      show ?thesis by (rule act[OF Some, of Takes_All]) (simp_all add: c' VTake Some shown_after)
    qed (simp add: c' VTake)
  next
    case VReply
    show ?thesis
    proof (cases "c_ob cf m c x")
      case (Some ob)
      show ?thesis by (rule act[OF Some, of Answers_All]) (simp_all add: c' VReply Some shown_after Let_def)
    qed (simp add: c' VReply)
  next
    case (VAnswer b)
    show ?thesis
    proof (cases "c_ob cf m c x")
      case (Some ob)
      show ?thesis
        by (rule act[OF Some, of "Answers b"])
          (simp_all add: c' VAnswer Some shown_after without_first_def first_with_def lists split: option.split)
    qed (simp add: c' VAnswer)
  next
    case (VAccept b)
    show ?thesis
    proof (cases "c_ob cf m c x")
      case (Some ob)
      show ?thesis
        by (rule act[OF Some, of "Takes b"])
          (simp_all add: c' VAccept Some shown_after without_first_def first_with_def lists split: option.split)
    qed (simp add: c' VAccept)
  next
    case (VFill y d)
    show ?thesis
    proof (cases "c_ob cf m c y")
      case (Some ob)
      then have n: "c_obj_name cf ob = y" by (rule c_ob_name[OF ok])
      show ?thesis
      proof (cases "c_fills g cf x ob")
        case True
        then have "shown_of (c_plat c') = server_effect ob (Fills ob d) ?s"
          unfolding c_fills_def n by (simp add: c' VFill Some shown_after)
        moreover have "may_fill (c_fills g cf x) (Fills ob d)" using True by simp
        ultimately show ?thesis by blast
      next
        case False
        then have "c' = c" unfolding c_fills_def n by (auto simp: c' VFill Some)
        then show ?thesis by simp
      qed
    qed (simp add: c' VFill)
  qed (simp add: c')
qed

section \<open>The sixth condition, from what a kernel shows\<close>

text \<open>
  \<open>c_may i c\<close>: the changes that the C proof lets a domain or a server make in the state \<open>c\<close>. \<open>on_c ker\<close> is
  the kernel \<open>ker\<close>, whose steps now belong to an event of the C proof: it makes the change that the C proof has for that event.
\<close>

definition c_may :: "system \<Rightarrow> c_state \<Rightarrow> 32 word shown \<Rightarrow> 32 word shown \<Rightarrow> bool" where
  "c_may i c s s' \<longleftrightarrow> s' = s
    \<or> (\<exists>pd p. domain_changes (c_rules (config_of i) (i_names i) (i_mon i) c pd) pd p s s')
    \<or> (\<exists>x ob act. may_fill (c_fills (config_of i) (i_names i) x) act \<and> s' = server_effect ob act s)"

definition on_c :: "system \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> ('k, 32 word, (32 word, told) change, told) kernel \<Rightarrow> 'k c_kernel" where
  "on_c i prog ker = \<lparr>k_does = k_does ker,
     k_acts = \<lambda>(e, c). \<Union>{k_acts ker (shown_of (c_plat c), told_of c, shown_of (c_plat c'), told_of c') |c'.
       c_outside (config_of i) (i_names i) (i_mon i) prog e c c'},
     k_quiet = k_quiet ker, k_is_tool = k_is_tool ker, k_stopped = k_stopped ker, k_tools = k_tools ker, k_memory = k_memory ker,
     k_access = k_access ker, k_contents = k_contents ker, k_waiting = k_waiting ker, k_told = k_told ker\<rparr>"

lemma on_c_parts:
  "stops_part (on_c i prog ker) = stops_part ker" "tools_part (on_c i prog ker) = tools_part ker"
  "memory_part (on_c i prog ker) = memory_part ker" "contents_part (on_c i prog ker) = contents_part ker"
  "messages_part (on_c i prog ker) = messages_part ker" "told_part (on_c i prog ker) = told_part ker"
  "kernel_shows (on_c i prog ker) = kernel_shows ker"
  unfolding fun_eq_iff kernel_shows_def stops_part_def tools_part_def memory_part_def contents_part_def messages_part_def told_part_def on_c_def
  by simp_all

lemma c_outside_one: "c_outside g cf m prog e c c' \<Longrightarrow> c_outside g cf m prog e c c'' \<Longrightarrow> c'' = c'"
  unfolding c_outside_def by (auto split: sys_event.splits)

lemma outside_may:
  assumes rel: "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c x"
    and "c_outside (config_of i) (i_names i) (i_mon i) prog e c c'"
  shows "c_may i c (shown_of (c_plat c)) (shown_of (c_plat c'))"
proof (cases e)
  case (Ask q)
  then show ?thesis using assms(2) by (simp add: c_outside_def)
next
  case (Go p)
  from c_domain_changes[OF assms(2)[unfolded Go]] show ?thesis unfolding c_may_def by blast
next
  case (Serve y server)
  obtain st where st: "op_state_rel (i_names i) (i_mon i) {} {} (c_mem c) st" "c_cfg_ok (i_names i)"
    by (rule c_relD[OF rel])
  from c_server_does[OF st(2) op_state_relD(8)[OF st(1)] assms(2)[unfolded Serve]] show ?thesis unfolding c_may_def by blast
qed

theorem programs_follow_from_changes:
  assumes "\<And>c x. c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c x \<Longrightarrow> changes_follow (c_may i c) ker"
  shows "programs_follow i (on_c i prog ker) prog"
  unfolding programs_follow_def
proof (intro allI impI, elim conjE exE, intro conjI allI impI)
  fix c k k' x assume st: "stands (on_c i prog ker) k c" and rel: "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c x"
  then have shown: "kernel_shows ker k (shown_of (c_plat c)) (told_of c)" using st unfolding stands_def on_c_parts by blast
  note follow = assms[OF rel, unfolded changes_follow_def, rule_format, OF shown]
  show "program_parts (on_c i prog ker) k' c" if "(k, k') \<in> k_quiet (on_c i prog ker)"
    using conjunct1[OF follow] that unfolding program_parts_def on_c_parts by (simp add: on_c_def)
  show "program_parts (on_c i prog ker) k' c'"
    if a: "\<not> by_monitor e \<and> c_outside (config_of i) (i_names i) (i_mon i) prog e c c' \<and> (k, k') \<in> k_acts (on_c i prog ker) (e, c)" for e c'
  proof -
    obtain c'' where c'': "c_outside (config_of i) (i_names i) (i_mon i) prog e c c''"
      "(k, k') \<in> k_acts ker (shown_of (c_plat c), told_of c, shown_of (c_plat c''), told_of c'')"
      using a unfolding on_c_def by auto
    have "c'' = c'" using c_outside_one c''(1) a by blast
    then show ?thesis using conjunct2[OF follow] outside_may[OF rel c''(1)] c''(2) unfolding program_parts_def on_c_parts by blast
  qed
qed

text \<open>The other five conditions do not mention these steps, except that no step between two calls changes what they are about.\<close>

theorem on_c_follows:
  "stops_follow ker \<Longrightarrow> stops_follow (on_c i prog ker)" "tools_follow ker \<Longrightarrow> tools_follow (on_c i prog ker)"
  "memory_follows ker \<Longrightarrow> memory_follows (on_c i prog ker)" "contents_follow ker \<Longrightarrow> contents_follow (on_c i prog ker)"
  "messages_follow ker \<Longrightarrow> messages_follow (on_c i prog ker)"
proof -
  have after: "after_calls (on_c i prog ker) part = after_calls ker part" for part
    unfolding after_calls_def on_c_parts by (simp add: on_c_def)
  have between: "between_calls ker part \<Longrightarrow> between_calls (on_c i prog ker) part" for part
  proof -
    assume b: "between_calls ker part"
    have "(k, k') \<in> k_quiet ker \<or> (\<exists>e. (k, k') \<in> k_acts ker e)"
      if "(k, k') \<in> k_quiet (on_c i prog ker) \<or> (\<exists>e. (k, k') \<in> k_acts (on_c i prog ker) e)" for k k'
    proof -
      have "\<exists>e. (k, k') \<in> k_acts ker e" if "(k, k') \<in> k_acts (on_c i prog ker) x" for x
      proof -
        obtain e c where x: "x = (e, c)" by (cases x)
        have "(k, k') \<in> \<Union>{k_acts ker (shown_of (c_plat c), told_of c, shown_of (c_plat c'), told_of c') |c'.
            c_outside (config_of i) (i_names i) (i_mon i) prog e c c'}" using that by (simp add: x on_c_def)
        then show ?thesis by blast
      qed
      moreover have "k_quiet (on_c i prog ker) = k_quiet ker" by (simp add: on_c_def)
      ultimately show ?thesis using that by blast
    qed
    then show ?thesis using b unfolding between_calls_def on_c_parts by blast
  qed
  show "stops_follow ker \<Longrightarrow> stops_follow (on_c i prog ker)" "tools_follow ker \<Longrightarrow> tools_follow (on_c i prog ker)"
    "memory_follows ker \<Longrightarrow> memory_follows (on_c i prog ker)" "contents_follow ker \<Longrightarrow> contents_follow (on_c i prog ker)"
    "messages_follow ker \<Longrightarrow> messages_follow (on_c i prog ker)"
    unfolding stops_follow_def tools_follow_def memory_follows_def contents_follow_def messages_follow_def after on_c_parts
    using between by blast+
qed

end
