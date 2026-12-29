(*
 * THM-18: THM-17 for the C monitor on any kernel that meets the conditions of Agentic_Kernel_View.thy.
 * proofs/integrity/Agentic_Kernel_Shows.thy proves two of them of seL4's abstract specification.
 *)

theory Agentic_C_Kernel
  imports Agentic_seL4.Agentic_Kernel_View Agentic_C_Refinement
begin

setup \<open>Cached_Theory_Simproc.init_thy\<close>

hide_const (open) com.Call

section \<open>Runs of the monitor and the kernel together\<close>

text \<open>What each domain has been told, what each tool has acted on, and what it answers.\<close>

type_synonym told = "seen \<times> (obj_id \<Rightarrow> string list) \<times> (obj_id \<Rightarrow> string)"

definition told_of :: "c_state \<Rightarrow> told" where
  "told_of c = (c_seen c, c_recv c, c_resp c)"

text \<open>
  A step of a domain or a server depends on what its program is given, which includes the taint. Only the
  monitor's own tables hold that, so \<open>k_acts\<close> is told the state of the C proof as well as the event.
\<close>

type_synonym 'k c_kernel = "('k, 32 word, sys_event \<times> c_state, told) kernel"

text \<open>The kernel state \<open>k\<close> shows all that the C proof says of the kernel and the programs in \<open>c\<close>.\<close>

definition stands :: "'k c_kernel \<Rightarrow> 'k \<Rightarrow> c_state \<Rightarrow> bool" where
  "stands ker k c \<longleftrightarrow> kernel_shows ker k (shown_of (c_plat c)) (told_of c)"

text \<open>
  An event, on both sides. In a request, \<open>core.c\<close> makes a list of platform calls, and the kernel carries out each of them.
  At any other event, the kernel lets a domain or a server take a step, and \<open>c_outside\<close> says what it should be.
\<close>

definition real_step :: "system \<Rightarrow> 'k c_kernel \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event \<Rightarrow> c_state \<times> 'k \<Rightarrow> c_state \<times> 'k \<Rightarrow> bool" where
  "real_step i ker prog e = (\<lambda>(c, k) (c', k'). cstep (c_step (i_names i) (i_mon i)) (c_outside (config_of i) (i_names i) (i_mon i) prog) e c c' \<and>
    (if by_monitor e
     then \<exists>cs. shown_of (c_plat c') = fold plat_effect cs (shown_of (c_plat c)) \<and> (k, k') \<in> k_runs ker cs
     else (k, k') \<in> k_acts ker (e, c)))"

definition real_quiet :: "system \<Rightarrow> 'k c_kernel \<Rightarrow> c_state \<times> 'k \<Rightarrow> c_state \<times> 'k \<Rightarrow> bool" where
  "real_quiet i ker = (\<lambda>(c, k) (c', k'). c_silent (i_mon i) c c' \<and> (k, k') \<in> k_quiet ker)"

text \<open>
  The system boots into a kernel state that shows what the monitor's proof takes for granted, and ends in \<open>k\<close> after these events. No
  platform call fails.
\<close>

definition real_run :: "system \<Rightarrow> 'k c_kernel \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event list \<Rightarrow> secrets \<Rightarrow> c_state \<Rightarrow> 'k \<Rightarrow> bool" where
  "real_run i ker prog es v c k \<longleftrightarrow> (\<exists>a h. boots i v a \<and> stands ker h a \<and>
    crun (real_quiet i ker) (real_step i ker prog) (\<lambda>e x y. c_works e (fst x) (fst y)) es (a, h) (c, k))"

text \<open>
  What domains and servers do to memory and messages, and what they are told, is what \<open>Agentic_C_Outside.thy\<close> says. This is
  asked only of states that match one of the model. Other steps change none of it.
\<close>

definition program_parts :: "'k c_kernel \<Rightarrow> 'k \<Rightarrow> c_state \<Rightarrow> bool" where
  "program_parts ker k c \<longleftrightarrow> contents_part ker k (shown_of (c_plat c)) (told_of c) \<and>
    messages_part ker k (shown_of (c_plat c)) (told_of c) \<and> told_part ker k (shown_of (c_plat c)) (told_of c)"

definition programs_follow :: "system \<Rightarrow> 'k c_kernel \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> bool" where
  "programs_follow i ker prog \<longleftrightarrow> (\<forall>c k k'. stands ker k c \<and> (\<exists>x. c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c x) \<longrightarrow>
    ((k, k') \<in> k_quiet ker \<longrightarrow> program_parts ker k' c) \<and>
    (\<forall>e c'. \<not> by_monitor e \<and> c_outside (config_of i) (i_names i) (i_mon i) prog e c c' \<and> (k, k') \<in> k_acts ker (e, c) \<longrightarrow> program_parts ker k' c'))"

section \<open>The kernel shows what the C proof assumes, all along a run\<close>

lemma silent_shows:
  assumes "c_silent m c c'"
  shows "shown_of (c_plat c') = shown_of (c_plat c)" "told_of c' = told_of c"
  using assms unfolding c_silent_def told_of_def by auto

lemma outside_shows:
  assumes "c_outside g cf m prog e c c'"
  shows "s_running (shown_of (c_plat c')) = s_running (shown_of (c_plat c))" "s_grants (shown_of (c_plat c')) = s_grants (shown_of (c_plat c))"
    "s_access (shown_of (c_plat c')) = s_access (shown_of (c_plat c))"
  using c_outside_data[OF assms] unfolding data_only_def shown_of_def by auto

lemma authority_parts:
  assumes "s_running s' = s_running s" "s_grants s' = s_grants s" "s_access s' = s_access s"
  shows "stops_part ker k s' t' = stops_part ker k s t" "tools_part ker k s' t' = tools_part ker k s t" "memory_part ker k s' t' = memory_part ker k s t"
  using assms unfolding stops_part_def tools_part_def memory_part_def by simp_all

lemma step_told: "c_step cf m e c c' \<Longrightarrow> told_of c' = told_of c"
  unfolding c_step_def told_of_def by (auto split: if_splits)

context
  fixes i :: system and ker :: "'k c_kernel" and prog :: "pd_id \<Rightarrow> program"
  assumes follow: "stops_follow ker" "tools_follow ker" "memory_follows ker" "contents_follow ker" "messages_follow ker" "programs_follow i ker prog"
begin

lemma between:
  assumes "kernel_shows ker k s t" "(k, k') \<in> k_quiet ker \<or> (\<exists>e. (k, k') \<in> k_acts ker e)"
  shows "stops_part ker k' s t" "tools_part ker k' s t" "memory_part ker k' s t"
  using follow(1-3) assms unfolding stops_follow_def tools_follow_def memory_follows_def between_calls_def by blast+

lemma stands_quiet:
  assumes "stands ker k c" "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c x" "c_silent (i_mon i) c c'" "(k, k') \<in> k_quiet ker"
  shows "stands ker k' c'"
proof -
  have "program_parts ker k' c" using follow(6) assms(1,2,4) unfolding programs_follow_def by blast
  then show ?thesis using between[OF assms(1)[unfolded stands_def]] assms(4)
    unfolding stands_def silent_shows[OF assms(3)] kernel_shows_def program_parts_def by blast
qed

lemma stands_step:
  assumes st: "stands ker k c" and rel: "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c x"
    and step: "real_step i ker prog e (c, k) (c', k')"
  shows "stands ker k' c'"
proof (cases "by_monitor e")
  case True
  then obtain cs where cs: "shown_of (c_plat c') = fold plat_effect cs (shown_of (c_plat c))" "(k, k') \<in> k_runs ker cs"
    and "c_step (i_names i) (i_mon i) e c c'"
    using step unfolding real_step_def cstep_def by auto
  then have t: "told_of c' = told_of c" by (blast intro: step_told)
  show ?thesis unfolding stands_def cs(1) t by (rule calls_show[OF follow(1-5) st[unfolded stands_def] cs(2)])
next
  case False
  then have out: "c_outside (config_of i) (i_names i) (i_mon i) prog e c c'" and k: "(k, k') \<in> k_acts ker (e, c)"
    using step unfolding real_step_def cstep_def by simp_all
  have "program_parts ker k' c'" using follow(6) st rel out k False unfolding programs_follow_def by blast
  moreover have "stops_part ker k' (shown_of (c_plat c)) (told_of c)" "tools_part ker k' (shown_of (c_plat c)) (told_of c)"
    "memory_part ker k' (shown_of (c_plat c)) (told_of c)"
    using between[OF st[unfolded stands_def]] k by blast+
  ultimately show ?thesis unfolding stands_def kernel_shows_def program_parts_def
      authority_parts[OF outside_shows[OF out], where t' = "told_of c'" and t = "told_of c"] by blast
qed

lemma quiet_run:
  assumes "(real_quiet i ker)\<^sup>*\<^sup>* x y" "stands ker (snd x) (fst x)" "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) (fst x) z"
  shows "stands ker (snd y) (fst y) \<and> c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) (fst y) z \<and> (c_silent (i_mon i))\<^sup>*\<^sup>* (fst x) (fst y)"
  using assms(1)
proof (induction rule: rtranclp_induct)
  case (step y y')
  obtain c k c' k' where y: "y = (c, k)" "y' = (c', k')" by (cases y, cases y')
  have q: "c_silent (i_mon i) c c'" "(k, k') \<in> k_quiet ker" using step.hyps(2) unfolding real_quiet_def y by simp_all
  have IH: "stands ker k c" "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c z" "(c_silent (i_mon i))\<^sup>*\<^sup>* (fst x) c"
    using step.IH unfolding y by simp_all
  show ?case unfolding y fst_conv snd_conv
    using stands_quiet[OF IH(1,2) q] c_silent_step[OF IH(2) q(1)] rtranclp.rtrancl_into_rtrancl[of "c_silent (i_mon i)", OF IH(3) q(1)] by blast
qed (use assms(2,3) in simp)

lemma real_crun:
  assumes "crun (real_quiet i ker) (real_step i ker prog) (\<lambda>e x y. c_works e (fst x) (fst y)) es x y"
    and "stands ker (snd x) (fst x)" "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) (fst x) z"
    and "linked (fst z) (snd z)" "cfg (fst z) = config_of i" "run_fits (config_of i) (limits_of i pool) prog es (see_run z)"
  shows "stands ker (snd y) (fst y) \<and>
    crun (c_silent (i_mon i)) (cstep (c_step (i_names i) (i_mon i)) (c_outside (config_of i) (i_names i) (i_mon i) prog)) c_works es (fst x) (fst y)"
  using assms
proof (induction es arbitrary: x z)
  case Nil
  then show ?case using quiet_run[of x y z] by simp
next
  case (Cons e es)
  obtain s h where z: "z = (s, h)" by (cases z)
  have L: "linked s h" and g: "cfg s = config_of i" using Cons.prems(4,5) by (simp_all add: z)
  obtain a b where a: "(real_quiet i ker)\<^sup>*\<^sup>* x a" and b: "real_step i ker prog e a b" "by_monitor e \<Longrightarrow> c_works e (fst a) (fst b)"
    and rest: "crun (real_quiet i ker) (real_step i ker prog) (\<lambda>e x y. c_works e (fst x) (fst y)) es b y"
    using Cons.prems(1) by auto
  note qa = quiet_run[OF a Cons.prems(2,3)]
  have st: "stands ker (snd b) (fst b)" using stands_step[of "snd a" "fst a" z e "fst b" "snd b"] qa b(1) by simp
  have move: "cstep (c_step (i_names i) (i_mon i)) (c_outside (config_of i) (i_names i) (i_mon i) prog) e (fst a) (fst b)"
    using b(1) unfolding real_step_def by (simp add: case_prod_beta)
  have fit: "fits (config_of i) (limits_of i pool) prog e (see_run z)" using Cons.prems(6) by simp
  have rel: "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) (fst b) (rstep prog e z)"
  proof (cases "by_monitor e")
    case True
    show ?thesis
      using c_monitor_step[of "config_of i" "i_names i" "i_mon i" "i_pds i" "i_count i" "fst a" z pool prog e "fst b"]
        qa True fit move b(2)[OF True] unfolding cstep_def limits_of_def c_works_def by simp
  next
    case False
    then show ?thesis using c_outside_step[of "config_of i" _ _ _ _ "fst a" z e _ prog "fst b"] qa fit move unfolding cstep_def by simp
  qed
  have "run_fits (config_of i) (limits_of i pool) prog es (see_run (rstep prog e z))"
    using Cons.prems(6) rstep_see(1)[OF L, of prog e] by (simp add: z g)
  then have "stands ker (snd y) (fst y) \<and> crun (c_silent (i_mon i)) (cstep (c_step (i_names i) (i_mon i)) (c_outside (config_of i) (i_names i) (i_mon i) prog)) c_works es (fst b) (fst y)"
    using Cons.IH[OF rest st rel] rstep_linked[OF L, of prog e] rstep_see(3)[OF L, of prog e] by (simp add: z g)
  then show ?case using qa move b(2) by auto
qed

theorem real_run_stands:
  assumes run: "real_run i ker prog es v c k" and fits: "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v))"
  shows "stands ker k c \<and> c_run i c_works prog es v c"
proof -
  obtain a h where a: "boots i v a" "stands ker h a"
    and r: "crun (real_quiet i ker) (real_step i ker prog) (\<lambda>e x y. c_works e (fst x) (fst y)) es (a, h) (c, k)"
    using run unfolding real_run_def by blast
  note imp = c_implements[OF a(1)]
  have "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) a (model_of i v)"
    using monitor_implementation.init_rel[OF imp] a(1) unfolding boots_def by blast
  from real_crun[OF r _ _ monitor_implementation.boot_linked[OF imp] monitor_implementation.boot_cfg[OF imp] fits] this a(2)
  show ?thesis using a(1) unfolding c_run_def by simp blast
qed

end

section \<open>THM-18: confidentiality for the C monitor and the kernel together\<close>

text \<open>
  Two runs of the monitor and the kernel, with the same events, in systems that differ only in their secret data. If the kernel meets the six conditions,
  and the hypotheses of THM-17 hold, each final state of the kernel shows what the C proof says of it,
  and all that can be seen at \<open>L\<close> is the same in both.
\<close>

theorem kernel_confidentiality:
  fixes i :: system and ker :: "'k c_kernel" and prog :: "pd_id \<Rightarrow> program" and es :: "sys_event list" and v v' :: secrets
    and c c' :: c_state and k k' :: 'k and L :: label and pool :: nat
  assumes "stops_follow ker" and "tools_follow ker" and "memory_follows ker" and "contents_follow ker" and "messages_follow ker"
    and "programs_follow i ker prog"
    and "tight_config (config_of i)"
    and "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v))"
    and "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v'))"
    and "real_run i ker prog es v c k"
    and "real_run i ker prog es v' c' k'"
    and "ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v'))"
    and "releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))"
  shows "stands ker k c \<and> stands ker k' c' \<and> c_low i L c = c_low i L c'"
proof -
  have r: "stands ker k c \<and> c_run i c_works prog es v c" by (rule real_run_stands[OF assms(1-6,10,8)])
  have r': "stands ker k' c' \<and> c_run i c_works prog es v' c'" by (rule real_run_stands[OF assms(1-6,11,9)])
  show ?thesis using r r' c_monitor_confidentiality[OF assms(7-9) _ _ assms(12,13)] by blast
qed

section \<open>A kernel that meets the conditions, and one that fails each of them\<close>

text \<open>
  The kernel's state is a copy of what the C proof says, and a number that is 0 at first. \<open>mirror i prog 0\<close> meets every
  condition. For \<open>n\<close> from 1 to 6, only the \<open>n\<close>th condition fails: a call or a quiet step changes the number,
  and then the part of the state that the condition is about is wrong.
\<close>

type_synonym mirrored = "(32 word shown \<times> told) \<times> nat"

definition mirror_ok :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "mirror_ok n part f \<longleftrightarrow> (n = part \<longrightarrow> f = 0)"

definition mirror_call :: "nat \<Rightarrow> 32 word plat_call \<Rightarrow> mirrored \<Rightarrow> mirrored" where
  "mirror_call n c = (\<lambda>((s, t), f). ((plat_effect c s, t), if n = 4 \<or> n = 5 then 1 else f))"

definition mirror_rest :: "nat \<Rightarrow> mirrored \<Rightarrow> mirrored" where
  "mirror_rest n = (\<lambda>(st, f). (st, if n \<in> {1, 2, 3, 6} then 1 else f))"

definition mirror_of :: "nat \<Rightarrow> c_state \<Rightarrow> mirrored" where
  "mirror_of f c = ((shown_of (c_plat c), told_of c), f)"

definition mirror :: "system \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> nat \<Rightarrow> mirrored c_kernel" where
  "mirror i prog n = \<lparr>
    k_does = \<lambda>c. {(k, k'). k' = mirror_call n c k},
    k_acts = \<lambda>(e, c). {(k, k'). \<exists>c' f. k = mirror_of f c \<and> k' = mirror_of f c' \<and> c_outside (config_of i) (i_names i) (i_mon i) prog e c c'},
    k_quiet = {(k, k'). k' = mirror_rest n k},
    k_is_tool = \<lambda>x. x \<noteq> 0,
    k_stopped = \<lambda>((s, t), f) d. mirror_ok n 1 f \<and> \<not> s_running s d,
    k_tools = \<lambda>((s, t), f) g. mirror_ok n 2 f \<and> g = grants_of (\<lambda>x. x \<noteq> 0) (s_grants s),
    k_memory = \<lambda>((s, t), f) g. mirror_ok n 3 f \<and> g = grants_of (\<lambda>x. \<not> x \<noteq> 0) (s_grants s),
    k_access = \<lambda>((s, t), f) a. a = s_access s,
    k_contents = \<lambda>((s, t), f) m. mirror_ok n 4 f \<and> mirror_ok n 6 f \<and> m = s_contents s,
    k_waiting = \<lambda>((s, t), f) q w. mirror_ok n 5 f \<and> q = s_queue s \<and> w = s_inflight s,
    k_told = \<lambda>((s, t), f) t'. t' = t\<rparr>"

lemmas part_defs = stops_part_def tools_part_def memory_part_def contents_part_def messages_part_def told_part_def

lemma mirror_parts:
  "stops_part (mirror i prog n) ((s', t'), f) s t \<longleftrightarrow> (\<forall>d. \<not> s_running s d \<longrightarrow> mirror_ok n 1 f \<and> \<not> s_running s' d)"
  "tools_part (mirror i prog n) ((s', t'), f) s t \<longleftrightarrow> mirror_ok n 2 f \<and> grants_of (\<lambda>x. x \<noteq> 0) (s_grants s) = grants_of (\<lambda>x. x \<noteq> 0) (s_grants s')"
  "memory_part (mirror i prog n) ((s', t'), f) s t \<longleftrightarrow> mirror_ok n 3 f \<and>
    grants_of (\<lambda>x. \<not> x \<noteq> 0) (s_grants s) = grants_of (\<lambda>x. \<not> x \<noteq> 0) (s_grants s') \<and> s_access s = s_access s'"
  "contents_part (mirror i prog n) ((s', t'), f) s t \<longleftrightarrow> mirror_ok n 4 f \<and> mirror_ok n 6 f \<and> s_contents s = s_contents s'"
  "messages_part (mirror i prog n) ((s', t'), f) s t \<longleftrightarrow> mirror_ok n 5 f \<and> s_queue s = s_queue s' \<and> s_inflight s = s_inflight s'"
  "told_part (mirror i prog n) ((s', t'), f) s t \<longleftrightarrow> t = t'"
  unfolding part_defs mirror_def by simp_all

lemma grants_split:
  assumes "grants_of P g = grants_of P g'" "grants_of (\<lambda>x. \<not> P x) g = grants_of (\<lambda>x. \<not> P x) g'"
  shows "g = g'"
proof (intro ext)
  fix d k
  have "grants_of P g d k = grants_of P g' d k" "grants_of (\<lambda>x. \<not> P x) g d k = grants_of (\<lambda>x. \<not> P x) g' d k"
    using assms by simp_all
  then show "g d k = g' d k" unfolding grants_of_def by (auto split: option.splits if_splits)
qed

text \<open>What is shown can differ from the copy only in which domains run.\<close>

lemma mirror_shows:
  assumes "kernel_shows (mirror i prog n) ((s', t'), f) s t"
  obtains r where "s = s'\<lparr>s_running := r\<rparr>" "t = t'" "\<And>d. \<not> r d \<Longrightarrow> \<not> s_running s' d" "\<And>part. part \<in> {2..6} \<Longrightarrow> mirror_ok n part f"
proof (rule that[of "s_running s"])
  note a = assms[unfolded kernel_shows_def mirror_parts]
  have "s_grants s = s_grants s'" by (insert a, elim conjE, rule grants_split[where P = "\<lambda>x :: 32 word. x \<noteq> 0"]; assumption)
  then show "s = s'\<lparr>s_running := s_running s\<rparr>" using a by (intro shown.equality) simp_all
  show "mirror_ok n part f" if "part \<in> {2..6}" for part
  proof -
    have "part = 2 \<or> part = 3 \<or> part = 4 \<or> part = 5 \<or> part = 6" using that by auto
    then show ?thesis using a by blast
  qed
qed (use assms[unfolded kernel_shows_def mirror_parts] in blast)+

lemma effect_running:
  "plat_effect c (s\<lparr>s_running := r\<rparr>) = (plat_effect c s)\<lparr>s_running := s_running (plat_effect c (s\<lparr>s_running := r\<rparr>))\<rparr>"
  by (cases c) (simp_all add: set_grant_def set_rights_def set_access_def)

lemma effect_stopped:
  assumes "\<And>d. \<not> r d \<Longrightarrow> \<not> s_running s d" "\<not> s_running (plat_effect c (s\<lparr>s_running := r\<rparr>)) d"
  shows "\<not> s_running (plat_effect c s) d"
  using assms(2) by (cases c) (simp_all add: set_grant_def set_rights_def set_access_def assms(1) split: if_splits)

lemma mirror_after:
  "n \<noteq> 1 \<Longrightarrow> after_calls (mirror i prog n) (stops_part (mirror i prog n))"
  "n \<noteq> 2 \<Longrightarrow> after_calls (mirror i prog n) (tools_part (mirror i prog n))"
  "n \<noteq> 3 \<Longrightarrow> after_calls (mirror i prog n) (memory_part (mirror i prog n))"
  "n \<noteq> 4 \<Longrightarrow> after_calls (mirror i prog n) (contents_part (mirror i prog n))"
  "n \<noteq> 5 \<Longrightarrow> after_calls (mirror i prog n) (messages_part (mirror i prog n))"
  "after_calls (mirror i prog n) (told_part (mirror i prog n))"
proof -
  have *: "after_calls (mirror i prog n) part" if p: "\<And>c s t f r. (\<And>d. \<not> r d \<Longrightarrow> \<not> s_running s d) \<Longrightarrow> mirror_ok n 6 f \<Longrightarrow>
      part ((plat_effect c s, t), if n = 4 \<or> n = 5 then 1 else f) (plat_effect c (s\<lparr>s_running := r\<rparr>)) t" for part
    unfolding after_calls_def
  proof (intro allI impI, elim conjE)
    fix c k k' s t assume a: "kernel_shows (mirror i prog n) k s t" "(k, k') \<in> k_does (mirror i prog n) c"
    obtain s' t' f where k: "k = ((s', t'), f)" by (metis surj_pair)
    have k': "k' = ((plat_effect c s', t'), if n = 4 \<or> n = 5 then 1 else f)" using a(2) unfolding mirror_def k by (simp add: mirror_call_def)
    obtain r where r: "s = s'\<lparr>s_running := r\<rparr>" "t = t'" "\<And>d. \<not> r d \<Longrightarrow> \<not> s_running s' d" "\<And>part. part \<in> {2..6} \<Longrightarrow> mirror_ok n part f"
      by (rule mirror_shows[OF a(1)[unfolded k]]) (rule that; assumption)
    show "part k' (plat_effect c s) t" unfolding k' r(1,2) by (rule p[OF r(3)]) (simp_all add: r(4))
  qed
  have e: "s_grants (plat_effect c (s\<lparr>s_running := r\<rparr>)) = s_grants (plat_effect c s)" "s_access (plat_effect c (s\<lparr>s_running := r\<rparr>)) = s_access (plat_effect c s)"
    "s_contents (plat_effect c (s\<lparr>s_running := r\<rparr>)) = s_contents (plat_effect c s)" "s_queue (plat_effect c (s\<lparr>s_running := r\<rparr>)) = s_queue (plat_effect c s)"
    "s_inflight (plat_effect c (s\<lparr>s_running := r\<rparr>)) = s_inflight (plat_effect c s)" for c r and s :: "32 word shown"
    by (subst effect_running, simp)+
  show "n \<noteq> 1 \<Longrightarrow> after_calls (mirror i prog n) (stops_part (mirror i prog n))"
  proof (rule *, unfold mirror_parts, intro allI impI conjI)
    fix c s f r d assume n: "n \<noteq> 1" and r: "\<And>d. \<not> r d \<Longrightarrow> \<not> s_running s d"
      and d: "\<not> s_running (plat_effect c (s\<lparr>s_running := r\<rparr>)) d"
    show "\<not> s_running (plat_effect c s) d" by (rule effect_stopped[OF r d])
  qed (simp add: mirror_ok_def)
  show "n \<noteq> 2 \<Longrightarrow> after_calls (mirror i prog n) (tools_part (mirror i prog n))"
    "n \<noteq> 3 \<Longrightarrow> after_calls (mirror i prog n) (memory_part (mirror i prog n))"
    "n \<noteq> 4 \<Longrightarrow> after_calls (mirror i prog n) (contents_part (mirror i prog n))"
    "n \<noteq> 5 \<Longrightarrow> after_calls (mirror i prog n) (messages_part (mirror i prog n))"
    "after_calls (mirror i prog n) (told_part (mirror i prog n))"
    by (rule *; unfold mirror_parts e; simp add: mirror_ok_def)+
qed

lemma mirror_between:
  "n \<noteq> 1 \<Longrightarrow> between_calls (mirror i prog n) (stops_part (mirror i prog n))"
  "n \<noteq> 2 \<Longrightarrow> between_calls (mirror i prog n) (tools_part (mirror i prog n))"
  "n \<noteq> 3 \<Longrightarrow> between_calls (mirror i prog n) (memory_part (mirror i prog n))"
proof -
  have *: "between_calls (mirror i prog n) part" if p: "\<And>s s' t t' f r. s_running s' = s_running s \<Longrightarrow> s_grants s' = s_grants s \<Longrightarrow> s_access s' = s_access s \<Longrightarrow>
      (\<And>d. \<not> r d \<Longrightarrow> \<not> s_running s d) \<Longrightarrow> part ((s', t'), f) (s\<lparr>s_running := r\<rparr>) t" for part
    unfolding between_calls_def
  proof (intro allI impI, elim conjE)
    fix k k' s t assume a: "kernel_shows (mirror i prog n) k s t" and step: "(k, k') \<in> k_quiet (mirror i prog n) \<or> (\<exists>e. (k, k') \<in> k_acts (mirror i prog n) e)"
    obtain s' t' f where k: "k = ((s', t'), f)" by (metis surj_pair)
    obtain s'' t'' f' where k': "k' = ((s'', t''), f')" by (metis surj_pair)
    have same: "s_running s'' = s_running s' \<and> s_grants s'' = s_grants s' \<and> s_access s'' = s_access s'"
      using step outside_shows unfolding mirror_def k k' by (fastforce simp: mirror_rest_def mirror_of_def)
    obtain r where r: "s = s'\<lparr>s_running := r\<rparr>" "t = t'" "\<And>d. \<not> r d \<Longrightarrow> \<not> s_running s' d"
      by (rule mirror_shows[OF a(1)[unfolded k]]) (rule that; assumption)
    show "part k' s t" unfolding k' r(1) using same r(3) by (intro p) blast+
  qed
  show "n \<noteq> 1 \<Longrightarrow> between_calls (mirror i prog n) (stops_part (mirror i prog n))"
    "n \<noteq> 2 \<Longrightarrow> between_calls (mirror i prog n) (tools_part (mirror i prog n))"
    "n \<noteq> 3 \<Longrightarrow> between_calls (mirror i prog n) (memory_part (mirror i prog n))"
    by (rule *; unfold mirror_parts; simp add: mirror_ok_def)+
qed

theorem mirror_follows:
  "n \<noteq> 1 \<Longrightarrow> stops_follow (mirror i prog n)" "n \<noteq> 2 \<Longrightarrow> tools_follow (mirror i prog n)" "n \<noteq> 3 \<Longrightarrow> memory_follows (mirror i prog n)"
  "n \<noteq> 4 \<Longrightarrow> contents_follow (mirror i prog n)" "n \<noteq> 5 \<Longrightarrow> messages_follow (mirror i prog n)" "n \<noteq> 6 \<Longrightarrow> programs_follow i (mirror i prog n) prog"
proof -
  show "programs_follow i (mirror i prog n) prog" if n: "n \<noteq> 6"
    unfolding programs_follow_def
  proof (intro allI impI, elim conjE, intro conjI allI impI)
    fix c k k' assume st: "stands (mirror i prog n) k c"
    obtain s' t' f where k: "k = ((s', t'), f)" by (metis surj_pair)
    obtain r where s: "shown_of (c_plat c) = s'\<lparr>s_running := r\<rparr>" "told_of c = t'" and ok: "\<And>part. part \<in> {2..6} \<Longrightarrow> mirror_ok n part f"
      by (rule mirror_shows[OF st[unfolded k stands_def]]) (rule that; assumption)
    show "program_parts (mirror i prog n) k' c" if "(k, k') \<in> k_quiet (mirror i prog n)"
    proof -
      have k': "k' = ((s', t'), if n \<in> {1, 2, 3, 6} then 1 else f)" using that unfolding mirror_def k by (simp add: mirror_rest_def)
      show ?thesis using ok[of 4] ok[of 5] n unfolding program_parts_def s k' mirror_parts by (auto simp: mirror_ok_def)
    qed
    show "program_parts (mirror i prog n) k' c'"
      if a: "\<not> by_monitor e \<and> c_outside (config_of i) (i_names i) (i_mon i) prog e c c' \<and> (k, k') \<in> k_acts (mirror i prog n) (e, c)" for e c'
    proof -
      have "\<exists>c'' f. k = mirror_of f c \<and> k' = mirror_of f c'' \<and> c_outside (config_of i) (i_names i) (i_mon i) prog e c c''"
        using a unfolding mirror_def by simp
      then obtain c'' where c: "k' = mirror_of f c''" "c_outside (config_of i) (i_names i) (i_mon i) prog e c c''" unfolding k mirror_of_def by auto
      have "c'' = c'" using a c(2) unfolding c_outside_def by (auto split: sys_event.splits)
      then show ?thesis using ok[of 4] ok[of 5] ok[of 6] unfolding program_parts_def c(1) mirror_of_def mirror_parts by simp
    qed
  qed
qed (simp_all add: stops_follow_def tools_follow_def memory_follows_def contents_follow_def messages_follow_def mirror_after mirror_between)

lemma mirror_stands: "stands (mirror i prog n) (mirror_of 0 c) c"
  unfolding stands_def mirror_of_def kernel_shows_def mirror_parts by (simp add: mirror_ok_def)

lemma mirror_falls:
  assumes "n \<in> {2..6}"
  shows "\<not> stands (mirror i prog n) (mirror_of 1 c) c"
proof
  assume "stands (mirror i prog n) (mirror_of 1 c) c"
  then show False unfolding stands_def mirror_of_def
    by (rule mirror_shows) (use assms in \<open>auto simp: mirror_ok_def\<close>)
qed

section \<open>Each run of the C monitor is one of the two together\<close>

text \<open>If no call fails, all that a request does to the platform is the effect of some platform calls.\<close>

lemma step_calls:
  assumes "c_step cf m e c c'" "c_works e c c'"
  shows "\<exists>cs. shown_of (c_plat c') = fold plat_effect cs (shown_of (c_plat c))"
proof -
  have "by_calls (c_plat c) (c_plat c')"
  proof -
    consider "c' = c" | r rep s where "can_end (request_call m r) (c_mem c) rep s" "c' = c\<lparr>c_mem := s\<rparr>"
      using assms(1) unfolding c_step_def by (auto split: if_splits)
    then show ?thesis using can_end_fixed unfolding fixed_def by cases auto
  qed
  then show ?thesis using assms(2) unfolding by_calls_def c_works_def by blast
qed

text \<open>A list of calls that changes nothing in the end can always be added.\<close>

lemma idle_calls: "\<exists>cs. cs \<noteq> [] \<and> fold plat_effect cs s = s" for s :: "32 word shown"
proof (cases "s_running s 0")
  case True
  then have "(s_running s)(0 := True) = s_running s" by (simp add: fun_upd_idem_iff)
  then have "fold plat_effect [Plat_Suspend 0, Plat_Resume 0] s = s" by simp
  then show ?thesis by blast
next
  case False
  then have "(s_running s)(0 := False) = s_running s" by (simp add: fun_upd_idem_iff)
  then have "fold plat_effect [Plat_Suspend 0] s = s" by simp
  then show ?thesis by blast
qed

lemma mirror_calls: "(((s, t), f), ((fold plat_effect cs s, t), if n \<in> {4, 5} \<and> cs \<noteq> [] then 1 else f)) \<in> k_runs (mirror i prog n) cs"
proof (induction cs arbitrary: s f)
  case (Cons c cs)
  have "(((s, t), f), ((plat_effect c s, t), if n \<in> {4, 5} then 1 else f)) \<in> k_does (mirror i prog n) c"
    unfolding mirror_def by (simp add: mirror_call_def)
  then show ?case using Cons.IH[of "plat_effect c s" "if n \<in> {4, 5} then 1 else f"] by (auto split: if_splits)
qed simp

lemma mirror_step:
  assumes step: "cstep (c_step (i_names i) (i_mon i)) (c_outside (config_of i) (i_names i) (i_mon i) prog) e a b"
    and works: "by_monitor e \<Longrightarrow> c_works e a b"
  shows "real_step i (mirror i prog n) prog e (a, mirror_of f a) (b, mirror_of (if by_monitor e \<and> n \<in> {4, 5} then 1 else f) b)"
proof (cases "by_monitor e")
  case True
  then have m: "c_step (i_names i) (i_mon i) e a b" using step by (simp add: cstep_def)
  obtain cs where cs: "shown_of (c_plat b) = fold plat_effect cs (shown_of (c_plat a))" using step_calls[OF m works[OF True]] by blast
  obtain ds where ds: "ds \<noteq> []" "fold plat_effect ds (shown_of (c_plat b)) = shown_of (c_plat b)" using idle_calls by blast
  have eq: "fold plat_effect (cs @ ds) (shown_of (c_plat a)) = shown_of (c_plat b)" using cs ds(2) by simp
  have "(mirror_of f a, mirror_of (if n \<in> {4, 5} then 1 else f) b) \<in> k_runs (mirror i prog n) (cs @ ds)"
    using mirror_calls[of "shown_of (c_plat a)" "told_of a" f "cs @ ds" n i prog] ds(1)
    unfolding eq mirror_of_def step_told[OF m] by simp
  then have "\<exists>cs. shown_of (c_plat b) = fold plat_effect cs (shown_of (c_plat a)) \<and>
      (mirror_of f a, mirror_of (if n \<in> {4, 5} then 1 else f) b) \<in> k_runs (mirror i prog n) cs" using eq[symmetric] by blast
  then show ?thesis using step True unfolding real_step_def by simp
next
  case False
  then have "c_outside (config_of i) (i_names i) (i_mon i) prog e a b" using step by (simp add: cstep_def)
  then have "(mirror_of f a, mirror_of f b) \<in> k_acts (mirror i prog n) (e, a)" unfolding mirror_def by auto
  then show ?thesis using step False unfolding real_step_def by simp
qed

lemma mirror_quiet:
  assumes "(c_silent (i_mon i))\<^sup>*\<^sup>* a b" "n \<in> {0, 4, 5}"
  shows "(real_quiet i (mirror i prog n))\<^sup>*\<^sup>* (a, mirror_of f a) (b, mirror_of f b)"
  using assms(1)
proof (induction rule: rtranclp_induct)
  case (step b c)
  have "real_quiet i (mirror i prog n) (b, mirror_of f b) (c, mirror_of f c)"
    using step.hyps(2) assms(2) unfolding real_quiet_def mirror_def
    by (auto simp: mirror_rest_def mirror_of_def silent_shows[OF step.hyps(2)])
  then show ?case by (rule rtranclp.rtrancl_into_rtrancl[OF step.IH])
qed simp

lemma mirror_crun:
  assumes "crun (c_silent (i_mon i)) (cstep (c_step (i_names i) (i_mon i)) (c_outside (config_of i) (i_names i) (i_mon i) prog)) c_works es a c"
    and "n \<in> {0, 4, 5}"
  shows "crun (real_quiet i (mirror i prog n)) (real_step i (mirror i prog n) prog) (\<lambda>e x y. c_works e (fst x) (fst y)) es
    (a, mirror_of f a) (c, mirror_of (if (\<exists>e \<in> set es. by_monitor e) \<and> n \<in> {4, 5} then 1 else f) c)"
  using assms(1)
proof (induction es arbitrary: a f)
  case Nil
  then show ?case using mirror_quiet[OF _ assms(2)] by simp
next
  case (Cons e es)
  let ?step = "cstep (c_step (i_names i) (i_mon i)) (c_outside (config_of i) (i_names i) (i_mon i) prog)"
  obtain a' b where a: "(c_silent (i_mon i))\<^sup>*\<^sup>* a a'" and b: "?step e a' b" "by_monitor e \<longrightarrow> c_works e a' b"
    and rest: "crun (c_silent (i_mon i)) ?step c_works es b c"
    using Cons.prems by auto
  let ?f = "if by_monitor e \<and> n \<in> {4, 5} then 1 else f"
  have f: "(if (\<exists>e \<in> set es. by_monitor e) \<and> n \<in> {4, 5} then 1 else ?f) = (if (\<exists>e \<in> set (e # es). by_monitor e) \<and> n \<in> {4, 5} then 1 else f)" by simp
  have "real_step i (mirror i prog n) prog e (a', mirror_of f a') (b, mirror_of ?f b)" by (rule mirror_step[OF b(1)]) (use b(2) in blast)
  moreover have "by_monitor e \<longrightarrow> c_works e (fst (a', mirror_of f a')) (fst (b, mirror_of ?f b))" using b(2) by simp
  ultimately show ?case unfolding crun.simps(2) using mirror_quiet[OF a assms(2)] Cons.IH[OF rest, of ?f, unfolded f] by blast
qed

lemma mirror_run:
  assumes "c_run i c_works prog es v c" "n \<in> {0, 4, 5}"
  shows "real_run i (mirror i prog n) prog es v c (mirror_of (if (\<exists>e \<in> set es. by_monitor e) \<and> n \<in> {4, 5} then 1 else 0) c)"
  using assms(1) mirror_crun[OF _ assms(2), of i prog es _ c 0] mirror_stands unfolding c_run_def real_run_def by blast

text \<open>With no events, one quiet step breaks the other conditions.\<close>

lemma mirror_idle:
  assumes "boots i v a" "n \<in> {1, 2, 3, 6}"
  shows "real_run i (mirror i prog n) prog [] v a (mirror_of 1 a)"
proof -
  have "c_silent (i_mon i) a a" unfolding c_silent_def by (rule exI[of _ "c_mem a"]) simp
  then have "real_quiet i (mirror i prog n) (a, mirror_of 0 a) (a, mirror_of 1 a)"
    using assms(2) unfolding real_quiet_def mirror_def by (auto simp: mirror_rest_def mirror_of_def)
  then show ?thesis using assms(1) mirror_stands unfolding real_run_def crun.simps by blast
qed

text \<open>Start-up says nothing about a number that stands for no domain, so it can be one that does not run.\<close>

lemma w_boots_stopped: "\<exists>a. boots (w_sys 2) v a \<and> \<not> stands (mirror (w_sys 2) prog 1) (mirror_of 1 a) a"
proof -
  obtain a where "boots (w_sys 2) v a" using w_boots by blast
  then obtain r t ps where a: "zeroed w_cfg w_mon t_state" "rows_ok t_state t_rows 2" "can_end (agentic_set_up' w_mon 2 t_rows 2 1) t_state r t" "r \<noteq> 0"
    "ready_table 2 (row t_state t_rows) 2 ps" "plat_can_stop ps"
    "\<forall>i < unat (2 :: 32 word). plat_contents ps (of_nat i) = v_contents v (c_obj_name w_cfg (of_nat i))"
    unfolding boots_def c_starts_def w_sys_def system.simps by blast
  let ?ps = "ps\<lparr>plat_running := (plat_running ps)(9 := False)\<rparr>"
  let ?a = "\<lparr>c_mem = put_plat ?ps t, c_seen = \<lambda>_. [], c_recv = \<lambda>_. [],
      c_resp = \<lambda>x. if \<exists>i < unat (2 :: 32 word). x = c_obj_name w_cfg (of_nat i) then v_response v x else ''''\<rparr>"
  have "ready_table 2 (row t_state t_rows) 2 ?ps" using a(5) unfolding ready_table_def by (auto simp: word_less_nat_alt)
  moreover have "plat_can_stop ?ps" "\<forall>i < unat (2 :: 32 word). plat_contents ?ps (of_nat i) = v_contents v (c_obj_name w_cfg (of_nat i))"
    using a(6,7) by simp_all
  ultimately have "boots (w_sys 2) v ?a" using a(1-4) unfolding boots_def c_starts_def w_sys_def system.simps by blast
  moreover have "\<not> stands (mirror (w_sys 2) prog 1) (mirror_of 1 ?a) ?a"
  proof
    assume "stands (mirror (w_sys 2) prog 1) (mirror_of 1 ?a) ?a"
    then have "\<not> s_running (shown_of (c_plat ?a)) 9 \<longrightarrow> mirror_ok 1 1 1"
      unfolding stands_def kernel_shows_def mirror_of_def mirror_parts by blast
    then show False by (simp add: shown_of_def mirror_ok_def)
  qed
  ultimately show ?thesis by blast
qed

section \<open>The conditions can be met\<close>

text \<open>The runs of @{thm [source] c_monitor_confidentiality_nonvacuous}. \<open>d1\<close> reads a different secret in each.\<close>

theorem kernel_confidentiality_nonvacuous:
  "\<exists>i (ker :: mirrored c_kernel) L pool prog es v v' c c' k k' p. stops_follow ker \<and> tools_follow ker \<and> memory_follows ker \<and>
    contents_follow ker \<and> messages_follow ker \<and> programs_follow i ker prog \<and> tight_config (config_of i) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v)) \<and>
    run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v')) \<and>
    real_run i ker prog es v c k \<and> real_run i ker prog es v' c' k' \<and>
    ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v')) \<and>
    releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v')) \<and>
    c_seen c p \<noteq> c_seen c' p"
proof -
  obtain i L pool prog es v v' c c' p where w: "tight_config (config_of i)"
    "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v))" "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v'))"
    "c_run i c_works prog es v c" "c_run i c_works prog es v' c'" "ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v'))"
    "releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))" "c_seen c p \<noteq> c_seen c' p"
    using c_monitor_confidentiality_nonvacuous by blast
  have m: "stops_follow (mirror i prog 0)" "tools_follow (mirror i prog 0)" "memory_follows (mirror i prog 0)" "contents_follow (mirror i prog 0)"
    "messages_follow (mirror i prog 0)" "programs_follow i (mirror i prog 0) prog" by (simp_all add: mirror_follows)
  have r: "real_run i (mirror i prog 0) prog es v c (mirror_of 0 c)" "real_run i (mirror i prog 0) prog es v' c' (mirror_of 0 c')"
    using mirror_run[OF w(4), of 0] mirror_run[OF w(5), of 0] by simp_all
  show ?thesis using m w(1-3) r w(6-8) by blast
qed

end
