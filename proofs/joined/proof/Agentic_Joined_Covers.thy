(*
 * All that programs do on seL4 between two requests is covered by sel4_confidentiality. Any steps of the domains, the tool servers and
 * the monitor's own thread are events of a run that the theorem is about.
 *)

theory Agentic_Joined_Covers
  imports Agentic_Joined
begin

context sel4_served
begin

section \<open>The two sides mean the same by a number\<close>

text \<open>
  \<open>same_numbers i\<close>: the plan for seL4 and the table of the monitor agree about what each number stands for. A shared page belongs to a buffer or a
  store, and each tool or sanitiser has an endpoint. A buffer is not shared with its own server here, because the server's access is not a grant.
\<close>

definition same_numbers :: "system \<Rightarrow> bool" where
  "same_numbers i \<longleftrightarrow> (\<forall>d. num d < i_pds i \<and> c_pd_name (i_names i) (num d) = named d)
     \<and> (\<forall>x \<in> tools. x < i_count i \<and> g_kind (config_of i) (c_obj_name (i_names i) x) \<in> {Some Tool, Some Sanitiser})
     \<and> (\<forall>(x, d) \<in> shared. x < i_count i \<and> (if x \<in> stores then g_kind (config_of i) (c_obj_name (i_names i) x) = Some Store
          else g_kind (config_of i) (c_obj_name (i_names i) x) = Some Buffer \<and> g_server (config_of i) (c_obj_name (i_names i) x) \<noteq> Some (named d)))"

text \<open>\<open>in_reach c\<close>: no grant is in a slot beyond those that the plan for seL4 has.\<close>

definition in_reach :: "32 word shown \<Rightarrow> bool" where
  "in_reach s \<longleftrightarrow> (\<forall>d sl. s_grants s (num d) sl \<noteq> None \<longrightarrow> unat sl \<le> unat most)"

section \<open>What programs do on seL4\<close>

type_synonym ('e) world = "'e sel4_mem \<times> desk"

text \<open>
  A step between two requests, without the record of what programs are told, which is not part of the machine. It is a step
  of a domain, of the monitor's own thread, or of the server of a tool. A server writes only to its own buffers. A program may write to
  several shared pages in one step.
\<close>

definition program_steps :: "system \<Rightarrow> ('d world \<times> 'd world) set" where
  "program_steps i = {((((g, m), h), w), (((g', m'), h'), w')). (g, g') \<in> domain_steps UNIV \<and> m' = m \<and> h' = h \<and> w' = w}
    \<union> {((k, w), (k', w')). ((k, w, ()), (k', w', ())) \<in> monitor_quiet}
    \<union> {((k, w), (k', w')). \<exists>x \<in> tools. \<exists>act. ((k, w, ()), (k', w', ())) \<in> server_does x act
        \<and> may_fill (\<lambda>y. y \<in> objects \<longrightarrow> c_fills (config_of i) (i_names i) (c_obj_name (i_names i) x) y) act}
    \<union> {((k, w), (k', w')). \<exists>x \<in> tools. ((k, w, ()), (k', w', ())) \<in> server_writes x (c_fills (config_of i) (i_names i) (c_obj_name (i_names i) x))}"

lemma told_free:
  "((k, w, ()), (k', w', ())) \<in> server_does x act \<longleftrightarrow> ((k, w, t), (k', w', t')) \<in> server_does x act"
  "((k, w, ()), (k', w', ())) \<in> monitor_quiet \<longleftrightarrow> ((k, w, t), (k', w', t)) \<in> monitor_quiet"
  unfolding server_does_def monitor_quiet_def by (cases k; cases k'; auto)+

lemma shows_all_shown:
  assumes "kernel_shows sel4_served (((g, m), h), w, t) s t'"
  shows "shows_all named said ((g, m), h) s"
proof -
  have parts: "tools_part sel4_served (((g, m), h), w, t) s t'" "Agentic_Kernel_View.memory_part sel4_served (((g, m), h), w, t) s t'"
      "contents_part sel4_served (((g, m), h), w, t) s t'" "messages_part sel4_served (((g, m), h), w, t) s t'"
    using assms unfolding kernel_shows_def by blast+
  have "shows_tools (g, m) (tool_grants s)" by (rule shown_here(2)[OF shown_below[OF served_below[OF assms, unfolded fst_conv]]])
  moreover have "held_as h (s_grants s) \<and> pages_in_place g (full_access (s_access s) h)"
    using parts(2) unfolding served_parts fst_conv memory_part_shown .
  moreover have "shows_contents ((g, m), h) (s_contents s)" using parts(3) unfolding contents_part_def sel4_served_def sel4_memory_def by simp
  ultimately show ?thesis using parts(4) unfolding served_parts shows_waiting_def shows_all_def shows_messages_def by simp
qed

section \<open>Each such step is an event\<close>

lemma server_but_at:
  assumes "but_at Z s r" "x \<notin> Z" shows "but_at Z (server_effect x act s) (server_effect x act r)"
  using assms(2) by (cases act; intro but_atI) (auto simp: but_at_same[OF assms(1)])

lemma aside_but_at:
  assumes "but_at Z s r" "x \<in> Z" "\<And>y t. act \<noteq> Fills y t" shows "but_at Z s (server_effect x act r)"
  using assms(2,3) by (cases act; intro but_atI) (auto simp: but_at_same[OF assms(1)])

context
  fixes i :: system and pool :: nat and v :: secrets
  assumes numbers: "same_numbers i"
begin

abbreviation "get_to \<equiv> reached i (c_sel4 i) pool v"

lemmas state_of = reached_state[OF c_sel4_follows, of i pool v]

lemma acts_event:
  assumes "c_outside (config_of i) (i_names i) (i_mon i) prog e c c'" "but_at (sanitisers i) (shown_of (c_plat c)) r" "but_at (sanitisers i) (shown_of (c_plat c')) r'"
    and "kernel_shows sel4_served (k, w, told_of c) r (told_of c)"
    and "((k, w, told_of c), (k', w', told_of c')) \<in> domain_acts (r, r') \<or> (\<exists>x \<in> tools. \<exists>act. ((k, w, told_of c), (k', w', told_of c')) \<in> server_does x act \<and> r' = server_effect x act r)"
  shows "((k, w, told_of c), (k', w', told_of c')) \<in> k_acts (c_sel4 i prog) (e, c)"
proof -
  have "((k, w, told_of c), (k', w', told_of c')) \<in> k_acts sel4_served (r, told_of c, r', told_of c')"
    using assms(5) unfolding sel4_served_def by auto
  then have "((k, w, told_of c), (k', w', told_of c')) \<in> k_acts (set_aside (sanitisers i) looking) (shown_of (c_plat c), told_of c, shown_of (c_plat c'), told_of c')"
    unfolding set_aside_acts looking_acts looking_parts using assms(2-4) by blast
  then show ?thesis using assms(1) unfolding c_sel4_def on_c_def by auto
qed

lemma counts:
  assumes "get_to prog es c k"
  shows "i_pds i \<le> pd_cnt (c_mem c) (i_mon i)" "i_count i \<le> obj_cnt (c_mem c) (i_mon i)" "pd_cnt (c_mem c) (i_mon i) \<le> 16"
  using state_of(2)[OF assms] c_relD(1) unfolding c_rel_def by (blast, blast, meson c_relD[OF state_of(2)[OF assms]])

lemma told_part_of:
  assumes "get_to prog es c (k, w, t)" shows "t = told_of c"
    and "\<exists>r. but_at (sanitisers i) (shown_of (c_plat c)) r \<and> kernel_shows sel4_served (k, w, told_of c) r (told_of c)"
proof -
  have "kernel_shows (set_aside (sanitisers i) looking) (k, w, t) (shown_of (c_plat c)) (told_of c)"
    using state_of(1)[OF assms] unfolding stands_def c_sel4_def on_c_parts .
  then obtain r where r: "but_at (sanitisers i) (shown_of (c_plat c)) r" "kernel_shows sel4_served (k, w, t) r (told_of c)" unfolding set_aside_shows looking_parts by blast
  then have "told_part sel4_served (k, w, t) r (told_of c)" unfolding kernel_shows_def by blast
  then show t: "t = told_of c" unfolding served_parts by simp
  show "\<exists>r. but_at (sanitisers i) (shown_of (c_plat c)) r \<and> kernel_shows sel4_served (k, w, told_of c) r (told_of c)" using r unfolding t by blast
qed

lemma grants_at:
  assumes r: "get_to prog es c k" and g: "s_grants (shown_of (c_plat c)) (num d) sl = Some a"
  shows "r_slot (c_rules (config_of i) (i_names i) (i_mon i) c (num d)) sl"
proof -
  have "num d < 16" using counts(1,3)[OF r] numbers unfolding same_numbers_def by (meson order_less_le_trans order_trans)
  moreover have "filled (i_mon i) c" using r unfolding reached_def by blast
  moreover have "plat_caps (c_plat c) (num d) sl \<noteq> None" using g by (simp add: shown_of_def)
  ultimately have "1 \<le> sl \<and> sl \<le> slots_C (get_c_pd (c_mem c) (i_mon i) (num d))" unfolding filled_def by blast
  then show ?thesis by (simp add: c_rules_def)
qed

text \<open>The core maps a buffer for writing only while the domain has a grant with that right. This was an assumption before.\<close>

theorem buffers_only_by_grant:
  assumes r: "get_to prog es c k" and room: "in_reach (shown_of (c_plat c))" and at: "but_at (sanitisers i) (shown_of (c_plat c)) s"
  shows "buffers_by_grant s d"
  unfolding buffers_by_grant_def
proof (intro allI impI, elim conjE)
  fix x assume x: "(x, d) \<in> shared" "x \<notin> stores" "s_access s x (num d) AND 2 \<noteq> 0"
  have n: "num d < i_pds i" "c_pd_name (i_names i) (num d) = named d" "x < i_count i" "g_kind (config_of i) (c_obj_name (i_names i) x) = Some Buffer"
    "g_server (config_of i) (c_obj_name (i_names i) x) \<noteq> Some (named d)" using numbers x(1,2) unfolding same_numbers_def by auto
  have w: "plat_access (c_plat c) x (num d) AND 2 \<noteq> 0" using x(3) unfolding but_at_same(3)[OF at] by (simp add: shown_of_def)
  obtain sl rs b where g: "1 \<le> sl" "plat_caps (c_plat c) (num d) sl = Some (x, rs, b)" "rs AND 2 \<noteq> 0"
    by (rule written_by_grant[OF state_of(2)[OF r] order_less_le_trans[OF n(1) counts(1)[OF r]] order_less_le_trans[OF n(3) counts(2)[OF r]] n(4) _ w])
      (use n(2,5) in simp_all)
  have g': "s_grants (shown_of (c_plat c)) (num d) sl = Some (x, rs, b)" using g(2) by (simp add: shown_of_def)
  then have "unat sl \<le> unat most" using room unfolding in_reach_def by blast
  then have "(d, sl) \<in> keys" using g(1) unfolding keys_def by (simp add: word_le_nat_alt)
  then show "\<exists>sl r b. (d, sl) \<in> keys \<and> s_grants s (num d) sl = Some (x, r, b) \<and> r AND 2 \<noteq> 0" using g' g(3) unfolding but_at_same(2)[OF at] by blast
qed

text \<open>The change that a domain on seL4 makes is one that a domain in the C proof may make, except for messages at a sanitiser.\<close>

lemma same_change:
  assumes r: "get_to prog es c k" and at: "but_at (sanitisers i) (shown_of (c_plat c)) s"
    and change: "domain_changes (sel4_rules (\<lambda>x. x \<in> objects)) (num d) (named d) s s'"
  shows "\<exists>u. domain_changes (c_rules (config_of i) (i_names i) (i_mon i) c (num d)) (num d) (named d) (shown_of (c_plat c)) u \<and> but_at (sanitisers i) u s'"
proof -
  let ?s = "shown_of (c_plat c)" and ?Z = "sanitisers i"
  note same = but_at_same[OF at]
  have grant: "s_grants ?s (num d) sl = Some a \<and> r_slot (c_rules (config_of i) (i_names i) (i_mon i) c (num d)) sl"
    if "s_grants s (num d) sl = Some a" for sl a using that grants_at[OF r] unfolding same(2) by blast
  have tool: "r_tool (c_rules (config_of i) (i_names i) (i_mon i) c (num d)) x" if "x \<in> tools" "x \<notin> ?Z" for x
    using numbers that unfolding same_numbers_def sanitisers_def c_rules_def by auto
  from change show ?thesis
  proof cases
    case domain_nothing
    then show ?thesis using at Agentic_Kernel_View.domain_nothing by blast
  next
    case (domain_writes sl x rs b t)
    have m: "r_memory (c_rules (config_of i) (i_names i) (i_mon i) c (num d)) x"
      using numbers domain_writes(4) unfolding same_numbers_def objects_def c_rules_def is_mem_def sel4_rules_def by (auto split: if_splits)
    have "domain_changes (c_rules (config_of i) (i_names i) (i_mon i) c (num d)) (num d) (named d) ?s (?s\<lparr>s_contents := (s_contents ?s)(x := t)\<rparr>)"
      by (rule Agentic_Kernel_View.domain_writes[OF conjunct1[OF grant[OF domain_writes(2)]] conjunct2[OF grant[OF domain_writes(2)]] m])
        (use domain_writes(5) in \<open>simp add: c_rules_def sel4_rules_def\<close>)
    moreover have "but_at ?Z (?s\<lparr>s_contents := (s_contents ?s)(x := t)\<rparr>) s'" unfolding domain_writes(1) by (rule but_atI) (simp_all add: same)
    ultimately show ?thesis by blast
  next
    case (domain_sends sl x rs b t)
    show ?thesis
    proof (cases "x \<in> ?Z")
      case True
      have "but_at ?Z ?s s'" unfolding domain_sends(1) by (rule but_atI) (use True in \<open>auto simp: same\<close>)
      then show ?thesis using Agentic_Kernel_View.domain_nothing by blast
    next
      case False
      have x: "x \<in> tools" using domain_sends(4) by (simp add: sel4_rules_def)
      have "domain_changes (c_rules (config_of i) (i_names i) (i_mon i) c (num d)) (num d) (named d) ?s
          (?s\<lparr>s_queue := (s_queue ?s)(x := s_queue ?s x @ [(r_number (c_rules (config_of i) (i_names i) (i_mon i) c (num d)) b, named d, t)])\<rparr>)"
        by (rule Agentic_Kernel_View.domain_sends[OF conjunct1[OF grant[OF domain_sends(2)]] conjunct2[OF grant[OF domain_sends(2)]] tool[OF x False]])
          (use domain_sends(5,6) in \<open>simp_all add: c_rules_def sel4_rules_def\<close>)
      moreover have "but_at ?Z (?s\<lparr>s_queue := (s_queue ?s)(x := s_queue ?s x @ [(r_number (c_rules (config_of i) (i_names i) (i_mon i) c (num d)) b, named d, t)])\<rparr>) s'"
        unfolding domain_sends(1) by (rule but_atI) (use False in \<open>auto simp: same c_rules_def sel4_rules_def\<close>)
      ultimately show ?thesis by blast
    qed
  next
    case (domain_calls sl x rs b t)
    show ?thesis
    proof (cases "x \<in> ?Z")
      case True
      have "but_at ?Z ?s s'" unfolding domain_calls(1) by (rule but_atI) (use True in \<open>auto simp: same\<close>)
      then show ?thesis using Agentic_Kernel_View.domain_nothing by blast
    next
      case False
      have x: "x \<in> tools" using domain_calls(4) by (simp add: sel4_rules_def)
      have "domain_changes (c_rules (config_of i) (i_names i) (i_mon i) c (num d)) (num d) (named d) ?s
          (?s\<lparr>s_inflight := (s_inflight ?s)(x := s_inflight ?s x @ [(r_number (c_rules (config_of i) (i_names i) (i_mon i) c (num d)) b, named d, t)])\<rparr>)"
        by (rule Agentic_Kernel_View.domain_calls[OF conjunct1[OF grant[OF domain_calls(2)]] conjunct2[OF grant[OF domain_calls(2)]] tool[OF x False]])
          (use domain_calls(5,6) in \<open>simp_all add: c_rules_def sel4_rules_def\<close>)
      moreover have "but_at ?Z (?s\<lparr>s_inflight := (s_inflight ?s)(x := s_inflight ?s x @ [(r_number (c_rules (config_of i) (i_names i) (i_mon i) c (num d)) b, named d, t)])\<rparr>) s'"
        unfolding domain_calls(1) by (rule but_atI) (use False in \<open>auto simp: same c_rules_def sel4_rules_def\<close>)
      ultimately show ?thesis by blast
    qed
  qed
qed

lemma domain_step_event:
  assumes r: "get_to prog es c (((g, m), h), w, t)" and room: "in_reach (shown_of (c_plat c))" and step: "(g, g') \<in> small_steps UNIV"
  shows "\<exists>prog' e c' t'. get_to prog' (es @ [e]) c' (((g', m), h), w, t') \<and> data_only c c'"
proof -
  obtain s where s: "but_at (sanitisers i) (shown_of (c_plat c)) s" "kernel_shows sel4_served (((g, m), h), w, told_of c) s (told_of c)" using told_part_of(2)[OF r] by blast
  have dist: "inj thread" by (rule own_thread)
  obtain s' where s': "(((g, m), h), ((g', m), h)) \<in> domains_do UNIV named said (s, s')"
    using domains_do_all[OF own_endpoints dist step shows_all_shown[OF s(2)]] buffers_only_by_grant[OF r room s(1)] by blast
  then obtain d where "domain_changes (sel4_rules (\<lambda>x. x \<in> objects)) (num d) (named d) s s'" unfolding domains_do_def by auto
  then obtain u where u: "domain_changes (c_rules (config_of i) (i_names i) (i_mon i) c (num d)) (num d) (named d) (shown_of (c_plat c)) u"
    "but_at (sanitisers i) u s'" using same_change[OF r s(1)] by blast
  have n: "num d < i_pds i" "c_pd_name (i_names i) (num d) = named d" using numbers unfolding same_numbers_def by blast+
  note r' = r[unfolded told_part_of(1)[OF r]]
  have "\<exists>prog' e c'. get_to prog' (es @ [e]) c' (((g', m), h), w, told_of c') \<and> shown_of (c_plat c') = u \<and> data_only c c'"
  proof (rule reached_domain[OF c_sel4_follows r' order_less_le_trans[OF n(1) counts(1)[OF r]] u(1)[folded n(2)]])
    fix prog' c' assume "c_outside (config_of i) (i_names i) (i_mon i) prog' (Go (c_pd_name (i_names i) (num d))) c c'" "shown_of (c_plat c') = u"
    then show "((((g, m), h), w, told_of c), ((g', m), h), w, told_of c') \<in> k_acts (c_sel4 i prog') (Go (c_pd_name (i_names i) (num d)), c)"
    proof -
      assume a: "c_outside (config_of i) (i_names i) (i_mon i) prog' (Go (c_pd_name (i_names i) (num d))) c c'" "shown_of (c_plat c') = u"
      have "((((g, m), h), w, told_of c), ((g', m), h), w, told_of c') \<in> domain_acts (s, s')" unfolding domain_acts_def using s' by blast
      from acts_event[OF a(1) s(1) u(2)[folded a(2)] s(2) disjI1[OF this]] show ?thesis .
    qed
  qed
  then show ?thesis by blast
qed

lemma server_step_event:
  assumes r: "get_to prog es c (k, w, t)" and x: "x \<in> tools" and step: "((k, w, ()), (k', w', ())) \<in> server_does x act"
    and own: "may_fill (\<lambda>y. y \<in> objects \<longrightarrow> c_fills (config_of i) (i_names i) (c_obj_name (i_names i) x) y) act"
  shows "\<exists>prog' e c' t'. get_to prog' (es @ [e]) c' (k', w', t') \<and> data_only c c'"
proof -
  let ?Z = "sanitisers i" and ?s = "shown_of (c_plat c)" and ?x = "c_obj_name (i_names i) x"
  obtain s where s: "but_at ?Z ?s s" "kernel_shows sel4_served (k, w, told_of c) s (told_of c)" using told_part_of(2)[OF r] by blast
  have obs: "y < i_count i" if "y \<in> objects" for y using numbers that unfolding same_numbers_def objects_def by auto
  have cnt: "y < obj_cnt (c_mem c) (i_mon i)" if "y < i_count i" for y using that counts(2)[OF r] by simp
  have x': "x < i_count i" "g_kind (config_of i) ?x = Some Tool \<or> g_kind (config_of i) ?x = Some Sanitiser" using numbers x unfolding same_numbers_def by auto
  define a where "a = (case act of Fills y _ \<Rightarrow> if y \<in> objects then act else Rests | _ \<Rightarrow> act)"
  have does: "((k, w, u), (k', w', u')) \<in> server_does x a" for u u' :: told
    using step unfolding server_does_def a_def
    by (cases k; cases "fst k"; cases k'; cases "fst k'"; cases act) (auto split: if_splits)
  have fill: "may_fill (\<lambda>y. y < obj_cnt (c_mem c) (i_mon i) \<and> c_fills (config_of i) (i_names i) ?x y) a"
    using own obs cnt unfolding a_def by (cases act) auto
  note r' = r[unfolded told_part_of(1)[OF r]]
  obtain b where b: "but_at ?Z (server_effect x b ?s) (server_effect x a s)" "may_fill (\<lambda>y. y < obj_cnt (c_mem c) (i_mon i) \<and> c_fills (config_of i) (i_names i) ?x y) b"
  proof (cases "x \<in> ?Z")
    case False
    then show ?thesis using that[OF server_but_at[OF s(1)] fill] by blast
  next
    case True
    then have "a \<noteq> Fills y u" for y u using fill unfolding c_fills_def sanitisers_def by auto
    then show ?thesis using that[of Rests] aside_but_at[OF s(1) True, of a] by simp
  qed
  have "\<exists>prog' e c'. get_to prog' (es @ [e]) c' (k', w', told_of c') \<and> shown_of (c_plat c') = server_effect x b ?s \<and> data_only c c'"
  proof (rule reached_server[OF c_sel4_follows r' cnt[OF x'(1)] b(2)])
    fix prog' server c' assume "c_outside (config_of i) (i_names i) (i_mon i) prog' (Serve ?x server) c c'" "shown_of (c_plat c') = server_effect x b ?s"
    then show "((k, w, told_of c), k', w', told_of c') \<in> k_acts (c_sel4 i prog') (Serve ?x server, c)"
    proof -
      assume a: "c_outside (config_of i) (i_names i) (i_mon i) prog' (Serve ?x server) c c'" "shown_of (c_plat c') = server_effect x b ?s"
      have "\<exists>z \<in> tools. \<exists>act. ((k, w, told_of c), (k', w', told_of c')) \<in> server_does z act \<and> server_effect x a s = server_effect z act s"
        using x does by blast
      from acts_event[OF a(1) s(1) b(1)[folded a(2)] s(2) disjI2[OF this]] show ?thesis .
    qed
  qed
  then show ?thesis by blast
qed

lemma data_same:
  assumes "data_only c c'" shows "s_grants (shown_of (c_plat c')) = s_grants (shown_of (c_plat c))"
  using assms unfolding data_only_def shown_of_def by auto

lemma still_in_reach: "data_only c c' \<Longrightarrow> in_reach (shown_of (c_plat c)) \<Longrightarrow> in_reach (shown_of (c_plat c'))"
  unfolding in_reach_def by (simp add: data_same)

text \<open>A step that writes to several pages is a run of steps that write to one page each, and so it is several events.\<close>

lemma pages_shown:
  assumes "get_to prog es c (((g, m), h), w, t)"
  shows "\<exists>access. pages_in_place g access" and "hidden (snd (fst g))"
proof -
  obtain s where "kernel_shows sel4_served (((g, m), h), w, told_of c) s (told_of c)" using told_part_of(2)[OF assms] by blast
  from shows_all_shown[OF this] show "\<exists>access. pages_in_place g access" "hidden (snd (fst g))"
    unfolding shows_all_def shows_contents_def by auto
qed

lemma domain_step_events:
  assumes r: "get_to prog es c (((g, m), h), w, t)" and room: "in_reach (shown_of (c_plat c))" and step: "(g, g') \<in> domain_steps UNIV"
  shows "\<exists>prog' es' c' t'. get_to prog' (es @ es') c' (((g', m), h), w, t') \<and> in_reach (shown_of (c_plat c'))"
proof -
  obtain access where "pages_in_place g access" using pages_shown(1)[OF r] by blast
  from domain_step_in_pieces[OF step this pages_shown(2)[OF r]] show ?thesis
  proof (induction rule: rtrancl_induct)
    case base
    then show ?case using r room by (metis append_Nil2)
  next
    case (step a b)
    obtain prog1 es1 c1 t1 where one: "get_to prog1 (es @ es1) c1 (((a, m), h), w, t1)" "in_reach (shown_of (c_plat c1))" using step.IH by blast
    obtain prog' e c' t' where "get_to prog' ((es @ es1) @ [e]) c' (((b, m), h), w, t')" "data_only c1 c'"
      using domain_step_event[OF one step.hyps(2)] by blast
    then show ?case using still_in_reach[OF _ one(2)] unfolding append_assoc by blast
  qed
qed

lemma server_step_events:
  assumes r: "get_to prog es c (k, w, t)" and room: "in_reach (shown_of (c_plat c))" and x: "x \<in> tools"
    and step: "((k, w, ()), (k', w', ())) \<in> server_writes x (c_fills (config_of i) (i_names i) (c_obj_name (i_names i) x))"
  shows "\<exists>prog' es' c' t'. get_to prog' (es @ es') c' (k', w', t') \<and> in_reach (shown_of (c_plat c'))"
proof -
  let ?own = "c_fills (config_of i) (i_names i) (c_obj_name (i_names i) x)"
  obtain g m h where k: "k = ((g, m), h)" by (metis prod.exhaust)
  obtain g' m' h' where k': "k' = ((g', m'), h')" by (metis prod.exhaust)
  obtain access where "pages_in_place g access" using pages_shown(1)[OF r[unfolded k]] by blast
  from server_step_in_pieces[OF step[unfolded k k'] this] have "((k, w, ()), (k', w', ())) \<in> (server_fills x ?own)\<^sup>*" unfolding k k' by (rule trancl_into_rtrancl)
  then show ?thesis
  proof (induction "(k', w', ())" arbitrary: k' w' rule: rtrancl_induct)
    case base
    then show ?case using r room by (metis append_Nil2)
  next
    case (step a)
    obtain k1 w1 where a: "a = (k1, w1, ())" by (metis prod.exhaust unit.exhaust)
    obtain prog1 es1 c1 t1 where one: "get_to prog1 (es @ es1) c1 (k1, w1, t1)" "in_reach (shown_of (c_plat c1))" using step.hyps(3)[OF a] by blast
    obtain act where act: "((k1, w1, ()), (k', w', ())) \<in> server_does x act" "may_fill (\<lambda>y. y \<in> objects \<longrightarrow> ?own y) act"
      using step.hyps(2) unfolding a server_fills_def by auto
    obtain prog' e c' t' where "get_to prog' ((es @ es1) @ [e]) c' (k', w', t')" "data_only c1 c'"
      using server_step_event[OF one(1) x act] by blast
    then show ?case using still_in_reach[OF _ one(2)] unfolding append_assoc by blast
  qed
qed

text \<open>
  The main result. From any state that a run of \<open>sel4_confidentiality\<close> can reach, all steps that programs take on seL4 make the run longer.
  They end none, whatever the programs are.
\<close>

theorem programs_covered:
  assumes r: "get_to prog es c (k, w, t)" and room: "in_reach (shown_of (c_plat c))" and steps: "((k, w), (k', w')) \<in> (program_steps i)\<^sup>*"
  shows "\<exists>prog' es' c' t'. get_to prog' (es @ es') c' (k', w', t') \<and> in_reach (shown_of (c_plat c'))"
  using steps
proof (induction "(k', w')" arbitrary: k' w' rule: rtrancl_induct)
  case base
  then show ?case using r room by (metis append_Nil2)
next
  case (step kw k' w')
  obtain k1 w1 where kw: "kw = (k1, w1)" by (cases kw)
  obtain prog1 es1 c1 t1 where one: "get_to prog1 (es @ es1) c1 (k1, w1, t1)" "in_reach (shown_of (c_plat c1))" using step.hyps(3)[OF kw] by blast
  have "\<exists>prog' es' c' t'. get_to prog' ((es @ es1) @ es') c' (k', w', t') \<and> in_reach (shown_of (c_plat c'))"
    using step.hyps(2) unfolding kw program_steps_def
  proof (elim UnE)
    assume "((k1, w1), (k', w')) \<in> {((((g, m), h), w), (((g', m'), h'), w')). (g, g') \<in> domain_steps UNIV \<and> m' = m \<and> h' = h \<and> w' = w}"
    then obtain g m h g' where s: "k1 = ((g, m), h)" "k' = ((g', m), h)" "w' = w1" "(g, g') \<in> domain_steps UNIV"
      by (cases k1; cases "fst k1"; cases k'; cases "fst k'") auto
    show ?thesis unfolding s(2,3) by (rule domain_step_events[OF one(1)[unfolded s(1)] one(2) s(4)])
  next
    assume "((k1, w1), (k', w')) \<in> {((k, w), (k', w')). ((k, w, ()), (k', w', ())) \<in> monitor_quiet}"
    then have "((k1, w1, ()), (k', w', ())) \<in> monitor_quiet" unfolding mem_Collect_eq prod.case .
    then have "((k1, w1, t1), (k', w', t1)) \<in> monitor_quiet" by (rule iffD1[OF told_free(2)])
    then have "((k1, w1, t1), (k', w', t1)) \<in> k_quiet (c_sel4 i q)" for q
      unfolding c_sel4_def on_c_def by (simp add: set_aside_fields looking_fields) (simp add: sel4_served_def)
    from reached_quiet[OF c_sel4_follows one(1) this] have "get_to prog1 ((es @ es1) @ []) c1 (k', w', t1)" by simp
    then show ?thesis using one(2) by blast
  next
    assume "((k1, w1), (k', w')) \<in> {((k, w), (k', w')). \<exists>x \<in> tools. \<exists>act. ((k, w, ()), (k', w', ())) \<in> server_does x act
        \<and> may_fill (\<lambda>y. y \<in> objects \<longrightarrow> c_fills (config_of i) (i_names i) (c_obj_name (i_names i) x) y) act}"
    then obtain x act where s: "x \<in> tools" "((k1, w1, ()), (k', w', ())) \<in> server_does x act"
      "may_fill (\<lambda>y. y \<in> objects \<longrightarrow> c_fills (config_of i) (i_names i) (c_obj_name (i_names i) x) y) act"
      unfolding mem_Collect_eq prod.case by (elim bexE exE conjE)
    from server_step_event[OF one(1) s] show ?thesis using still_in_reach[OF _ one(2)] by blast
  next
    assume "((k1, w1), (k', w')) \<in> {((k, w), (k', w')). \<exists>x \<in> tools.
        ((k, w, ()), (k', w', ())) \<in> server_writes x (c_fills (config_of i) (i_names i) (c_obj_name (i_names i) x))}"
    then obtain x where s: "x \<in> tools" "((k1, w1, ()), (k', w', ())) \<in> server_writes x (c_fills (config_of i) (i_names i) (c_obj_name (i_names i) x))"
      unfolding mem_Collect_eq prod.case by (elim bexE)
    from server_step_events[OF one s] show ?thesis .
  qed
  then show ?case unfolding append_assoc by blast
qed

text \<open>The run can start in any state of seL4 that shows what the boot task promises, if no domain has a grant.\<close>

theorem start_covered:
  assumes "boots i v a" "s_grants (shown_of (c_plat a)) = (\<lambda>_ _. None)" "kernel_shows sel4_served k (shown_of (c_plat a)) (told_of a)"
  shows "get_to prog [] a k \<and> in_reach (shown_of (c_plat a))"
proof
  have "stands (c_sel4 i q) k a" for q
    unfolding stands_def c_sel4_def on_c_parts set_aside_shows looking_parts using assms(3) but_at_refl by blast
  then show "get_to prog [] a k" by (rule reached_start[OF assms(1,2)])
qed (simp add: in_reach_def assms(2))

text \<open>
  A request makes the run longer too, if it fits the limits of the monitor and no platform call fails. Its calls to the kernel are those that \<open>real_step\<close> has.
  With 64 slots for each domain, as in the agent image, \<open>in_reach\<close> always holds.
\<close>

theorem request_covered:
  assumes r: "get_to prog es c k" and step: "real_step i (c_sel4 i prog) prog (Ask q) (c, k) (c', k')" and works: "c_works (Ask q) c c'"
    and fit: "\<And>s. c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c s \<Longrightarrow> fits (config_of i) (limits_of i pool) prog (Ask q) (see_run s)"
  shows "get_to prog (es @ [Ask q]) c' k'"
proof (rule reached_request[OF c_sel4_follows r _ works fit])
  have "k_runs (c_sel4 i q') cs = k_runs sel4_served cs" for q' cs
    by (induction cs) (simp_all add: c_sel4_def on_c_def set_aside_fields looking_fields)
  then show "real_step i (c_sel4 i q') q' (Ask q) (c, k) (c', k')" for q'
    using step unfolding real_step_def cstep_def by (simp add: by_monitor_def)
qed

theorem all_in_reach:
  assumes r: "get_to prog es c k" and "64 \<le> unat most" shows "in_reach (shown_of (c_plat c))"
  unfolding in_reach_def
proof (intro allI impI)
  fix d sl assume "s_grants (shown_of (c_plat c)) (num d) sl \<noteq> None"
  then have sl: "sl \<le> slots_C (get_c_pd (c_mem c) (i_mon i) (num d))" using grants_at[OF r] by (auto simp: c_rules_def)
  obtain st where st: "op_state_rel (i_names i) (i_mon i) {} {} (c_mem c) st" by (rule c_relD[OF state_of(2)[OF r]])
  have "num d < i_pds i" using numbers unfolding same_numbers_def by blast
  then have "slots_C (get_c_pd (c_mem c) (i_mon i) (num d)) \<le> 64" by (intro op_state_rel_slots[OF st] order_less_le_trans[OF _ counts(1)[OF r]])
  then have "sl \<le> 64" using sl by simp
  then show "unat sl \<le> unat most" using assms(2) by (simp add: word_le_nat_alt)
qed

end

end

end
