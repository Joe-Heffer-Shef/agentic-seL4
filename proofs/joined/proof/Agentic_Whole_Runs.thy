(*
 * The main result about two whole runs of the C monitor on seL4 with different secrets, and what it assumes of the programs.
 *)

theory Agentic_Whole_Runs
  imports Agentic_Joined_Runs
begin

section \<open>Steps of a pair of runs\<close>

context sel4_served
begin

abbreviation machine_of :: "'d world \<Rightarrow> det_state global_state" where
  "machine_of k \<equiv> fst (fst (fst k))"

text \<open>
  \<open>alone i D X k k1\<close>: a step of one run, while the other run stays where it is. It can be a step of the monitor's thread, of a server, or
  of a domain that writes to at most one shared page.
  Only the domains in \<open>D\<close> and the servers of the tools in \<open>X\<close> have a limit. Such a domain changes no text on a shared page in a step like this,
  and such a server handles no message and writes to no shared page. A domain in \<open>D\<close> can still ask a tool for something.
\<close>

definition alone :: "system \<Rightarrow> 'd set \<Rightarrow> 32 word set \<Rightarrow> 'd world \<Rightarrow> 'd world \<Rightarrow> bool" where
  "alone i D X = (\<lambda>(k, w) (k1, w1).
     (\<exists>g m h g1 d. k = ((g, m), h) \<and> k1 = ((g1, m), h) \<and> w1 = w \<and> (g, g1) \<in> small_steps {d}
        \<and> (d \<in> D \<longrightarrow> (\<forall>x \<in> objects. text_of g1 x = text_of g x)))
     \<or> ((k, w, ()), (k1, w1, ())) \<in> monitor_quiet
     \<or> (\<exists>x \<in> tools. \<exists>act. ((k, w, ()), (k1, w1, ())) \<in> server_does x act \<and> (x \<in> X \<longrightarrow> act = Rests)
        \<and> may_fill (\<lambda>y. y \<in> objects \<longrightarrow> c_fills (config_of i) (i_names i) (c_obj_name (i_names i) x) y) act))"

text \<open>
  \<open>spared d g g1\<close>: a step leaves \<open>d\<close> what it has to itself. That is so of every step of another untrusted party, whatever it does, while \<open>d\<close> waits for
  nothing (\<open>others_keep_alike\<close>). Of a step of the monitor's thread it has to be known.
\<close>

definition spared :: "'d \<Rightarrow> det_state global_state \<Rightarrow> det_state global_state \<Rightarrow> bool" where
  "spared d g g1 \<longleftrightarrow> alike d g g1 \<or> (g, g1) \<in> untrusted_step aag U \<and> (\<exists>u \<in> U. u \<noteq> label d) \<and> thread d \<noteq> idle_thread (snd (fst g))
     \<and> (ct_running (snd (fst g)) \<longrightarrow> pasObjectAbs aag (cur_thread (snd (fst g))) \<noteq> label d)
     \<and> (\<exists>y. states (snd (fst g)) (thread d) = Some y \<and> \<not> listening y) \<and> own_apart d (snd (fst g))"

text \<open>\<open>computes uop d g g1\<close>: the program \<open>uop\<close> of \<open>d\<close> runs on the processor until it stops for the kernel.\<close>

definition computes :: "user_transition \<Rightarrow> 'd \<Rightarrow> det_state global_state \<Rightarrow> det_state global_state \<Rightarrow> bool" where
  "computes uop d g g1 \<longleftrightarrow> (g, g1) \<in> small_steps {d} \<and> ct_running (snd (fst g))
     \<and> (\<exists>ev. ((ev, fst (fst g1)), snd (fst g1)) \<in> fst (do_user_op uop (fst (fst g)) (snd (fst g))))"

text \<open>\<open>same_place_too g g'\<close>: the parts of the registers that \<open>alike\<close> does not compare. The first is where the program goes on, the second is the floating-point unit.\<close>

definition same_place_too :: "det_state global_state \<Rightarrow> det_state global_state \<Rightarrow> bool" where
  "same_place_too g g' \<longleftrightarrow> user_regs_of (fst (fst g)) AARCH64.NextIP = user_regs_of (fst (fst g')) AARCH64.NextIP
     \<and> AARCH64.user_fpu_state (fst (fst g)) = AARCH64.user_fpu_state (fst (fst g'))"

text \<open>
  \<open>pair_step i D X\<close>: one step of two runs. The two need not go through the same steps, and most steps belong to one run alone. The domains in \<open>D\<close> and the
  tools in \<open>X\<close> are those that are not to learn a secret. The last part of a state is the set \<open>W\<close> of the domains that may have been told something that
  the other run has not told them yet: the kernel's answer to a request, or a message.

  \<^item> \<open>first\<close> and \<open>second\<close>: a step of one run. A domain that the step does not spare joins \<open>W\<close>.
  \<^item> \<open>compute\<close>: the same program of a domain in \<open>D\<close> runs in both.
  \<^item> \<open>request\<close>: a domain in \<open>D\<close> enters the kernel in both, with the same event, the same capabilities and the same message buffer. It does not wait for a
    message. It does not join \<open>W\<close>, because the kernel's answer is then the same (\<open>same_request_alike\<close>). The kernel's answers are joined to the runs here.
  \<^item> \<open>serve\<close>: the server of a tool in \<open>X\<close> does the same in both.
  \<^item> \<open>settle\<close>: a domain leaves \<open>W\<close> once it has the same to itself in both runs again.
\<close>

inductive pair_step :: "system \<Rightarrow> 'd set \<Rightarrow> 32 word set \<Rightarrow> 'd world \<times> 'd world \<times> 'd set \<Rightarrow> 'd world \<times> 'd world \<times> 'd set \<Rightarrow> bool" for i D X where
  first: "alone i D X k k1 \<Longrightarrow> \<forall>d \<in> D - W1. d \<notin> W \<and> spared d (machine_of k) (machine_of k1) \<Longrightarrow> pair_step i D X (k, k', W) (k1, k', W1)"
| second: "alone i D X k' k1' \<Longrightarrow> \<forall>d \<in> D - W1. d \<notin> W \<and> spared d (machine_of k') (machine_of k1') \<Longrightarrow> pair_step i D X (k, k', W) (k, k1', W1)"
| compute: "d \<in> D \<Longrightarrow> d \<notin> W \<Longrightarrow> settled_program uop \<Longrightarrow> computes uop d g g1 \<Longrightarrow> computes uop d g' g1' \<Longrightarrow> same_place_too g g'
    \<Longrightarrow> wording_tells d (snd (fst g)) (snd (fst g')) \<Longrightarrow> \<forall>e \<in> D - W1. e \<notin> W \<and> (e = d \<or> spared e g g1 \<and> spared e g' g1')
    \<Longrightarrow> pair_step i D X ((((g, m), h), w), (((g', m'), h'), w'), W) ((((g1, m), h), w), (((g1', m'), h'), w'), W1)"
| request: "d \<in> D \<Longrightarrow> d \<notin> W \<Longrightarrow> objects \<noteq> {} \<Longrightarrow> (g, g1) \<in> domain_steps {d} \<Longrightarrow> (g', g1') \<in> domain_steps {d}
    \<Longrightarrow> enters_with ev d g \<Longrightarrow> enters_with ev d g' \<Longrightarrow> holds_same (thread d) (snd (fst g)) (snd (fst g'))
    \<Longrightarrow> own_kept d (snd (fst g)) (snd (fst g1)) \<Longrightarrow> own_kept d (snd (fst g')) (snd (fst g1'))
    \<Longrightarrow> \<forall>e \<in> D - W1. e \<notin> W \<and> (e = d \<or> spared e g g1 \<and> spared e g' g1')
    \<Longrightarrow> pair_step i D X ((((g, m), h), w), (((g', m'), h'), w'), W) ((((g1, m), h), w), (((g1', m'), h'), w'), W1)"
| serve: "x \<in> tools \<Longrightarrow> ((k, w, ()), (k1, w1, ())) \<in> server_does x act \<Longrightarrow> ((k', w', ()), (k1', w1', ())) \<in> server_does x act
    \<Longrightarrow> may_fill (\<lambda>y. y \<in> objects \<longrightarrow> c_fills (config_of i) (i_names i) (c_obj_name (i_names i) x) y) act
    \<Longrightarrow> \<forall>d \<in> D - W1. d \<notin> W \<and> spared d (fst (fst k)) (fst (fst k1)) \<and> spared d (fst (fst k')) (fst (fst k1'))
    \<Longrightarrow> pair_step i D X ((k, w), (k', w'), W) ((k1, w1), (k1', w1'), W1)"
| settle: "alike d (machine_of k) (machine_of k') \<Longrightarrow> pair_step i D X (k, k', W) (k, k', W - {d})"

section \<open>The two runs stay the same for whoever may not learn the secrets\<close>

context
  fixes i :: system and pool :: nat
  assumes numbers: "same_numbers i" and tight: "tight_config (config_of i)"
begin

definition low_domains :: "label \<Rightarrow> c_state \<Rightarrow> 'd set" where
  "low_domains L c = {d. c_taint (i_names i) (i_mon i) c (named d) \<subseteq> L}"

definition low_tools :: "label \<Rightarrow> 32 word set" where
  "low_tools L = {x. g_label (config_of i) (c_obj_name (i_names i) x) \<subseteq> L}"

text \<open>
  \<open>pair L v v' W\<close>: the two runs have started with the secrets \<open>v\<close> and \<open>v'\<close>, and look the same at \<open>L\<close>. Each domain within \<open>L\<close> also has the same to itself in
  both, but for those in \<open>W\<close>.
\<close>

definition pair :: "label \<Rightarrow> secrets \<Rightarrow> secrets \<Rightarrow> 'd set \<Rightarrow> c_state \<Rightarrow> ('d, told) sel4_served \<Rightarrow> c_state \<Rightarrow> ('d, told) sel4_served \<Rightarrow> bool" where
  "pair L v v' W c k c' k' \<longleftrightarrow> twins i (c_sel4 i) pool L v v' c k c' k' \<and> in_reach (shown_of (c_plat c)) \<and> in_reach (shown_of (c_plat c'))
     \<and> (\<forall>d \<in> low_domains L c - W. alike d (fst (fst (fst k))) (fst (fst (fst k'))))"

lemma spared_alike:
  assumes "stands (c_sel4 i q) (((g, m), h), w, t) c" "spared d g g1"
  shows "alike d g g1"
  using others_keep_alike[OF _ state_shown(2)[OF assms(1)]] assms(2) unfolding spared_def by blast

lemma still_alike:
  assumes "\<forall>d \<in> D - W. alike d g g'" "\<forall>d \<in> D - W1. d \<notin> W \<and> alike d g g1 \<and> alike d g' g1'"
  shows "\<forall>d \<in> D - W1. alike d g1 g1'"
proof
  fix d assume d: "d \<in> D - W1"
  then have a: "alike d g g1" "alike d g' g1'" "alike d g g'" using assms by blast+
  show "alike d g1 g1'" by (rule alike_trans[OF alike_sym[OF a(1)] alike_trans[OF a(3) a(2)]])
qed

lemma alike_refl_low:
  assumes "stands (c_sel4 i q) (((g, m), h), w, t) c" shows "alike d g g"
proof -
  obtain tc s e f where g: "g = ((tc, s), e, f)" by (metis prod.exhaust)
  have "placed s (full_access (plat_access (c_plat c)) h)" using state_shown(2)[OF assms] unfolding pages_in_place_def g by simp
  then have "space_held s d" unfolding placed_def by blast
  then obtain tcb where "kheap s (thread d) = Some (TCB tcb)" unfolding space_held_def by blast
  then have "\<exists>r. program_regs g (thread d) = Some r" unfolding g program_regs_def by (simp add: registers_in_def get_tcb_def)
  then show ?thesis unfolding alike_def using same_but_place_eq(1) own_alike_refl by blast
qed

text \<open>The same program of the same domain takes a step in both runs. It finds the same, does the same, and ends with the same registers.\<close>

lemma computes_alike:
  assumes t: "twins i (c_sel4 i) pool L v v' c (((g, m), h), w, t) c' (((g', m'), h'), w', t')"
    and room: "in_reach (shown_of (c_plat c))" "in_reach (shown_of (c_plat c'))"
    and low: "d \<in> low_domains L c" and mapped: "reads_mapped (shown_of (c_plat c)) d" "reads_mapped (shown_of (c_plat c')) d"
    and alike: "alike d g g'" and settled: "settled_program uop" and run: "computes uop d g g1" "computes uop d g' g1'"
    and place: "same_place_too g g'" and words: "wording_tells d (snd (fst g)) (snd (fst g'))"
  shows "alike d g1 g1'" "x \<in> objects \<Longrightarrow> text_of g1 x \<noteq> text_of g x \<or> text_of g1' x \<noteq> text_of g' x
      \<Longrightarrow> text_of g1 x = text_of g1' x \<and> text_of g x = text_of g' x"
proof -
  let ?s = "snd (fst g)" and ?s' = "snd (fst g')" and ?s1 = "snd (fst g1)" and ?s1' = "snd (fst g1')"
  let ?A = "full_access (plat_access (c_plat c)) h" and ?A' = "full_access (plat_access (c_plat c')) h'"
  obtain prog es y prog' es' y' where f: "reached i (c_sel4 i) pool v prog es c (((g, m), h), w, told_of c)"
    "reached i (c_sel4 i) pool v' prog' es' c' (((g', m'), h'), w', told_of c')"
    "stands (c_sel4 i prog) (((g, m), h), w, told_of c) c" "stands (c_sel4 i prog') (((g', m'), h'), w', told_of c') c'"
    "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c y" "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c' y'"
    by (rule twin_facts[OF numbers t]) blast
  have taint: "c_taint (i_names i) (i_mon i) c (named d) \<subseteq> L" using low unfolding low_domains_def by simp
  have taint': "c_taint (i_names i) (i_mon i) c' (named d) \<subseteq> L" using twins_low(2)[OF c_sel4_follows t taint] taint by simp
  have view: "c_view (config_of i) (i_names i) (i_mon i) c L = c_view (config_of i) (i_names i) (i_mon i) c' L"
    using twins_low(1)[OF c_sel4_follows t] unfolding c_low_def by simp
  have filled: "filled (i_mon i) c" "filled (i_mon i) c'" using f(1,2) unfolding reached_def by blast+
  note at = state_shown[OF f(3)] and at' = state_shown[OF f(4)]
  have bytes: "page_bytes ?s x = page_bytes ?s' x" if x: "(x, d) \<in> shared" and same: "plat_contents (c_plat c) x = plat_contents (c_plat c') x" for x
  proof -
    have "x \<in> objects" using x unfolding objects_def by (auto intro: rev_image_eqI)
    then have "as_text (page_bytes ?s x) = as_text (page_bytes ?s' x)" using same at(3) at'(3) by simp
    then show ?thesis using words x unfolding wording_tells_def by blast
  qed
  have read: "page_bytes ?s x = page_bytes ?s' x" if can: "can_read ?A x d" for x
    using bytes reads_alike[OF numbers f(3,5,6) view taint filled(1) mapped(1) can] can unfolding can_read_def by blast
  have read': "page_bytes ?s x = page_bytes ?s' x" if can: "can_read ?A' x d" for x
    using bytes reads_alike[OF numbers f(4,6,5) view[symmetric] taint' filled(2) mapped(2) can] can unfolding can_read_def by simp
  have go: "ct_running ?s" "ct_running ?s'" "(g, g1) \<in> small_steps {d}" "(g', g1') \<in> small_steps {d}" using run unfolding computes_def by blast+
  then have cur: "cur_thread ?s = thread d" "cur_thread ?s' = thread d" unfolding small_steps_def domain_steps_def by auto
  have own: "own_same d ?s ?s'" using cur alike unfolding own_same_alike alike_def by blast
  have regs: "program_regs a (thread d) = Some (user_regs_of (fst (fst a)))" if "ct_running (snd (fst a))" "cur_thread (snd (fst a)) = thread d" for a
    using that unfolding program_regs_def by (cases a; cases "fst a") auto
  have "same_but_place (user_regs_of (fst (fst g))) (user_regs_of (fst (fst g')))"
    using alike unfolding alike_def regs[OF go(1) cur(1)] regs[OF go(2) cur(2)] by simp
  from Agentic_Programs_Alike.same_place[OF this] have "user_regs_of (fst (fst g)) = user_regs_of (fst (fst g'))" using place unfolding same_place_too_def by blast
  then have tc: "fst (fst g) = fst (fst g')" using place unfolding same_place_too_def user_regs_of_def
    by (cases "fst (fst g)"; cases "fst (fst g')") simp
  obtain ev ev' where step: "((ev, fst (fst g1)), ?s1) \<in> fst (do_user_op uop (fst (fst g)) ?s)" "((ev', fst (fst g1')), ?s1') \<in> fst (do_user_op uop (fst (fst g)) ?s')"
    using run unfolding computes_def tc by blast
  have placed: "placed ?s ?A" and go_on: "may_go_on aag U g" using at(2) unfolding pages_in_place_def by blast+
  obtain tc s0 q e where g: "g = ((tc, s0), q, e)" by (metis prod.exhaust)
  have inv: "invs ?s" using go_on unfolding g by (simp add: may_run_def)
  note after = same_program_step[OF placed inv own read settled step]
  have m: "only_machine ?s ?s1" "only_machine ?s' ?s1'"
    by (rule use_valid[OF step(1) program_only_machine], rule only_machine_refl, rule use_valid[OF step(2) program_only_machine], rule only_machine_refl)
  have here: "ct_running ?s1" "ct_running ?s1'" "cur_thread ?s1 = thread d" "cur_thread ?s1' = thread d"
    using running_machine[OF m(1)] running_machine[OF m(2)] machine_parts[OF m(1)] machine_parts[OF m(2)] go cur by simp_all
  have "own_alike d ?s1 ?s1'" using after(2) unfolding own_same_alike by blast
  moreover have "user_regs_of (fst (fst g1')) = user_regs_of (fst (fst g1))" using after(1) by simp
  ultimately show "alike d g1 g1'" unfolding alike_def using regs[OF here(1,3)] regs[OF here(2,4)] same_but_place_eq(1) by simp
  assume x: "x \<in> objects" and "text_of g1 x \<noteq> text_of g x \<or> text_of g1' x \<noteq> text_of g' x"
  then have "page_bytes ?s x = page_bytes ?s' x \<and> (x, d) \<in> shared"
    using read[OF written_readable[OF numbers f(1) room(1) go(3) x]] written_readable[OF numbers f(1) room(1) go(3) x]
      read'[OF written_readable[OF numbers f(2) room(2) go(4) x]] written_readable[OF numbers f(2) room(2) go(4) x] unfolding can_read_def by blast
  then show "text_of g1 x = text_of g1' x \<and> text_of g x = text_of g' x" using after(3)[of x] unfolding text_of_def by simp
qed

lemma low_after:
  assumes "data_only c c1" shows "low_domains L c1 = low_domains L c"
  unfolding low_domains_def data_only_frame(1)[OF assms] ..

lemma room_after:
  assumes "data_only c c1" shows "in_reach (shown_of (c_plat c1)) = in_reach (shown_of (c_plat c))"
  unfolding in_reach_def data_only_frame(2)[OF assms] ..

lemma low_too:
  assumes "twins i (c_sel4 i) pool L v v' c k c' k'" "d \<in> low_domains L c" shows "d \<in> low_domains L c'"
proof -
  have low: "c_taint (i_names i) (i_mon i) c (named d) \<subseteq> L" using assms(2) unfolding low_domains_def by simp
  have "c_taint (i_names i) (i_mon i) c' (named d) = c_taint (i_names i) (i_mon i) c (named d)"
    by (rule conjunct2[OF twins_low(2)[OF c_sel4_follows assms(1) low]])
  then show ?thesis using low unfolding low_domains_def by simp
qed

lemma alone_covered:
  assumes t: "twins i (c_sel4 i) pool L v v' c (k, w, t) c' (k', w', t')" and room: "in_reach (shown_of (c_plat c))"
    and step: "alone i (low_domains L c) (low_tools L) (k, w) (k1, w1)"
  shows "\<exists>c1 t1 c1' t1'. twins i (c_sel4 i) pool L v v' c1 (k1, w1, t1) c1' (k', w', t1') \<and> data_only c c1 \<and> data_only c' c1'"
  using step unfolding alone_def prod.case
proof (elim disjE exE bexE conjE)
  fix g m h g1 d
  assume s: "k = ((g, m), h)" "k1 = ((g1, m), h)" "w1 = w" "(g, g1) \<in> small_steps {d}" "d \<in> low_domains L c \<longrightarrow> (\<forall>x \<in> objects. text_of g1 x = text_of g x)"
  from domain_alone[OF numbers tight t[unfolded s(1)] room s(4)] s(5) show ?thesis unfolding s(2,3) low_domains_def by blast
next
  assume "((k, w, ()), (k1, w1, ())) \<in> monitor_quiet"
  from monitor_alone[OF numbers tight t this] show ?thesis using data_only_steps(1) by blast
next
  fix x act assume s: "x \<in> tools" "((k, w, ()), (k1, w1, ())) \<in> server_does x act" "x \<in> low_tools L \<longrightarrow> act = Rests"
    "may_fill (\<lambda>y. y \<in> objects \<longrightarrow> c_fills (config_of i) (i_names i) (c_obj_name (i_names i) x) y) act"
  from server_alone[OF numbers tight t s(1,2,4)] s(3) show ?thesis unfolding low_tools_def by blast
qed

lemma hidden_here:
  assumes "stands (c_sel4 i q) (((g, m), h), w, t) c" shows "hidden (snd (fst g))"
proof -
  obtain r where r: "kernel_shows sel4_served (((g, m), h), w, told_of c) r (told_of c)" using kernel_here(2)[OF numbers assms] by blast
  then have "contents_part sel4_served (((g, m), h), w, told_of c) r (told_of c)" unfolding kernel_shows_def by blast
  then show ?thesis unfolding contents_part_def sel4_served_def sel4_memory_def shows_contents_def by simp
qed

text \<open>The rest of a step that both runs take with the same domain: no other domain in \<open>D\<close> loses anything.\<close>

lemma rest_alike:
  assumes "\<forall>e \<in> D - W1. e \<notin> W \<and> (e = d \<or> alike e g g1 \<and> alike e g' g1')" "\<forall>e \<in> D - W. alike e g g'" "alike d g1 g1'"
  shows "\<forall>e \<in> D - W1. alike e g1 g1'"
proof
  fix e assume e: "e \<in> D - W1"
  show "alike e g1 g1'"
  proof (cases "e = d")
    case True
    then show ?thesis using assms(3) by simp
  next
    case False
    then have x: "alike e g g1" "alike e g' g1'" "alike e g g'" using assms(1,2) e by blast+
    show ?thesis by (rule alike_trans[OF alike_sym[OF x(1)] alike_trans[OF x(3,2)]])
  qed
qed

theorem pair_step_covered:
  assumes p: "pair L v v' W c (k, w, t) c' (k', w', t')"
    and mapped: "\<forall>d \<in> low_domains L c. reads_mapped (shown_of (c_plat c)) d \<and> reads_mapped (shown_of (c_plat c')) d"
    and step: "pair_step i (low_domains L c) (low_tools L) ((k, w), (k', w'), W) ((k1, w1), (k1', w1'), W1)"
  shows "\<exists>c1 t1 c1' t1'. pair L v v' W1 c1 (k1, w1, t1) c1' (k1', w1', t1') \<and> data_only c c1 \<and> data_only c' c1'"
proof -
  let ?D = "low_domains L c"
  have t: "twins i (c_sel4 i) pool L v v' c (k, w, t) c' (k', w', t')" and room: "in_reach (shown_of (c_plat c))" "in_reach (shown_of (c_plat c'))"
    and same: "\<forall>d \<in> ?D - W. alike d (fst (fst k)) (fst (fst k'))" using p unfolding pair_def by simp_all
  obtain prog es y prog' es' y' where f: "stands (c_sel4 i prog) (k, w, told_of c) c" "stands (c_sel4 i prog') (k', w', told_of c') c'"
    by (rule twin_facts[OF numbers t]) blast
  have spare: "alike d (fst (fst k)) g1" if "spared d (fst (fst k)) g1" for d g1
    by (rule spared_alike[of prog _ "snd (fst k)" "snd k" w "told_of c" c]) (use f(1) that in simp_all)
  have spare': "alike d (fst (fst k')) g1" if "spared d (fst (fst k')) g1" for d g1
    by (rule spared_alike[of prog' _ "snd (fst k')" "snd k'" w' "told_of c'" c']) (use f(2) that in simp_all)
  have self: "alike d (fst (fst k)) (fst (fst k))" for d
    by (rule alike_refl_low[of prog _ "snd (fst k)" "snd k" w "told_of c" c]) (use f(1) in simp)
  have self': "alike d (fst (fst k')) (fst (fst k'))" for d
    by (rule alike_refl_low[of prog' _ "snd (fst k')" "snd k'" w' "told_of c'" c']) (use f(2) in simp)
  have so: "?thesis" if "twins i (c_sel4 i) pool L v v' c1 (k1, w1, t1) c1' (k1', w1', t1')" "data_only c c1" "data_only c' c1'"
    "\<forall>d \<in> ?D - W1. alike d (fst (fst k1)) (fst (fst k1'))" for c1 t1 c1' t1'
  proof -
    have "pair L v v' W1 c1 (k1, w1, t1) c1' (k1', w1', t1')"
      unfolding pair_def low_after[OF that(2)] room_after[OF that(2)] room_after[OF that(3)] using that room by simp
    then show ?thesis using that(2,3) by blast
  qed
  from step show ?thesis
  proof (cases rule: pair_step.cases)
    case first
    then have s: "alone i ?D (low_tools L) (k, w) (k1, w1)" "k1' = k'" "w1' = w'" "\<forall>d \<in> ?D - W1. d \<notin> W \<and> spared d (fst (fst k)) (fst (fst k1))" by simp_all
    obtain c1 t1 c1' t1' where n: "twins i (c_sel4 i) pool L v v' c1 (k1, w1, t1) c1' (k', w', t1')" "data_only c c1" "data_only c' c1'"
      using alone_covered[OF t room(1) s(1)] by blast
    have a: "\<forall>d \<in> ?D - W1. alike d (fst (fst k1)) (fst (fst k'))" by (rule still_alike[OF same]) (use s(4) spare self' in blast)
    show ?thesis by (rule so[OF n(1)[folded s(2,3)] n(2,3)]) (use a in \<open>simp only: s(2)\<close>)
  next
    case second
    then have s: "alone i ?D (low_tools L) (k', w') (k1', w1')" "k1 = k" "w1 = w" "\<forall>d \<in> ?D - W1. d \<notin> W \<and> spared d (fst (fst k')) (fst (fst k1'))" by simp_all
    have D: "low_domains L c' = ?D" by (intro equalityI subsetI, rule low_too[OF twins_sym[OF c_sel4_follows t]], assumption, rule low_too[OF t])
    obtain c1 t1 c1' t1' where n: "twins i (c_sel4 i) pool L v' v c1' (k1', w1', t1') c1 (k, w, t1)" "data_only c' c1'" "data_only c c1"
      using alone_covered[OF twins_sym[OF c_sel4_follows t] room(2), unfolded D, OF s(1)] by blast
    have a: "\<forall>d \<in> ?D - W1. alike d (fst (fst k)) (fst (fst k1'))" by (rule still_alike[OF same]) (use s(4) spare' self in blast)
    show ?thesis by (rule so[OF twins_sym[OF c_sel4_follows n(1)[folded s(2,3)]] n(3,2)]) (use a in \<open>simp only: s(2)\<close>)
  next
    case (compute d uop g g1 g' g1' m h m' h')
    then have s: "k = ((g, m), h)" "k1 = ((g1, m), h)" "w1 = w" "k' = ((g', m'), h')" "k1' = ((g1', m'), h')" "w1' = w'"
      and d: "d \<in> ?D" "d \<notin> W" and rest: "\<forall>e \<in> ?D - W1. e \<notin> W \<and> (e = d \<or> spared e g g1 \<and> spared e g' g1')" by simp_all
    have a: "alike d g g'" using same d unfolding s by simp
    have r: "reads_mapped (shown_of (c_plat c)) d" "reads_mapped (shown_of (c_plat c')) d" using mapped d(1) by blast+
    note both = computes_alike[OF t[unfolded s(1,4)] room d(1) r a compute(9-13)]
    have steps: "(g, g1) \<in> small_steps {d}" "(g', g1') \<in> small_steps {d}" using compute(10,11) unfolding computes_def by blast+
    have low: "c_taint (i_names i) (i_mon i) c (named d) \<subseteq> L" using d(1) unfolding low_domains_def by simp
    obtain c1 c1' where n: "twins i (c_sel4 i) pool L v v' c1 (((g1, m), h), w, told_of c1) c1' (((g1', m'), h'), w', told_of c1')" "data_only c c1" "data_only c' c1'"
      using domain_both[OF numbers tight t[unfolded s(1,4)] room steps low both(2)] by blast
    have all: "\<forall>e \<in> ?D - W1. alike e g1 g1'"
      by (rule rest_alike[OF _ same[unfolded s fst_conv] both(1)]) (use rest spare[unfolded s fst_conv] spare'[unfolded s fst_conv] in blast)
    show ?thesis by (rule so[OF n(1)[folded s(2,3,5,6)] n(2,3)]) (use all in \<open>simp only: s(2,5) fst_conv\<close>)
  next
    case (request d g g1 g' g1' ev m h m' h')
    then have s: "k = ((g, m), h)" "k1 = ((g1, m), h)" "w1 = w" "k' = ((g', m'), h')" "k1' = ((g1', m'), h')" "w1' = w'"
      and d: "d \<in> ?D" "d \<notin> W" and pages: "objects \<noteq> {}" and steps: "(g, g1) \<in> domain_steps {d}" "(g', g1') \<in> domain_steps {d}"
      and ev: "enters_with ev d g" "enters_with ev d g'" and holds: "holds_same (thread d) (snd (fst g)) (snd (fst g'))"
      and kept: "own_kept d (snd (fst g)) (snd (fst g1))" "own_kept d (snd (fst g')) (snd (fst g1'))"
      and rest: "\<forall>e \<in> ?D - W1. e \<notin> W \<and> (e = d \<or> spared e g g1 \<and> spared e g' g1')" by simp_all
    have a: "alike d g g'" using same d unfolding s by simp
    note at = f(1)[unfolded s(1)] and at' = f(2)[unfolded s(4)]
    note here = state_shown(2)[OF at] and here' = state_shown(2)[OF at']
    have hid: "hidden (snd (fst g))" "hidden (snd (fst g'))" by (rule hidden_here[OF at], rule hidden_here[OF at'])
    then have home: "own_mappings aag (pasObjectAbs aag mt) (snd (fst g))" "own_mappings aag (pasObjectAbs aag mt) (snd (fst g'))"
      using pages unfolding hidden_def by blast+
    have both: "alike d g1 g1'" by (rule same_request_alike[OF steps(1) here ev(1) home(1) kept(1) steps(2) here' ev(2) home(2) kept(2) a holds])
    have texts: "text_of g1 x = text_of g x" "text_of g1' x = text_of g' x" if "x \<in> objects" for x
      unfolding text_of_def by (simp_all only: entry_pages[OF steps(1) here ev(1) hid(1) that] entry_pages[OF steps(2) here' ev(2) hid(2) that])
    have small: "(g, g1) \<in> small_steps {d}" "(g', g1') \<in> small_steps {d}"
      using steps entry_pages[OF steps(1) here ev(1) hid(1)] entry_pages[OF steps(2) here' ev(2) hid(2)] unfolding small_steps_def one_page_def by blast+
    have low: "c_taint (i_names i) (i_mon i) c (named d) \<subseteq> L" using d(1) unfolding low_domains_def by simp
    have still: "text_of g1 x = text_of g1' x \<and> text_of g x = text_of g' x"
      if "x \<in> objects" "text_of g1 x \<noteq> text_of g x \<or> text_of g1' x \<noteq> text_of g' x" for x using texts[OF that(1)] that(2) by simp
    obtain c1 c1' where n: "twins i (c_sel4 i) pool L v v' c1 (((g1, m), h), w, told_of c1) c1' (((g1', m'), h'), w', told_of c1')" "data_only c c1" "data_only c' c1'"
      using domain_both[OF numbers tight t[unfolded s(1,4)] room small low still] by blast
    have all: "\<forall>e \<in> ?D - W1. alike e g1 g1'"
      by (rule rest_alike[OF _ same[unfolded s fst_conv] both]) (use rest spare[unfolded s fst_conv] spare'[unfolded s fst_conv] in blast)
    show ?thesis by (rule so[OF n(1)[folded s(2,3,5,6)] n(2,3)]) (use all in \<open>simp only: s(2,5) fst_conv\<close>)
  next
    case (serve x act)
    obtain c1 c1' where n: "twins i (c_sel4 i) pool L v v' c1 (k1, w1, told_of c1) c1' (k1', w1', told_of c1')" "data_only c c1" "data_only c' c1'"
      using server_both[OF numbers tight t serve(1-4)] by blast
    have a: "\<forall>d \<in> ?D - W1. alike d (fst (fst k1)) (fst (fst k1'))" by (rule still_alike[OF same]) (use serve(5) spare spare' in blast)
    show ?thesis by (rule so[OF n a])
  next
    case (settle d)
    then have s: "k1 = k" "w1 = w" "k1' = k'" "w1' = w'" "W1 = W - {d}" "alike d (fst (fst k)) (fst (fst k'))" by simp_all
    have a: "\<forall>e \<in> ?D - W1. alike e (fst (fst k1)) (fst (fst k1'))"
    proof
      fix e assume "e \<in> ?D - W1"
      then show "alike e (fst (fst k1)) (fst (fst k1'))" using same s(6) unfolding s(1,3,5) by (cases "e = d") simp_all
    qed
    show ?thesis by (rule so[OF t[folded s(1-4)] data_only_steps(1) data_only_steps(1) a])
  qed
qed

text \<open>
  The main result. Two runs have started with different secrets. They take any number of steps, in which only the domains and tools within \<open>L\<close> have
  to do the same. Then the two runs still look the same at \<open>L\<close>.
\<close>

theorem pair_covered:
  assumes p: "pair L v v' W c (k, w, t) c' (k', w', t')"
    and mapped: "\<forall>d \<in> low_domains L c. reads_mapped (shown_of (c_plat c)) d \<and> reads_mapped (shown_of (c_plat c')) d"
    and steps: "(pair_step i (low_domains L c) (low_tools L))\<^sup>*\<^sup>* ((k, w), (k', w'), W) ((k1, w1), (k1', w1'), W1)"
  shows "\<exists>c1 t1 c1' t1'. pair L v v' W1 c1 (k1, w1, t1) c1' (k1', w1', t1') \<and> data_only c c1 \<and> data_only c' c1'"
  using steps
proof (induction "((k1, w1), (k1', w1'), W1)" arbitrary: k1 w1 k1' w1' W1 rule: rtranclp_induct)
  case base
  then show ?case using p data_only_steps(1) by blast
next
  case (step z)
  obtain k2 w2 k2' w2' W2 where z: "z = ((k2, w2), (k2', w2'), W2)" by (metis prod.exhaust)
  obtain c2 t2 c2' t2' where two: "pair L v v' W2 c2 (k2, w2, t2) c2' (k2', w2', t2')" "data_only c c2" "data_only c' c2'" using step.hyps(3)[OF z] by blast
  have m: "\<forall>d \<in> low_domains L c2. reads_mapped (shown_of (c_plat c2)) d \<and> reads_mapped (shown_of (c_plat c2')) d"
    using mapped unfolding low_after[OF two(2)] reads_mapped_def data_only_frame(2,3)[OF two(2)] data_only_frame(2,3)[OF two(3)] .
  from pair_step_covered[OF two(1) m step.hyps(2)[unfolded z, folded low_after[OF two(2)]]] show ?case using data_only_trans two(2,3) by blast
qed

text \<open>What the two runs have in common: all that can be seen at \<open>L\<close>, and what each domain within \<open>L\<close> has to itself.\<close>

theorem pair_same:
  assumes "pair L v v' W c k c' k'"
  shows "c_low i L c = c_low i L c'" and "d \<in> low_domains L c \<Longrightarrow> d \<notin> W \<Longrightarrow> alike d (fst (fst (fst k))) (fst (fst (fst k')))"
  using assms twins_low(1)[OF c_sel4_follows] unfolding pair_def by blast+

text \<open>Two runs can start in any two states that show what the boot task promises. The domains within \<open>L\<close> must start with the same registers and memory.\<close>

theorem pair_starts:
  assumes "boots i v a" "s_grants (shown_of (c_plat a)) = (\<lambda>_ _. None)" "kernel_shows sel4_served k (shown_of (c_plat a)) (told_of a)"
    and "boots i v' a'" "s_grants (shown_of (c_plat a')) = (\<lambda>_ _. None)" "kernel_shows sel4_served k' (shown_of (c_plat a')) (told_of a')"
    and "ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v'))"
    and "\<forall>d \<in> low_domains L a - W. alike d (fst (fst (fst k))) (fst (fst (fst k')))"
  shows "pair L v v' W a k a' k'"
proof -
  have s: "stands (c_sel4 i q) k a" "stands (c_sel4 i q) k' a'" for q
    unfolding stands_def c_sel4_def on_c_parts set_aside_shows looking_parts using assms(3,6) but_at_refl by blast+
  have "twins i (c_sel4 i) pool L v v' a k a' k'" by (rule twins_start[OF c_sel4_follows assms(1,2) s(1) assms(4,5) s(2) assms(7)])
  then show ?thesis unfolding pair_def using assms(2,5,8) by (simp add: in_reach_def)
qed

text \<open>
  Both runs may go on with the same request to the monitor. The set \<open>W\<close> is then chosen again, so nothing is claimed of what the monitor's calls do to
  the registers and the private memory of a domain.
\<close>

theorem pair_request:
  assumes p: "pair L v v' W c k c' k'"
    and one: "real_step i (c_sel4 i prog) prog (Ask q) (c, k) (b, h)" "c_works (Ask q) c b"
      "\<And>s. c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c s \<Longrightarrow> fits (config_of i) (limits_of i pool) prog (Ask q) (see_run s)"
    and two: "real_step i (c_sel4 i prog') prog' (Ask q) (c', k') (b', h')" "c_works (Ask q) c' b'"
      "\<And>s. c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c' s \<Longrightarrow> fits (config_of i) (limits_of i pool) prog' (Ask q) (see_run s)"
    and room: "in_reach (shown_of (c_plat b))" "in_reach (shown_of (c_plat b'))"
    and same: "\<forall>d \<in> low_domains L b - W1. alike d (fst (fst (fst h))) (fst (fst (fst h')))"
  shows "pair L v v' W1 b h b' h'"
proof -
  have any: "real_step i (c_sel4 i r) r (Ask q) x y" if "real_step i (c_sel4 i p) p (Ask q) x y" for p r x y
  proof -
    have "k_runs (c_sel4 i r) cs = k_runs sel4_served cs" for r cs
      by (induction cs) (simp_all add: c_sel4_def on_c_def set_aside_fields looking_fields)
    then show ?thesis using that unfolding real_step_def cstep_def by (simp add: by_monitor_def split: prod.splits)
  qed
  have fit: "fits (config_of i) (limits_of i pool) r (Ask q) s" if "fits (config_of i) (limits_of i pool) p (Ask q) s" for p r s
    using that by (cases q) simp_all
  have "twins i (c_sel4 i) pool L v v' b h b' h'"
    by (rule twins_ask[OF c_sel4_follows tight _ any[OF one(1)] one(2) fit[OF one(3)] any[OF two(1)] two(2) fit[OF two(3)]]) (use p in \<open>simp add: pair_def\<close>)
  then show ?thesis unfolding pair_def using room same by blast
qed

end

end

end
