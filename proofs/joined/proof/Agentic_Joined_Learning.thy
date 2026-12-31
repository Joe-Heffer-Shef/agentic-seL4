(*
 * What a domain finds in memory on seL4 is within what sel4_confidentiality keeps the same. So the next step of its
 * program can be the same in both runs.
 *)

theory Agentic_Joined_Learning
  imports Agentic_Joined_Example
begin

section \<open>A domain that can read a page has a grant to read it\<close>

lemma memory_rights_reads:
  assumes p16: "pd < 16" and n64: "slots_C (get_c_pd s m pd) \<le> 64" and w: "c_memory_rights s m pd ob AND 1 \<noteq> 0"
  obtains sl where "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)" "live_C (get_c_cap s m pd sl) \<noteq> 0"
    "object_C (get_c_cap s m pd sl) = ob" "rights_C (get_c_cap s m pd sl) AND 1 \<noteq> 0"
proof -
  have "\<exists>k. 1 \<le> k \<and> k \<le> n \<and> live_C (get_c_cap s m pd (of_nat k)) \<noteq> 0 \<and>
      object_C (get_c_cap s m pd (of_nat k)) = ob \<and> rights_C (get_c_cap s m pd (of_nat k)) AND 1 \<noteq> 0"
    if "c_memory_rights_upto s m pd ob n AND 1 \<noteq> 0" for n
    using that
  proof (induction n)
    case (Suc n)
    let ?c = "get_c_cap s m pd (of_nat (Suc n))"
    show ?case
    proof (cases "c_memory_rights_upto s m pd ob n AND 1 \<noteq> 0")
      case True
      then show ?thesis using Suc.IH le_SucI by blast
    next
      case False
      have "(x OR (r AND k)) AND 1 = (x AND 1) OR (r AND 1 AND k)" for x r k :: "32 word"
        by (auto simp: bit_eq_iff bit_simps)
      then have "live_C ?c \<noteq> 0" "object_C ?c = ob" "rights_C ?c AND 1 \<noteq> 0"
        using False Suc.prems by (auto simp: Let_def split: if_splits)
      then show ?thesis by (intro exI[of _ "Suc n"]) simp
    qed
  qed simp
  then obtain k where k: "1 \<le> k" "k \<le> unat (slots_C (get_c_pd s m pd))"
      "live_C (get_c_cap s m pd (of_nat k)) \<noteq> 0" "object_C (get_c_cap s m pd (of_nat k)) = ob"
      "rights_C (get_c_cap s m pd (of_nat k)) AND 1 \<noteq> 0"
    using w unfolding c_memory_rights_def by blast
  have "unat (slots_C (get_c_pd s m pd)) \<le> 64" using n64 by (simp add: word_le_nat_alt)
  then have n: "unat (of_nat k :: 32 word) = k" using k(2) by (simp add: unat_of_nat)
  show ?thesis by (rule that[of "of_nat k"]) (use k n in \<open>simp_all add: word_le_nat_alt\<close>)
qed

theorem read_by_grant:
  assumes rel: "c_rel g cf m np no c x" and pd: "pd < pd_cnt (c_mem c) m" and ob: "ob < obj_cnt (c_mem c) m"
    and kind: "g_kind g (c_obj_name cf ob) = Some Buffer" "g_server g (c_obj_name cf ob) \<noteq> Some (c_pd_name cf pd)"
    and w: "plat_access (c_plat c) ob pd AND 1 \<noteq> 0"
  obtains sl r b where "plat_caps (c_plat c) pd sl = Some (ob, r, b)" "r AND 1 \<noteq> 0" "1 \<le> sl" "sl \<le> slots_C (get_c_pd (c_mem c) m pd)"
proof -
  obtain st where st: "cfg st = g" "op_state_rel cf m {} {} (c_mem c) st" by (rule c_relD[OF rel])
  let ?oc = "get_c_obj (c_mem c) m ob"
  obtain ao where ao: "m_objects st (c_obj_name cf ob) = Some ao" "obj_rel cf (c_plat c) (pd_cnt (c_mem c) m) ob ?oc ao"
    by (rule op_state_rel_obj[OF st(2) ob])
  have k: "o_kind ao = to_kind (kind_C ?oc)" "o_server ao = to_server (c_pd_name cf) (server_C ?oc)" using ao(2) unfolding obj_rel_def by blast+
  have buf: "to_kind (kind_C ?oc) = Buffer" using kind(1) ao(1) k(1) unfolding st(1)[symmetric] by (simp add: cfg_def)
  have pd16: "pd < 16" using pd op_state_relD(7)[OF st(2)] by simp
  have srv: "pd \<noteq> server_C ?oc"
  proof
    assume e: "pd = server_C ?oc"
    then have "server_C ?oc \<noteq> 0xFFFFFFFF" using pd16 by auto
    then have "g_server g (c_obj_name cf ob) = Some (c_pd_name cf pd)"
      using ao(1) k(2) e unfolding st(1)[symmetric] by (simp add: cfg_def obj_field_def to_server_def)
    then show False using kind(2) by blast
  qed
  have "plat_access (c_plat c) ob pd = c_memory_rights (c_mem c) m pd ob"
    using op_state_relD(2)[OF st(2)] ob pd buf srv unfolding kernel_rel_def Let_def by blast
  then have w': "c_memory_rights (c_mem c) m pd ob AND 1 \<noteq> 0" using w by simp
  obtain sl where sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd (c_mem c) m pd)" "live_C (get_c_cap (c_mem c) m pd sl) \<noteq> 0"
    "object_C (get_c_cap (c_mem c) m pd sl) = ob" "rights_C (get_c_cap (c_mem c) m pd sl) AND 1 \<noteq> 0"
    by (rule memory_rights_reads[OF pd16 op_state_rel_slots[OF st(2) pd] w'])
  have "plat_caps (c_plat c) pd sl = Some (ob, rights_C (get_c_cap (c_mem c) m pd sl), badge_C (get_c_cap (c_mem c) m pd sl))"
    using op_state_relD(2)[OF st(2)] pd sl unfolding kernel_rel_def Let_def by simp
  then show ?thesis using that sl by blast
qed

text \<open>The label of memory that a domain has a grant to read is within the taint of the domain.\<close>

theorem read_within_taint:
  assumes rel: "c_rel g cf m np no c x" and pd: "pd < pd_cnt (c_mem c) m"
    and grant: "plat_caps (c_plat c) pd sl = Some (ob, r, b)" "r AND 1 \<noteq> 0" "1 \<le> sl" "sl \<le> slots_C (get_c_pd (c_mem c) m pd)"
    and mem: "is_mem g (c_obj_name cf ob)"
  shows "g_label g (c_obj_name cf ob) \<subseteq> c_taint cf m c (c_pd_name cf pd)"
proof -
  let ?p = "c_pd_name cf pd"
  have u: "of_nat (unat sl) = sl" by simp
  have "1 \<le> unat sl \<and> unat sl \<le> unat (slots_C (get_c_pd (c_mem c) m pd))" using grant(3,4) by (simp add: word_le_nat_alt)
  then have "c_held cf m c ?p (unat sl) = Some (c_obj_name cf ob, bits_to_rights r)"
    unfolding c_held_def c_rel_awake(1)[OF rel pd] using grant(1) by simp
  then obtain a where a: "y_caps (see_run x) ?p (unat sl) = Some a" "k_obj a = c_obj_name cf ob" "k_rights a = bits_to_rights r"
    unfolding c_rel_held[OF rel] by auto
  have "labelled g (see_run x)" using rel unfolding c_rel_def Agentic_Authority.plain_def by blast
  from labelledD(2)[OF this a(1)] have "g_label g (c_obj_name cf ob) \<subseteq> y_taint (see_run x) ?p"
    using a(2,3) mem grant(2) by (simp add: bits_to_rights_def)
  then show ?thesis unfolding c_rel_taint[OF rel] .
qed

text \<open>Whoever may look at \<open>L\<close> finds the same contents in both states.\<close>

lemma low_contents:
  assumes rel: "c_rel g cf m np no c x" "c_rel g cf m np no c' x'" and ob: "ob < obj_cnt (c_mem c) m" "ob < obj_cnt (c_mem c') m"
    and same: "c_view g cf m c L = c_view g cf m c' L" and low: "g_label g (c_obj_name cf ob) \<subseteq> L"
  shows "plat_contents (c_plat c) ob = plat_contents (c_plat c') ob"
proof -
  have at: "c_ob cf m e (c_obj_name cf ob) = Some ob" if r: "c_rel g cf m np no e y" and o: "ob < obj_cnt (c_mem e) m" for e y
  proof -
    obtain st where st: "op_state_rel cf m {} {} (c_mem e) st" "c_cfg_ok cf" by (rule c_relD[OF r])
    have n: "obj_cnt (c_mem e) m \<le> 32" by (rule op_state_relD(8)[OF st(1)])
    show ?thesis
    proof (cases rule: c_ob_cases[OF st(2) n, of "c_obj_name cf ob"])
      case 1 then show ?thesis using o by blast
    next
      case (2 ob') then show ?thesis using o n obj_name_eq'[OF st(2), of ob ob'] by simp
    qed
  qed
  show ?thesis using fun_cong[OF same, of "c_obj_name cf ob"] low unfolding c_view_def at[OF rel(1) ob(1)] at[OF rel(2) ob(2)] by simp
qed

section \<open>Two runs on seL4\<close>

context sel4_served
begin

text \<open>
  \<open>reads_mapped s d\<close>: no access that the domain \<open>d\<close> has is to write alone. The hardware cannot give that. \<open>platform_sel4.c\<close> refuses it, which
  is not proved here.
\<close>

definition reads_mapped :: "32 word shown \<Rightarrow> 'd \<Rightarrow> bool" where
  "reads_mapped s d \<longleftrightarrow> (\<forall>x. (x, d) \<in> shared \<and> x \<notin> stores \<and> s_access s x (num d) \<noteq> 0 \<longrightarrow> s_access s x (num d) AND 1 \<noteq> 0)
     \<and> (\<forall>sl x r b. s_grants s (num d) sl = Some (x, r, b) \<and> x \<in> stores \<and> r AND 3 \<noteq> 0 \<longrightarrow> r AND 1 \<noteq> 0)"

text \<open>
  The core knows the contents of a page as a string, which \<open>as_text\<close> makes of the bytes. \<open>wording_tells d s s'\<close>: pages with the same string have the same
  bytes. It holds if \<open>as_text\<close> loses nothing.
\<close>

definition wording_tells :: "'d \<Rightarrow> det_state \<Rightarrow> det_state \<Rightarrow> bool" where
  "wording_tells d s s' \<longleftrightarrow> (\<forall>x. (x, d) \<in> shared \<and> as_text (page_bytes s x) = as_text (page_bytes s' x) \<longrightarrow> page_bytes s x = page_bytes s' x)"

lemma wording_tells_inj: "inj as_text \<Longrightarrow> wording_tells d s s'"
  unfolding wording_tells_def by (auto dest: injD)

lemma state_shown:
  assumes "stands (c_sel4 i prog) (((g, m), h), w, t) c"
  shows "held_as h (plat_caps (c_plat c))" "pages_in_place g (full_access (plat_access (c_plat c)) h)"
    and "x \<in> objects \<Longrightarrow> plat_contents (c_plat c) x = as_text (page_bytes (snd (fst g)) x)"
proof -
  obtain r where r: "but_at (sanitisers i) (shown_of (c_plat c)) r" "kernel_shows sel4_served (((g, m), h), w, t) r (told_of c)"
    using assms unfolding stands_def c_sel4_def on_c_parts set_aside_shows looking_parts by blast
  have parts: "Agentic_Kernel_View.memory_part sel4_served (((g, m), h), w, t) r (told_of c)" "contents_part sel4_served (((g, m), h), w, t) r (told_of c)"
    using r(2) unfolding kernel_shows_def by blast+
  note same = but_at_same[OF r(1)]
  show "held_as h (plat_caps (c_plat c))" "pages_in_place g (full_access (plat_access (c_plat c)) h)"
    using parts(1) unfolding served_parts fst_conv memory_part_shown same(2,3) by (simp_all add: shown_of_def)
  show "plat_contents (c_plat c) x = as_text (page_bytes (snd (fst g)) x)" if "x \<in> objects"
    using parts(2) that same(4) unfolding contents_part_def sel4_served_def sel4_memory_def shows_contents_def by (simp add: shown_of_def)
qed

text \<open>
  Two states of the C monitor on seL4. Whoever may look at \<open>L\<close> finds the same buffers and stores in both. The taint of a domain is within \<open>L\<close>. Then each
  shared page that the domain can read has the same contents in both.
\<close>

lemma reads_alike:
  assumes numbers: "same_numbers i"
    and stands: "stands (c_sel4 i prog) (((g, m), h), w, t) c"
    and rel: "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c y" "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c' y'"
    and view: "c_view (config_of i) (i_names i) (i_mon i) c L = c_view (config_of i) (i_names i) (i_mon i) c' L"
    and taint: "c_taint (i_names i) (i_mon i) c (named d) \<subseteq> L"
    and slots: "filled (i_mon i) c" and mapped: "reads_mapped (shown_of (c_plat c)) d"
    and can: "can_read (full_access (plat_access (c_plat c)) h) x d"
  shows "plat_contents (c_plat c) x = plat_contents (c_plat c') x"
proof -
  note first = state_shown[OF stands]
  have cnt: "i_pds i \<le> pd_cnt (c_mem c) (i_mon i)" "i_count i \<le> obj_cnt (c_mem c) (i_mon i)" "i_count i \<le> obj_cnt (c_mem c') (i_mon i)"
    using rel unfolding c_rel_def by blast+
  have n: "num d < i_pds i" "c_pd_name (i_names i) (num d) = named d" using numbers unfolding same_numbers_def by blast+
  have pd: "num d < pd_cnt (c_mem c) (i_mon i)" using n(1) cnt(1) by simp
  have pd16: "num d < 16" by (rule c_relD[OF rel(1)]) (use pd in simp)
  have x: "(x, d) \<in> shared" "full_access (plat_access (c_plat c)) h x d \<noteq> 0" using can unfolding can_read_def by blast+
  have at: "x < i_count i" "x \<in> objects" using numbers x(1) unfolding same_numbers_def objects_def by (auto intro: rev_image_eqI)
  obtain sl r b where grant: "plat_caps (c_plat c) (num d) sl = Some (x, r, b)" "r AND 1 \<noteq> 0" "1 \<le> sl" "sl \<le> slots_C (get_c_pd (c_mem c) (i_mon i) (num d))"
    and mem: "is_mem (config_of i) (c_obj_name (i_names i) x)"
  proof (cases "x \<in> stores")
    case True
    have "\<exists>sl r. h (d, sl) = Some (x, r) \<and> (r AND 1 \<noteq> 0 \<or> r AND 2 \<noteq> 0)"
    proof (rule ccontr)
      assume "\<not> ?thesis"
      then have "\<not> (\<exists>sl r. h (d, sl) = Some (x, r) \<and> r AND 1 \<noteq> 0)" "\<not> (\<exists>sl r. h (d, sl) = Some (x, r) \<and> r AND 2 \<noteq> 0)" by blast+
      then have "store_rights h x d = 0" unfolding store_rights_def by (simp only: if_False) simp
      then show False using x(2) True unfolding full_access_def by simp
    qed
    then obtain sl r where h: "h (d, sl) = Some (x, r)" and some: "r AND 1 \<noteq> 0 \<or> r AND 2 \<noteq> 0" by blast
    have r: "r \<noteq> 0" using some by auto
    then obtain r0 b where g: "plat_caps (c_plat c) (num d) sl = Some (x, r0, b)" "r = r0 AND 3"
      using first(1) h unfolding held_as_def by (auto split: option.splits if_splits)
    have r1: "r0 AND 1 \<noteq> 0" using mapped g(1) r[unfolded g(2)] True unfolding reads_mapped_def by (simp add: shown_of_def) blast
    have "1 \<le> sl \<and> sl \<le> slots_C (get_c_pd (c_mem c) (i_mon i) (num d))"
      using slots g(1) pd16 unfolding filled_def by blast
    moreover have "is_mem (config_of i) (c_obj_name (i_names i) x)" using numbers x(1) True unfolding same_numbers_def is_mem_def by auto
    ultimately show ?thesis using that g(1) r1 by blast
  next
    case False
    have a: "plat_access (c_plat c) x (num d) AND 1 \<noteq> 0" using mapped x False unfolding reads_mapped_def full_access_def by (simp add: shown_of_def)
    have k: "g_kind (config_of i) (c_obj_name (i_names i) x) = Some Buffer" "g_server (config_of i) (c_obj_name (i_names i) x) \<noteq> Some (c_pd_name (i_names i) (num d))"
      using numbers x(1) False unfolding same_numbers_def by auto
    have "x < obj_cnt (c_mem c) (i_mon i)" using at(1) cnt(2) by simp
    from read_by_grant[OF rel(1) pd this k a] that k(1) show ?thesis unfolding is_mem_def by blast
  qed
  have "g_label (config_of i) (c_obj_name (i_names i) x) \<subseteq> L" using read_within_taint[OF rel(1) pd grant mem] taint unfolding n(2) by blast
  from low_contents[OF rel _ _ view this] show ?thesis using at(1) cnt(2,3) by simp
qed

lemma same_sight_in_view:
  assumes numbers: "same_numbers i" and letters: "wording_tells d (snd (fst g)) (snd (fst g'))"
    and stands: "stands (c_sel4 i prog) (((g, m), h), w, t) c" "stands (c_sel4 i prog') (((g', m'), h'), w', t') c'"
    and rel: "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c y" "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c' y'"
    and view: "c_view (config_of i) (i_names i) (i_mon i) c L = c_view (config_of i) (i_names i) (i_mon i) c' L"
    and taint: "c_taint (i_names i) (i_mon i) c (named d) \<subseteq> L"
    and slots: "filled (i_mon i) c" and mapped: "reads_mapped (shown_of (c_plat c)) d"
    and own: "own_same d (snd (fst g)) (snd (fst g'))"
  shows "same_sight (snd (fst g)) (snd (fst g'))"
proof -
  note first = state_shown[OF stands(1)] and second = state_shown[OF stands(2)]
  have inv: "invs (snd (fst g))"
    using first(2) unfolding pages_in_place_def by (cases g; cases "fst g"; cases "snd g") (auto simp: may_run_def)
  have placed: "placed (snd (fst g)) (full_access (plat_access (c_plat c)) h)" using first(2) unfolding pages_in_place_def by blast
  show ?thesis
  proof (rule looks_the_same[OF placed inv own])
    fix x assume can: "can_read (full_access (plat_access (c_plat c)) h) x d"
    then have x: "(x, d) \<in> shared" unfolding can_read_def by blast
    then have at: "x \<in> objects" unfolding objects_def by (auto intro: rev_image_eqI)
    show "page_bytes (snd (fst g)) x = page_bytes (snd (fst g')) x"
      using reads_alike[OF numbers stands(1) rel view taint slots mapped can] first(3)[OF at] second(3)[OF at] letters x unfolding wording_tells_def by simp
  qed
qed

text \<open>
  Two runs of the C monitor on seL4, under the hypotheses of \<open>sel4_confidentiality\<close>. A domain has its turn in both. Its taint is within \<open>L\<close>.
  Its address space and its own memory are the same in both, which \<open>own_same\<close> says. The shared pages may hold anything. Then the program finds the
  same in all that it can read, shared pages included.
\<close>

theorem same_sight_in_both:
  fixes pool :: nat
  assumes numbers: "same_numbers i" and letters: "wording_tells d (snd (fst g)) (snd (fst g'))"
    and tight: "tight_config (config_of i)"
    and fits: "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v))"
      "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v'))"
    and runs: "real_run i (c_sel4 i prog) prog es v c (((g, m), h), w, t)" "real_run i (c_sel4 i prog) prog es v' c' (((g', m'), h'), w', t')"
    and low: "ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v'))"
    and released: "releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))"
    and taint: "c_taint (i_names i) (i_mon i) c (named d) \<subseteq> L"
    and slots: "filled (i_mon i) c" and mapped: "reads_mapped (shown_of (c_plat c)) d"
    and own: "own_same d (snd (fst g)) (snd (fst g'))"
  shows "same_sight (snd (fst g)) (snd (fst g'))"
proof -
  note same = sel4_confidentiality[OF tight fits runs low released]
  have view: "c_view (config_of i) (i_names i) (i_mon i) c L = c_view (config_of i) (i_names i) (i_mon i) c' L"
    using same unfolding c_low_def by simp
  note rel = c_run_rel[OF fits(1) conjunct2[OF real_run_stands[OF c_sel4_follows runs(1) fits(1)]]]
    and rel' = c_run_rel[OF fits(2) conjunct2[OF real_run_stands[OF c_sel4_follows runs(2) fits(2)]]]
  show ?thesis by (rule same_sight_in_view[OF numbers letters conjunct1[OF same] conjunct1[OF conjunct2[OF same]] rel rel' view taint slots mapped own])
qed

text \<open>So whatever the program does next in one run, it can do in the other too. It writes the same, and it finds the same again after that.\<close>

theorem same_next_step:
  fixes pool :: nat
  assumes "same_numbers i" "wording_tells d (snd (fst g)) (snd (fst g'))" "tight_config (config_of i)"
      "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v))"
      "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v'))"
      "real_run i (c_sel4 i prog) prog es v c (((g, m), h), w, t)" "real_run i (c_sel4 i prog) prog es v' c' (((g', m'), h'), w', t')"
      "ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v'))"
      "releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))"
      "c_taint (i_names i) (i_mon i) c (named d) \<subseteq> L" "filled (i_mon i) c" "reads_mapped (shown_of (c_plat c)) d" "own_same d (snd (fst g)) (snd (fst g'))"
    and step: "(r, s) \<in> fst (do_user_op uop tc (snd (fst g)))"
  shows "\<exists>s'. (r, s') \<in> fst (do_user_op uop tc (snd (fst g'))) \<and> same_sight s s'"
  by (rule program_step_same[OF same_sight_in_both[OF assms(1-13)] step])

end

section \<open>An example\<close>

text \<open>
  The hypotheses of \<open>same_next_step\<close> can hold. This is the start of \<open>sel4_confidentiality_nonvacuous\<close>, with the agent about to run. Both runs are the
  same one here, so the example shows only that no hypothesis rules out the others.
\<close>

context Arch
begin

theorem same_next_step_nonvacuous:
  fixes pool :: nat and said :: "(register \<Rightarrow> 64 word) \<Rightarrow> string"
  defines "i \<equiv> w_sys 2" and "v \<equiv> w_data ''''" and "prog \<equiv> \<lambda>_ _ _ _. DIdle"
  defines "ker \<equiv> sel4_served.c_sel4 example {Agent} example_use monitor_cnode 4 monitor_thread (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode)
    (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) (\<lambda>_. tool_endpoint) {1} 1 (\<lambda>_. 0) (\<lambda>_. 3) (\<lambda>_. agent_thread)
    (\<lambda>_. 1) (\<lambda>_. 9) (\<lambda>_. Agent) (\<lambda>_ _. 8) (\<lambda>_ _. 0x40000000) (\<lambda>_. tool_page) (\<lambda>_. False) {(0, ())}
    {} (\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written'') {} (\<lambda>_. c_pd_name w_cfg 0) said i"
  shows "sel4_served.same_numbers {1} (\<lambda>_ :: unit. 0) {(0, ())} {} (\<lambda>_. c_pd_name w_cfg 0) i"
    and "\<exists>c g t. run_fits (config_of i) (limits_of i pool) prog [] (see_run (model_of i v))
      \<and> real_run i (ker prog) prog [] v c (((g, Map.empty), Map.empty), (\<lambda>_. []), t) \<and> filled (i_mon i) c
      \<and> sel4_served.reads_mapped (\<lambda>_ :: unit. 0) {(0, ())} {} (shown_of (c_plat c)) ()
      \<and> sel4_memory.own_same (\<lambda>_ :: unit. agent_thread) (\<lambda>_. tool_page) {(0, ())} () (snd (fst g)) (snd (fst g))"
proof -
  interpret ex: sel4_served example "{Agent}" example_use monitor_cnode 4 monitor_thread "\<lambda>_ :: unit. 4" "\<lambda>_. agent_cnode"
    "\<lambda>_. 1" "\<lambda>_. 2" "\<lambda>_. 6" "\<lambda>_. tool_endpoint" "{1}" 1 "\<lambda>_. 0" "\<lambda>_. 3" "\<lambda>_. agent_thread"
    "\<lambda>_. 1" "\<lambda>_. 9" "\<lambda>_. Agent" "\<lambda>_ _. 8" "\<lambda>_ _. 0x40000000" "\<lambda>_. tool_page" "\<lambda>_. False" "{(0, ())}"
    "{}" "\<lambda>f. if f = (\<lambda>_. 0) then '''' else ''written''" "{}" "\<lambda>_. c_pd_name w_cfg 0" said
    by (rule example_served)
  have ker: "ker = ex.c_sel4 i" unfolding ker_def ..
  have "c_pd_name w_cfg 0 \<noteq> ''d1''" using pd_name_eq[OF w_cfg_ok, of 0 1] unfolding w_names by simp
  then show numbers: "ex.same_numbers i"
    unfolding ex.same_numbers_def i_def w_config_of by (simp add: w_sys_def w_names w_config_def)
  obtain a where a: "boots i v a" "shown_of (c_plat a) = at_start" using table_boots unfolding i_def v_def by blast
  let ?g = "((undefined :: user_context, agent_at_work), UserMode, None)"
  have start: "reached i (ex.c_sel4 i) pool v prog [] a (((?g, Map.empty), Map.empty), (\<lambda>_. []), told_of a) \<and> ex.in_reach (shown_of (c_plat a))"
    by (rule ex.start_covered[OF numbers a(1)]) (simp_all add: a(2) example_stands(1), simp add: at_start_def)
  note run = reached_run[OF conjunct1[OF start]]
  have f: "filled (i_mon i) a" using start unfolding reached_def by blast
  have m: "ex.reads_mapped (shown_of (c_plat a)) ()" unfolding ex.reads_mapped_def a(2) by (simp add: at_start_def)
  have o: "ex.own_same () (snd (fst ?g)) (snd (fst ?g))" unfolding ex.own_same_def by (simp add: agent_at_work_def)
  show "\<exists>c g t. run_fits (config_of i) (limits_of i pool) prog [] (see_run (model_of i v))
      \<and> real_run i (ker prog) prog [] v c (((g, Map.empty), Map.empty), (\<lambda>_. []), t) \<and> filled (i_mon i) c
      \<and> ex.reads_mapped (shown_of (c_plat c)) () \<and> ex.own_same () (snd (fst g)) (snd (fst g))"
    unfolding ker using run f m o by (intro exI conjI)
qed

end

end
