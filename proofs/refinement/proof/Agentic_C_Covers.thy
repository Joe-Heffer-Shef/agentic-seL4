(*
 * Whatever programs do between two requests is an event of the C proof. THM-18 is about runs of
 * events. Here a run that has reached a state is made longer by one more step, if a domain or a server
 * may make the change that the step makes. proofs/joined/ shows that no program on seL4 makes any other.
 *)

theory Agentic_C_Covers
  imports Agentic_C_Servers
begin

setup \<open>Cached_Theory_Simproc.init_thy\<close>

section \<open>Only slots that the monitor has filled hold a grant\<close>

text \<open>
  \<open>filled m c\<close>: the kernel holds nothing for a domain but in the slots that \<open>core.c\<close> counts. A domain on seL4 could use any
  slot, and the C proof lets it use only these. It holds at the start if the boot task gives no grants, and no step ends it.
\<close>

definition filled :: "agentic_monitor_C ptr \<Rightarrow> c_state \<Rightarrow> bool" where
  "filled m c \<longleftrightarrow> (\<forall>pd < 16. \<forall>k. plat_caps (c_plat c) pd k \<noteq> None \<longrightarrow> 1 \<le> k \<and> k \<le> slots_C (get_c_pd (c_mem c) m pd))"

lemma filled_start: "s_grants (shown_of (c_plat c)) = (\<lambda>_ _. None) \<Longrightarrow> filled m c"
  by (simp add: filled_def shown_of_def)

lemma filled_step:
  assumes "cstep (c_step cf m) (c_outside g cf m prog) e c c'" "filled m c"
  shows "filled m c'"
proof (cases "by_monitor e")
  case True
  then have "c_step cf m e c c'" using assms(1) by (simp add: cstep_def)
  then consider "c' = c" | r rep t where "can_end (request_call m r) (c_mem c) rep t" "c' = c\<lparr>c_mem := t\<rparr>"
    unfolding c_step_def by (auto split: if_splits)
  then show ?thesis
  proof cases
    case (2 r rep t)
    show ?thesis unfolding filled_def
    proof (intro allI impI)
      fix pd k assume a: "pd < 16" "plat_caps (c_plat c') pd k \<noteq> None"
      have s: "slots_C (get_c_pd (c_mem c) m pd) \<le> slots_C (get_c_pd t m pd)"
        and k: "plat_caps (c_plat c) pd k \<noteq> None \<or> 1 \<le> k \<and> k \<le> slots_C (get_c_pd t m pd)"
        using can_end_fixed[OF 2(1)] a unfolding fixed_def fills_def by (auto simp: 2(2))
      from k show "1 \<le> k \<and> k \<le> slots_C (get_c_pd (c_mem c') m pd)"
      proof
        assume "plat_caps (c_plat c) pd k \<noteq> None"
        then have "1 \<le> k" "k \<le> slots_C (get_c_pd (c_mem c) m pd)" using assms(2) a(1) unfolding filled_def by blast+
        then show ?thesis unfolding 2(2) using order_trans[OF _ s] by simp
      qed (simp add: 2(2))
    qed
  qed (use assms(2) in simp)
next
  case False
  then have "data_only c c'" using assms(1) c_outside_data by (simp add: cstep_def)
  then show ?thesis using assms(2) unfolding data_only_def filled_def by auto
qed

text \<open>A domain that may write to a buffer of another server has a grant that lets it.\<close>

theorem written_by_grant:
  assumes rel: "c_rel g cf m np no c x" and pd: "pd < pd_cnt (c_mem c) m" and ob: "ob < obj_cnt (c_mem c) m"
    and kind: "g_kind g (c_obj_name cf ob) = Some Buffer" "g_server g (c_obj_name cf ob) \<noteq> Some (c_pd_name cf pd)"
    and w: "plat_access (c_plat c) ob pd AND 2 \<noteq> 0"
  obtains sl r b where "1 \<le> sl" "sl \<le> slots_C (get_c_pd (c_mem c) m pd)" "plat_caps (c_plat c) pd sl = Some (ob, r, b)" "r AND 2 \<noteq> 0"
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
  then have "writes (view m (c_mem c)) pd ob"
    using w by (intro mem_rights_writes[OF pd16 op_state_rel_slots[OF st(2) pd]]) simp
  then obtain sl where sl: "slot_in (view m (c_mem c)) pd sl" "v_live (view m (c_mem c)) pd sl"
    "v_obj (view m (c_mem c)) pd sl = ob" "v_rights (view m (c_mem c)) pd sl AND 2 \<noteq> 0" unfolding writes_def by blast
  have r: "1 \<le> sl" "sl \<le> slots_C (get_c_pd (c_mem c) m pd)" using sl(1) unfolding view_pd(5)[OF pd16] by blast+
  have "sl < 65" using r(2) op_state_rel_slots[OF st(2) pd] by unat_arith
  note v = view_cap[OF pd16 this]
  have "plat_caps (c_plat c) pd sl = Some (ob, rights_C (get_c_cap (c_mem c) m pd sl), badge_C (get_c_cap (c_mem c) m pd sl))"
    using op_state_relD(2)[OF st(2)] pd r sl(2,3) unfolding kernel_rel_def Let_def v by simp
  then show ?thesis using that r sl(4) unfolding v by blast
qed

section \<open>Every change that a program may make is an event\<close>

lemma c_rel_awake:
  assumes rel: "c_rel g cf m np no c x" and pd: "pd < pd_cnt (c_mem c) m"
  shows "c_pd cf m c (c_pd_name cf pd) = Some pd" "c_runs cf m c (c_pd_name cf pd)"
proof -
  obtain st where st: "op_state_rel cf m {} {} (c_mem c) st" "c_cfg_ok cf" "pd_cnt (c_mem c) m \<le> 16" by (rule c_relD[OF rel])
  show n: "c_pd cf m c (c_pd_name cf pd) = Some pd" by (rule c_pd_name[OF st(2,3) pd])
  obtain ap where "pd_rel cf (c_plat c) (pd \<in> {}) pd (get_c_pd (c_mem c) m pd) ap" by (rule op_state_rel_pd[OF st(1) pd])
  then show "c_runs cf m c (c_pd_name cf pd)" unfolding c_runs_def n pd_rel_def by simp
qed

text \<open>A domain is told something after every action but \<open>DIdle\<close>, and nothing that it was told is forgotten.\<close>

definition longer :: "seen \<Rightarrow> seen \<Rightarrow> bool" where
  "longer h h' \<longleftrightarrow> (\<forall>p. length (h p) \<le> length (h' p))"

lemma longer_tells: "longer (c_seen c) (c_seen (tells P a c))"
  by (simp add: longer_def tells_def log_def)

lemma dom_longer: "longer (c_seen c) (c_seen (dom_does g cf m p a c))"
  by (cases a) (auto simp: longer_def tells_def log_def on_plat_def acts_on_def Let_def split: option.split)

lemma dom_told: "a \<noteq> DIdle \<Longrightarrow> length (c_seen (dom_does g cf m p a c) p) = Suc (length (c_seen c p))"
  by (cases a) (auto simp: tells_def log_def on_plat_def acts_on_def Let_def split: option.split)

lemma srv_longer: "longer (c_seen c) (c_seen (srv_does g cf m x a c))"
  by (cases a) (auto simp: longer_def tells_def log_def on_plat_def acts_on_def Let_def split: option.split)

theorem c_server_can:
  assumes ok: "c_cfg_ok cf" "obj_cnt (c_mem c) m \<le> 32" and ob: "ob < obj_cnt (c_mem c) m"
    and fill: "may_fill (\<lambda>y. y < obj_cnt (c_mem c) m \<and> c_fills g cf (c_obj_name cf ob) y) act"
  shows "\<exists>a. shown_of (c_plat (srv_does g cf m (c_obj_name cf ob) a c)) = server_effect ob act (shown_of (c_plat c))"
proof -
  have named: "c_ob cf m c (c_obj_name cf y) = Some y" if "y < obj_cnt (c_mem c) m" for y
  proof (rule c_ob_cases[OF ok, of "c_obj_name cf y"])
    fix z assume z: "z < obj_cnt (c_mem c) m" "c_obj_name cf y = c_obj_name cf z" "c_ob cf m c (c_obj_name cf y) = Some z"
    have "y < 32" "z < 32" using that z(1) ok(2) by simp_all
    then have "y = z" using obj_name_eq'[OF ok(1)] z(2) by blast
    then show ?thesis using z(3) by simp
  qed (use that in blast)
  note n = named[OF ob]
  let ?s = "shown_of (c_plat c)"
  have lists: "s_queue ?s = plat_queue (c_plat c)" "s_inflight ?s = plat_inflight (c_plat c)" by (simp_all add: shown_of_def)
  have upd: "?s\<lparr>s_queue := (s_queue ?s)(y := s_queue ?s y)\<rparr> = ?s" "?s\<lparr>s_inflight := (s_inflight ?s)(y := s_inflight ?s y)\<rparr> = ?s" for y
    by simp_all
  show ?thesis
  proof (cases act)
    case Rests
    show ?thesis by (rule exI[of _ VRest]) (simp add: Rests)
  next
    case (Takes b)
    show ?thesis by (rule exI[of _ "VAccept b"])
        (simp add: Takes n shown_after without_first_def first_with_def lists fun_upd_idem split: option.split)
  next
    case Takes_All
    show ?thesis by (rule exI[of _ VTake]) (simp add: Takes_All n shown_after)
  next
    case (Answers b)
    show ?thesis by (rule exI[of _ "VAnswer b"])
        (simp add: Answers n shown_after without_first_def first_with_def lists fun_upd_idem split: option.split)
  next
    case Answers_All
    show ?thesis by (rule exI[of _ VReply]) (simp add: Answers_All n shown_after Let_def)
  next
    case (Fills y t)
    then have "y < obj_cnt (c_mem c) m" "c_fills g cf (c_obj_name cf ob) y" using fill by simp_all
    then show ?thesis unfolding c_fills_def by (intro exI[of _ "VFill (c_obj_name cf y) t"]) (simp add: Fills named shown_after)
  qed
qed

section \<open>One more event\<close>

text \<open>
  A program is a function of what its domain has seen. So the next action of a program can be chosen without a change to the
  run so far. \<open>agrees h prog prog'\<close>: the two do the same until a domain has seen more than in \<open>h\<close>.
\<close>

definition agrees :: "seen \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> bool" where
  "agrees h prog prog' \<longleftrightarrow> (\<forall>p h' l cs. length h' < length (h p) \<longrightarrow> prog' p h' l cs = prog p h' l cs)"

definition then_does :: "(pd_id \<Rightarrow> program) \<Rightarrow> pd_id \<Rightarrow> nat \<Rightarrow> dom_action \<Rightarrow> pd_id \<Rightarrow> program" where
  "then_does prog p n a = (\<lambda>q h l cs. if q = p \<and> length h = n then a else prog q h l cs)"

lemma agrees_refl: "agrees h prog prog"
  by (simp add: agrees_def)

lemma agrees_before:
  assumes "agrees h' prog1 prog'" "longer h h'" "agrees h prog prog1" shows "agrees h prog prog'"
  using assms unfolding agrees_def longer_def by (metis order_less_le_trans)

lemma then_does_agrees: "agrees h prog (then_does prog p (length (h p)) a)"
  by (simp add: agrees_def then_does_def)

lemma crun_quiet: "crun sil move P es a b \<Longrightarrow> sil b b' \<Longrightarrow> crun sil move P es a b'"
  by (induction es arbitrary: a) (auto intro: rtranclp.rtrancl_into_rtrancl)

lemma crun_event:
  assumes "move e b b'" "by_monitor e \<longrightarrow> P e b b'"
  shows "crun sil move P es a b \<Longrightarrow> crun sil move P (es @ [e]) a b'"
  by (induction es arbitrary: a) (use assms in auto)

lemma run_fits_event: "run_fits g lim prog (es @ [e]) s \<longleftrightarrow> run_fits g lim prog es s \<and> fits g lim prog e (yrun g prog es s)"
  by (induction es arbitrary: s) (simp_all add: yrun_def)

text \<open>
  \<open>reached i kern pool v prog es c k\<close>: the system has booted with no grants, and the C monitor and the kernel are in \<open>c\<close> and \<open>k\<close>
  after the events \<open>es\<close>. The run meets the hypotheses of \<open>THM-18\<close>, whatever the programs would do next. A kernel can depend on the programs, so
  \<open>kern\<close> is a function of them.
\<close>

definition reached :: "system \<Rightarrow> ((pd_id \<Rightarrow> program) \<Rightarrow> 'k c_kernel) \<Rightarrow> nat \<Rightarrow> secrets \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event list \<Rightarrow> c_state \<Rightarrow> 'k \<Rightarrow> bool" where
  "reached i kern pool v prog es c k \<longleftrightarrow> filled (i_mon i) c \<and> (\<forall>prog'. agrees (c_seen c) prog prog' \<longrightarrow>
     run_fits (config_of i) (limits_of i pool) prog' es (see_run (model_of i v)) \<and> real_run i (kern prog') prog' es v c k)"

lemma reached_run:
  assumes "reached i kern pool v prog es c k"
  shows "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v))" "real_run i (kern prog) prog es v c k"
  using assms agrees_refl unfolding reached_def by blast+

lemma reached_start:
  assumes "boots i v c" "s_grants (shown_of (c_plat c)) = (\<lambda>_ _. None)" "\<And>prog. stands (kern prog) k c"
  shows "reached i kern pool v prog [] c k"
  unfolding reached_def real_run_def using assms filled_start by auto

context
  fixes i :: system and kern :: "(pd_id \<Rightarrow> program) \<Rightarrow> 'k c_kernel" and pool :: nat and v :: secrets
  assumes follow: "\<And>prog. stops_follow (kern prog)" "\<And>prog. tools_follow (kern prog)" "\<And>prog. memory_follows (kern prog)"
    "\<And>prog. contents_follow (kern prog)" "\<And>prog. messages_follow (kern prog)" "\<And>prog. programs_follow i (kern prog) prog"
begin

lemma reached_state:
  assumes "reached i kern pool v prog es c k"
  shows "stands (kern prog) k c" "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c (rrun prog es (model_of i v))"
    and "see_run (rrun prog es (model_of i v)) = yrun (config_of i) prog es (see_run (model_of i v))"
proof -
  note r = reached_run[OF assms]
  have s: "stands (kern prog) k c \<and> c_run i c_works prog es v c" by (rule real_run_stands[OF follow r(2,1)])
  then show "stands (kern prog) k c" by blast
  show "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c (rrun prog es (model_of i v))"
    by (rule c_run_rel[OF r(1)]) (use s in blast)
  obtain a where "boots i v a" using r(2) unfolding real_run_def by blast
  from monitor_implementation.run_see[OF c_implements[OF this]]
  show "see_run (rrun prog es (model_of i v)) = yrun (config_of i) prog es (see_run (model_of i v))" .
qed

theorem reached_event:
  assumes r: "reached i kern pool v prog es c k" and prog1: "agrees (c_seen c) prog prog1" and more: "longer (c_seen c) (c_seen c')"
    and works: "by_monitor e \<Longrightarrow> c_works e c c'"
    and step: "\<And>prog'. agrees (c_seen c') prog1 prog' \<Longrightarrow> real_step i (kern prog') prog' e (c, k) (c', k')"
    and fit: "\<And>prog' s. agrees (c_seen c') prog1 prog' \<Longrightarrow> c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c s
      \<Longrightarrow> fits (config_of i) (limits_of i pool) prog' e (see_run s)"
  shows "reached i kern pool v prog1 (es @ [e]) c' k'"
  unfolding reached_def
proof (intro conjI allI impI)
  have "cstep (c_step (i_names i) (i_mon i)) (c_outside (config_of i) (i_names i) (i_mon i) prog1) e c c'"
    using step[OF agrees_refl] unfolding real_step_def by simp
  then show "filled (i_mon i) c'" using filled_step r unfolding reached_def by blast
  fix prog' assume a: "agrees (c_seen c') prog1 prog'"
  have r': "reached i kern pool v prog' es c k"
    unfolding reached_def
  proof (intro conjI allI impI)
    show "filled (i_mon i) c" using r unfolding reached_def by blast
    fix q assume "agrees (c_seen c) prog' q"
    moreover have "agrees (c_seen c) prog prog'" by (rule agrees_before[OF a more prog1])
    ultimately have "agrees (c_seen c) prog q" unfolding agrees_def by simp
    then show "run_fits (config_of i) (limits_of i pool) q es (see_run (model_of i v))" "real_run i (kern q) q es v c k"
      using r unfolding reached_def by blast+
  qed
  note run = reached_run[OF r'] and now = reached_state[OF r']
  show "run_fits (config_of i) (limits_of i pool) prog' (es @ [e]) (see_run (model_of i v))"
    unfolding run_fits_event using run(1) fit[OF a now(2)] unfolding now(3) by blast
  show "real_run i (kern prog') prog' (es @ [e]) v c' k'"
  proof -
    obtain b h where b: "boots i v b" "stands (kern prog') h b"
      "crun (real_quiet i (kern prog')) (real_step i (kern prog') prog') (\<lambda>e x y. c_works e (fst x) (fst y)) es (b, h) (c, k)"
      using run(2) unfolding real_run_def by blast
    have "crun (real_quiet i (kern prog')) (real_step i (kern prog') prog') (\<lambda>e x y. c_works e (fst x) (fst y)) (es @ [e]) (b, h) (c', k')"
      by (rule crun_event[OF step[OF a] _ b(3)]) (simp add: works)
    with b(1,2) show ?thesis unfolding real_run_def by (intro exI conjI)
  qed
qed

lemma reached_quiet:
  assumes r: "reached i kern pool v prog es c k" and quiet: "\<And>prog. (k, k') \<in> k_quiet (kern prog)"
  shows "reached i kern pool v prog es c k'"
proof -
  have "c_silent (i_mon i) c c" unfolding c_silent_def by (rule exI[of _ "c_mem c"]) simp
  then have "real_quiet i (kern q) (c, k) (c, k')" for q using quiet unfolding real_quiet_def by simp
  note still = this
  have "real_run i (kern q) q es v c k'" if run: "real_run i (kern q) q es v c k" for q
  proof -
    obtain b h where b: "boots i v b" "stands (kern q) h b"
      "crun (real_quiet i (kern q)) (real_step i (kern q) q) (\<lambda>e x y. c_works e (fst x) (fst y)) es (b, h) (c, k)"
      using run unfolding real_run_def by blast
    from b(1,2) crun_quiet[OF b(3) still] show ?thesis unfolding real_run_def by (intro exI conjI)
  qed
  then show ?thesis using r unfolding reached_def by blast
qed

text \<open>A request, and the calls that \<open>core.c\<close> makes for it.\<close>

theorem reached_request:
  assumes r: "reached i kern pool v prog es c k" and step: "\<And>prog. real_step i (kern prog) prog (Ask q) (c, k) (c', k')" and works: "c_works (Ask q) c c'"
    and fit: "\<And>s. c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c s \<Longrightarrow> fits (config_of i) (limits_of i pool) prog (Ask q) (see_run s)"
  shows "reached i kern pool v prog (es @ [Ask q]) c' k'"
proof (rule reached_event[OF r agrees_refl _ works step])
  have "c_step (i_names i) (i_mon i) (Ask q) c c'" using step unfolding real_step_def cstep_def by (simp add: by_monitor_def)
  then have "told_of c' = told_of c" by (rule step_told)
  then show "longer (c_seen c) (c_seen c')" by (simp add: told_of_def longer_def)
  show "fits (config_of i) (limits_of i pool) prog' (Ask q) (see_run s)"
    if "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c s" for prog' s
    using fit[OF that] by (cases q) simp_all
qed

text \<open>A change that a domain may make.\<close>

theorem reached_domain:
  assumes r: "reached i kern pool v prog es c k" and pd: "pd < pd_cnt (c_mem c) (i_mon i)"
    and change: "domain_changes (c_rules (config_of i) (i_names i) (i_mon i) c pd) pd (c_pd_name (i_names i) pd) (shown_of (c_plat c)) s'"
    and acts: "\<And>prog' c'. c_outside (config_of i) (i_names i) (i_mon i) prog' (Go (c_pd_name (i_names i) pd)) c c' \<Longrightarrow> shown_of (c_plat c') = s'
      \<Longrightarrow> (k, k' (told_of c')) \<in> k_acts (kern prog') (Go (c_pd_name (i_names i) pd), c)"
  shows "\<exists>prog' e c'. reached i kern pool v prog' (es @ [e]) c' (k' (told_of c')) \<and> shown_of (c_plat c') = s' \<and> data_only c c'"
proof -
  let ?p = "c_pd_name (i_names i) pd"
  note awake = c_rel_awake[OF reached_state(2)[OF r] pd]
  obtain a where a: "a \<noteq> DIdle" "\<forall>k R. a = DCopy k R \<longrightarrow> R = {}"
    and s': "shown_of (c_plat (dom_does (config_of i) (i_names i) (i_mon i) ?p a c)) = s'" using c_domain_can[OF awake change] by blast
  let ?c' = "dom_does (config_of i) (i_names i) (i_mon i) ?p a c" and ?prog = "then_does prog ?p (length (c_seen c ?p)) a"
  have does: "prog' ?p (c_seen c ?p) l cs = a" if "agrees (c_seen ?c') ?prog prog'" for prog' l cs
    using that dom_told[OF a(1), of "config_of i" "i_names i" "i_mon i" ?p c] unfolding agrees_def then_does_def by simp
  have out: "c_outside (config_of i) (i_names i) (i_mon i) prog' (Go ?p) c ?c'" if "agrees (c_seen ?c') ?prog prog'" for prog'
    unfolding c_outside_def using awake(2) by (simp add: does[OF that])
  have "reached i kern pool v ?prog (es @ [Go ?p]) ?c' (k' (told_of ?c'))"
  proof (rule reached_event[OF r then_does_agrees dom_longer])
    show "real_step i (kern prog') prog' (Go ?p) (c, k) (?c', k' (told_of ?c'))" if "agrees (c_seen ?c') ?prog prog'" for prog'
      unfolding real_step_def cstep_def using out[OF that] acts[OF out[OF that] s'] by (simp add: by_monitor_def)
    show "fits (config_of i) (limits_of i pool) prog' (Go ?p) (see_run s)"
      if ag: "agrees (c_seen ?c') ?prog prog'" and rel: "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c s" for prog' s
    proof -
      have "y_seen (see_run s) = c_seen c" by (rule c_relD[OF rel]) (metis see_simps)
      then show ?thesis using a(2) by (simp add: does[OF ag])
    qed
  qed (simp add: by_monitor_def)
  moreover have "data_only c ?c'" by (rule c_outside_data[OF out[OF agrees_refl]])
  ultimately show ?thesis using s' by blast
qed

text \<open>A change that a server may make.\<close>

theorem reached_server:
  assumes r: "reached i kern pool v prog es c k" and ob: "ob < obj_cnt (c_mem c) (i_mon i)"
    and fill: "may_fill (\<lambda>y. y < obj_cnt (c_mem c) (i_mon i) \<and> c_fills (config_of i) (i_names i) (c_obj_name (i_names i) ob) y) act"
    and acts: "\<And>prog' server c'. c_outside (config_of i) (i_names i) (i_mon i) prog' (Serve (c_obj_name (i_names i) ob) server) c c'
      \<Longrightarrow> shown_of (c_plat c') = server_effect ob act (shown_of (c_plat c))
      \<Longrightarrow> (k, k' (told_of c')) \<in> k_acts (kern prog') (Serve (c_obj_name (i_names i) ob) server, c)"
  shows "\<exists>prog' e c'. reached i kern pool v prog' (es @ [e]) c' (k' (told_of c')) \<and> shown_of (c_plat c') = server_effect ob act (shown_of (c_plat c))
    \<and> data_only c c'"
proof -
  let ?x = "c_obj_name (i_names i) ob"
  obtain st where st: "op_state_rel (i_names i) (i_mon i) {} {} (c_mem c) st" "c_cfg_ok (i_names i)" by (rule c_relD[OF reached_state(2)[OF r]])
  obtain a where a: "shown_of (c_plat (srv_does (config_of i) (i_names i) (i_mon i) ?x a c)) = server_effect ob act (shown_of (c_plat c))"
    using c_server_can[OF st(2) op_state_relD(8)[OF st(1)] ob fill] by blast
  let ?c' = "srv_does (config_of i) (i_names i) (i_mon i) ?x a c"
  have out: "c_outside (config_of i) (i_names i) (i_mon i) prog' (Serve ?x (\<lambda>_. a)) c ?c'" for prog' unfolding c_outside_def by simp
  have "reached i kern pool v prog (es @ [Serve ?x (\<lambda>_. a)]) ?c' (k' (told_of ?c'))"
  proof (rule reached_event[OF r agrees_refl srv_longer])
    show "real_step i (kern prog') prog' (Serve ?x (\<lambda>_. a)) (c, k) (?c', k' (told_of ?c'))" for prog'
      unfolding real_step_def cstep_def using out acts[OF out a] by (simp add: by_monitor_def)
  qed (simp_all add: by_monitor_def)
  then show ?thesis using a c_outside_data[OF out] by blast
qed

end

end
