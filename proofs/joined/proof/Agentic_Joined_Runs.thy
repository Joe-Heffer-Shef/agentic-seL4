(*
 * Two whole runs of the C monitor on seL4 with different secrets. The programs that may see secrets do whatever they like in either run,
 * at any time. The others do the same in both. Then all that can be seen without the secrets is the same at every point of the two runs.
 *)

theory Agentic_Joined_Runs
  imports Agentic_Joined_Pairs Agentic_seL4_Integrity.Agentic_Same_Answers
begin

section \<open>Slots and grants\<close>

lemma slot_cap:
  assumes "c_slot cf m c p n = Some (ob, r, b)"
  shows "\<exists>y. c_caps cf m c p n = Some y \<and> k_obj y = c_obj_name cf ob \<and> k_rights y = bits_to_rights r"
  using assms unfolding c_caps_def by (cases "c_pd cf m c p") (simp_all add: c_slot_def)

lemma cap_slot:
  assumes "c_caps cf m c p n = Some y"
  shows "\<exists>ob r b. c_slot cf m c p n = Some (ob, r, b) \<and> k_obj y = c_obj_name cf ob \<and> k_rights y = bits_to_rights r"
  using assms unfolding c_caps_def by (auto split: option.splits)

lemma slot_small:
  assumes rel: "c_rel g cf m np no c x" and slot: "c_slot cf m c p n = Some (ob, r, b)"
  shows "ob < 32" "c_cfg_ok cf"
proof -
  obtain st where st: "op_state_rel cf m {} {} (c_mem c) st" "c_cfg_ok cf" by (rule c_relD[OF rel])
  show "c_cfg_ok cf" by (rule st(2))
  obtain pd where pd: "c_pd cf m c p = Some pd" using slot unfolding c_slot_def by (cases "c_pd cf m c p") simp_all
  then have p: "pd < pd_cnt (c_mem c) m" by (cases rule: c_pd_cases[OF st(2) op_state_relD(7)[OF st(1)], of p]; simp)
  let ?k = "of_nat n :: 32 word"
  have k: "1 \<le> n" "n \<le> unat (slots_C (get_c_pd (c_mem c) m pd))" and cap: "plat_caps (c_plat c) pd ?k = Some (ob, r, b)"
    using slot pd unfolding c_slot_def by (auto split: if_split_asm)
  have sl: "1 \<le> ?k" "?k \<le> slots_C (get_c_pd (c_mem c) m pd)"
    using k unat_lt2p[of "slots_C (get_c_pd (c_mem c) m pd)"] by (simp_all add: word_le_nat_alt unat_of_nat)
  have "plat_caps (c_plat c) pd ?k = (if live_C (get_c_cap (c_mem c) m pd ?k) \<noteq> 0
      then Some (object_C (get_c_cap (c_mem c) m pd ?k), rights_C (get_c_cap (c_mem c) m pd ?k), badge_C (get_c_cap (c_mem c) m pd ?k)) else None)"
    using op_state_relD(2)[OF st(1)] p sl unfolding kernel_rel_def Let_def by blast
  then have "object_C (get_c_cap (c_mem c) m pd ?k) = ob" using cap by (simp split: if_split_asm)
  then have "ob < obj_cnt (c_mem c) m" using op_state_rel_capD(1)[OF st(1) p sl] by simp
  then show "ob < 32" using op_state_relD(8)[OF st(1)] by simp
qed

lemma same_slot:
  assumes rel: "c_rel g cf m np no c x" "c_rel g cf m np no c' x'" and caps: "c_caps cf m c p = c_caps cf m c' p"
    and slot: "c_slot cf m c p n = Some (ob, r, b)" "r AND 2 \<noteq> 0"
  shows "\<exists>r' b'. c_slot cf m c' p n = Some (ob, r', b') \<and> r' AND 2 \<noteq> 0"
proof -
  obtain y where y: "c_caps cf m c p n = Some y" "k_obj y = c_obj_name cf ob" "k_rights y = bits_to_rights r" using slot_cap[OF slot(1)] by blast
  then have "c_caps cf m c' p n = Some y" using caps by simp
  then obtain ob' r' b' where s: "c_slot cf m c' p n = Some (ob', r', b')" "k_obj y = c_obj_name cf ob'" "k_rights y = bits_to_rights r'"
    using cap_slot by blast
  have "ob' = ob" using obj_name_eq'[OF slot_small(2)[OF rel(1) slot(1)] slot_small(1)[OF rel(2) s(1)] slot_small(1)[OF rel(1) slot(1)]] s(2) y(2) by simp
  moreover have "r' AND 2 \<noteq> 0" using slot(2) unfolding Write_in_bits_to_rights[symmetric] y(3)[symmetric] s(3) .
  ultimately show ?thesis using s(1) by blast
qed

lemma data_only_frame:
  assumes "data_only c c'"
  shows "c_taint cf m c' p = c_taint cf m c p" "s_grants (shown_of (c_plat c')) = s_grants (shown_of (c_plat c))"
    "s_access (shown_of (c_plat c')) = s_access (shown_of (c_plat c))"
proof -
  obtain a q i where c: "c_mem c' = put_plat ((c_plat c)\<lparr>plat_contents := a, plat_queue := q, plat_inflight := i\<rparr>) (c_mem c)"
    using assms unfolding data_only_def by blast
  have pd: "c_pd cf m c' p = c_pd cf m c p" unfolding c_pd_def c put_plat_frames ..
  show "c_taint cf m c' p = c_taint cf m c p" unfolding c_taint_def pd c put_plat_frames ..
  show "s_grants (shown_of (c_plat c')) = s_grants (shown_of (c_plat c))" "s_access (shown_of (c_plat c')) = s_access (shown_of (c_plat c))"
    by (simp_all add: c shown_of_def)
qed

lemma data_only_trans:
  assumes "data_only a b" "data_only b c" shows "data_only a c"
proof -
  obtain x q i where b: "c_mem b = put_plat ((c_plat a)\<lparr>plat_contents := x, plat_queue := q, plat_inflight := i\<rparr>) (c_mem a)"
    using assms(1) unfolding data_only_def by blast
  obtain x' q' i' where c: "c_mem c = put_plat ((c_plat b)\<lparr>plat_contents := x', plat_queue := q', plat_inflight := i'\<rparr>) (c_mem b)"
    using assms(2) unfolding data_only_def by blast
  have "c_mem c = put_plat ((c_plat a)\<lparr>plat_contents := x', plat_queue := q', plat_inflight := i'\<rparr>) (c_mem a)"
    unfolding c b by (simp add: put_plat_def)
  then show ?thesis unfolding data_only_def by blast
qed

lemma does_data: "data_only c (dom_does g cf m p a c)"
  by (cases a) (auto simp: Let_def split: option.split)

lemma serves_data: "data_only c (srv_does g cf m x a c)"
  by (cases a) (auto simp: Let_def split: option.split)

section \<open>What a domain asks of others\<close>

text \<open>
  \<open>only_asks\<close>: an action that changes no memory. It does nothing, or leaves a message for a tool. The state of the C proof then says that more messages
  may be waiting than before. A kernel in which the message does not wait yet, or no longer, still shows this state.
\<close>

definition only_asks :: "Agentic_Flow_System.config \<Rightarrow> c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> c_state \<Rightarrow> pd_id \<Rightarrow> dom_action \<Rightarrow> bool" where
  "only_asks g cf m c p a \<longleftrightarrow> a = DCopy 0 {} \<or> (\<exists>n t. (a = DWrite n t \<or> a = DCall n t True)
     \<and> (\<forall>y. c_caps cf m c p n = Some y \<longrightarrow> g_kind g (k_obj y) = Some Tool))"

lemma asks_can:
  assumes "only_asks g cf m c p a"
  shows "a \<noteq> DIdle" "a = DCopy n R \<Longrightarrow> R = {}" "a = DCall n d h \<Longrightarrow> c_caps cf m c p n = Some y \<Longrightarrow> g_kind g (k_obj y) \<noteq> Some Sanitiser"
  using assms unfolding only_asks_def by auto

definition more_waits :: "32 word shown \<Rightarrow> 32 word shown \<Rightarrow> bool" where
  "more_waits s s' \<longleftrightarrow> s_running s' = s_running s \<and> s_grants s' = s_grants s \<and> s_access s' = s_access s \<and> s_contents s' = s_contents s
     \<and> (\<forall>x. set (s_queue s x) \<subseteq> set (s_queue s' x) \<and> set (s_inflight s x) \<subseteq> set (s_inflight s' x))"

lemma asks_more:
  assumes "only_asks g cf m c p a" shows "more_waits (shown_of (c_plat c)) (shown_of (c_plat (dom_does g cf m p a c)))"
proof -
  have same: "more_waits s s" for s by (simp add: more_waits_def)
  have tool: "g_kind g (c_obj_name cf ob) = Some Tool" if "\<forall>y. c_caps cf m c p n = Some y \<longrightarrow> g_kind g (k_obj y) = Some Tool" "c_slot cf m c p n = Some (ob, r, b)" for n ob r b
    using slot_cap[OF that(2)] that(1) by metis
  from assms consider "a = DCopy 0 {}" | n t where "a = DWrite n t" "\<forall>y. c_caps cf m c p n = Some y \<longrightarrow> g_kind g (k_obj y) = Some Tool"
    | n t where "a = DCall n t True" "\<forall>y. c_caps cf m c p n = Some y \<longrightarrow> g_kind g (k_obj y) = Some Tool" unfolding only_asks_def by blast
  then show ?thesis
  proof cases
    case 1
    then show ?thesis by (simp add: Agentic_C_Domains.shown_after same)
  next
    case (2 n t)
    show ?thesis
    proof (cases "c_slot cf m c p n")
      case None
      then show ?thesis by (simp add: 2(1) Agentic_C_Domains.shown_after same)
    next
      case (Some e)
      obtain ob r b where e: "e = (ob, r, b)" by (cases e)
      note k = tool[OF 2(2) Some[unfolded e]]
      show ?thesis using Some k unfolding e by (simp add: 2(1) Agentic_C_Domains.shown_after same is_mem_def) (auto simp: more_waits_def shown_of_def)
    qed
  next
    case (3 n t)
    show ?thesis
    proof (cases "c_slot cf m c p n")
      case None
      then show ?thesis by (simp add: 3(1) Agentic_C_Domains.shown_after same)
    next
      case (Some e)
      obtain ob r b where e: "e = (ob, r, b)" by (cases e)
      note k = tool[OF 3(2) Some[unfolded e]]
      show ?thesis using Some k unfolding e by (simp add: 3(1) Agentic_C_Domains.shown_after same Let_def) (auto simp: more_waits_def shown_of_def)
    qed
  qed
qed

section \<open>What a server does, with the event named\<close>

fun srv_of :: "c_cfg \<Rightarrow> 32 word server_act \<Rightarrow> srv_action" where
  "srv_of cf Rests = VRest"
| "srv_of cf (Takes b) = VAccept b"
| "srv_of cf Takes_All = VTake"
| "srv_of cf (Answers b) = VAnswer b"
| "srv_of cf Answers_All = VReply"
| "srv_of cf (Fills y t) = VFill (c_obj_name cf y) t"

lemma srv_of_does:
  assumes ok: "c_cfg_ok cf" "obj_cnt (c_mem c) m \<le> 32" and ob: "ob < obj_cnt (c_mem c) m"
    and fill: "may_fill (\<lambda>y. y < obj_cnt (c_mem c) m \<and> c_fills g cf (c_obj_name cf ob) y) act"
  shows "shown_of (c_plat (srv_does g cf m (c_obj_name cf ob) (srv_of cf act) c)) = server_effect ob act (shown_of (c_plat c))"
proof -
  have named: "c_ob cf m c (c_obj_name cf y) = Some y" if "y < obj_cnt (c_mem c) m" for y
  proof (rule c_ob_cases[OF ok, of "c_obj_name cf y"])
    fix z assume z: "z < obj_cnt (c_mem c) m" "c_obj_name cf y = c_obj_name cf z" "c_ob cf m c (c_obj_name cf y) = Some z"
    have "y < 32" "z < 32" using that z(1) ok(2) by simp_all
    then have "y = z" using obj_name_eq'[OF ok(1)] z(2) by blast
    then show ?thesis using z(3) by simp
  qed (use that in blast)
  note n = named[OF ob]
  have lists: "s_queue (shown_of (c_plat c)) = plat_queue (c_plat c)" "s_inflight (shown_of (c_plat c)) = plat_inflight (c_plat c)" by (simp_all add: shown_of_def)
  show ?thesis
  proof (cases act)
    case (Takes b)
    show ?thesis by (simp add: Takes n Agentic_C_Domains.shown_after without_first_def first_with_def lists fun_upd_idem split: option.split)
  next
    case (Answers b)
    show ?thesis by (simp add: Answers n Agentic_C_Domains.shown_after without_first_def first_with_def lists fun_upd_idem split: option.split)
  next
    case (Fills y t)
    then have "y < obj_cnt (c_mem c) m" "c_fills g cf (c_obj_name cf ob) y" using fill by simp_all
    then show ?thesis unfolding c_fills_def by (simp add: Fills named Agentic_C_Domains.shown_after)
  qed (simp_all add: n Agentic_C_Domains.shown_after Let_def)
qed

section \<open>Steps on seL4 as events of a pair of runs\<close>

context sel4_served
begin

definition text_of :: "det_state global_state \<Rightarrow> 32 word \<Rightarrow> string" where
  "text_of g x = as_text (page_bytes (snd (fst g)) x)"

context
  fixes i :: system and pool :: nat
  assumes numbers: "same_numbers i"
begin

abbreviation "led_to \<equiv> led i (c_sel4 i) pool"
abbreviation "twinned \<equiv> twins i (c_sel4 i) pool"

lemmas on_sel4 = led_state[OF c_sel4_follows, of i pool]

lemma kernel_here:
  assumes "stands (c_sel4 i q) (k, w, t) c"
  shows "t = told_of c" "\<exists>r. but_at (sanitisers i) (shown_of (c_plat c)) r \<and> kernel_shows sel4_served (k, w, told_of c) r (told_of c)"
proof -
  obtain r where r: "but_at (sanitisers i) (shown_of (c_plat c)) r" "kernel_shows sel4_served (k, w, t) r (told_of c)"
    using assms unfolding stands_def c_sel4_def on_c_parts set_aside_shows looking_parts by blast
  then have "told_part sel4_served (k, w, t) r (told_of c)" unfolding kernel_shows_def by blast
  then show t: "t = told_of c" unfolding served_parts by simp
  show "\<exists>r. but_at (sanitisers i) (shown_of (c_plat c)) r \<and> kernel_shows sel4_served (k, w, told_of c) r (told_of c)" using r unfolding t by blast
qed

text \<open>In one of the runs, the event can come while the machine stays as it is.\<close>

lemma still_event:
  assumes here: "stands (c_sel4 i q) (k, w, told_of c) c" and more: "more_waits (shown_of (c_plat c)) (shown_of (c_plat c'))"
    and out: "c_outside (config_of i) (i_names i) (i_mon i) prog e c c'"
  shows "((k, w, told_of c), (k, w, told_of c')) \<in> k_acts (c_sel4 i prog) (e, c)"
proof -
  let ?Z = "sanitisers i" and ?s = "shown_of (c_plat c)" and ?s' = "shown_of (c_plat c')"
  obtain r where r: "but_at ?Z ?s r" "kernel_shows sel4_served (k, w, told_of c) r (told_of c)" using kernel_here(2)[OF here] by blast
  let ?r = "?s'\<lparr>s_queue := \<lambda>x. if x \<in> ?Z then s_queue r x else s_queue ?s' x, s_inflight := \<lambda>x. if x \<in> ?Z then s_inflight r x else s_inflight ?s' x\<rparr>"
  have at: "but_at ?Z ?s' ?r" by (rule but_atI) simp_all
  note same = but_at_same[OF r(1)]
  have q: "set (s_queue r x) \<subseteq> set (s_queue ?r x)" "set (s_inflight r x) \<subseteq> set (s_inflight ?r x)" for x
    using more same(5,6)[of x] unfolding more_waits_def by auto
  obtain g m h where k: "k = ((g, m), h)" by (metis prod.exhaust)
  have parts: "stops_part sel4_served (k, w, told_of c) r (told_of c)" "tools_part sel4_served (k, w, told_of c) r (told_of c)"
      "Agentic_Kernel_View.memory_part sel4_served (k, w, told_of c) r (told_of c)" "contents_part sel4_served (k, w, told_of c) r (told_of c)"
      "messages_part sel4_served (k, w, told_of c) r (told_of c)" using r(2) unfolding kernel_shows_def by blast+
  have eq: "s_running ?r = s_running r" "s_grants ?r = s_grants r" "s_access ?r = s_access r" "s_contents ?r = s_contents r"
    using more same(1-4) unfolding more_waits_def by simp_all
  have "messages_part sel4_served (k, w, told_of c') ?r (told_of c')"
  proof -
    have s: "messages_shown named said (snd (fst g)) (s_queue r) (s_inflight r)" "only_by_grant (snd (fst g))" "others_cannot_send (snd (fst g))"
      "\<And>x. set (w x) \<subseteq> set (s_inflight r x)"
      using parts(5) unfolding served_parts shows_waiting_def k by (simp_all split: prod.splits)
    have "set (w x) \<subseteq> set (s_inflight ?r x)" for x by (rule order_trans[OF s(4) q(2)])
    then show ?thesis unfolding served_parts shows_waiting_def k using more_shown[OF s(1) q] s(2,3) by (simp split: prod.splits)
  qed
  then have "kernel_shows sel4_served (k, w, told_of c') ?r (told_of c')"
    using parts(1-4) unfolding kernel_shows_def served_parts
    unfolding stops_part_def tools_part_def Agentic_Kernel_View.memory_part_def contents_part_def eq by simp
  then have "((k, w, told_of c), (k, w, told_of c')) \<in> k_acts looking (r, told_of c, ?r, told_of c')"
    unfolding looking_acts by blast
  then have "((k, w, told_of c), (k, w, told_of c')) \<in> k_acts (set_aside ?Z looking) (?s, told_of c, ?s', told_of c')"
    unfolding set_aside_acts looking_parts using r at by blast
  then show ?thesis using out unfolding c_sel4_def on_c_def by auto
qed

lemma real_event:
  assumes "c_outside (config_of i) (i_names i) (i_mon i) prog e c c'" "but_at (sanitisers i) (shown_of (c_plat c)) r" "but_at (sanitisers i) (shown_of (c_plat c')) r'"
    and "kernel_shows sel4_served (k, w, told_of c) r (told_of c)"
    and "((k, w, told_of c), (k', w', told_of c')) \<in> domain_acts (r, r') \<or> (\<exists>x \<in> tools. \<exists>act. ((k, w, told_of c), (k', w', told_of c')) \<in> server_does x act \<and> r' = server_effect x act r)"
  shows "((k, w, told_of c), (k', w', told_of c')) \<in> k_acts (c_sel4 i prog) (e, c)"
  by (rule acts_event[OF numbers assms])

subsection \<open>A step of a domain\<close>

context
  fixes v :: secrets and prog :: "pd_id \<Rightarrow> program" and es :: "sys_event list" and c :: c_state
    and g g1 :: "det_state global_state" and m :: "'d \<times> 32 word \<Rightarrow> 64 word option" and h :: "'d stored" and w :: desk and d :: 'd
  assumes r: "reached i (c_sel4 i) pool v prog es c (((g, m), h), w, told_of c)" and room: "in_reach (shown_of (c_plat c))"
    and step: "(g, g1) \<in> small_steps {d}"
begin

abbreviation "acts_as a \<equiv> (\<forall>q. c_outside (config_of i) (i_names i) (i_mon i) q (Go (named d)) c (c_does i (named d) a c)
  \<longrightarrow> ((((g, m), h), w, told_of c), (((g1, m), h), w, told_of (c_does i (named d) a c))) \<in> k_acts (c_sel4 i q) (Go (named d), c))"

lemma step_shown:
  obtains s s' where "but_at (sanitisers i) (shown_of (c_plat c)) s" "kernel_shows sel4_served (((g, m), h), w, told_of c) s (told_of c)"
    "(((g, m), h), ((g1, m), h)) \<in> domains_do {d} named said (s, s')" "domain_changes (sel4_rules (\<lambda>x. x \<in> objects)) (num d) (named d) s s'"
    "\<And>x. x \<in> objects \<Longrightarrow> s_contents s x = text_of g x \<and> s_contents s' x = text_of g1 x"
proof -
  obtain s where s: "but_at (sanitisers i) (shown_of (c_plat c)) s" "kernel_shows sel4_served (((g, m), h), w, told_of c) s (told_of c)"
    using told_part_of(2)[OF numbers r] by blast
  note all = shows_all_shown[OF s(2)]
  obtain s' where s': "(((g, m), h), ((g1, m), h)) \<in> domains_do {d} named said (s, s')"
    using domains_do_all[OF own_endpoints own_thread step all] buffers_only_by_grant[OF numbers r room s(1)] by blast
  have "domain_changes (sel4_rules (\<lambda>x. x \<in> objects)) (num d) (named d) s s'" "shows_all named said ((g1, m), h) s'"
    using s' unfolding domains_do_def by auto
  moreover have "s_contents s x = text_of g x \<and> s_contents s' x = text_of g1 x" if "x \<in> objects" for x
    using all calculation(2) that unfolding shows_all_def shows_contents_def text_of_def by simp
  ultimately show ?thesis using that s s' by blast
qed

lemma as_event:
  assumes "but_at (sanitisers i) (shown_of (c_plat c)) s" "kernel_shows sel4_served (((g, m), h), w, told_of c) s (told_of c)"
    and "(((g, m), h), ((g1, m), h)) \<in> domains_do {d} named said (s, s')" and at: "but_at (sanitisers i) (shown_of (c_plat (c_does i (named d) a c))) s'"
  shows "acts_as a"
proof (intro allI impI)
  fix q assume out: "c_outside (config_of i) (i_names i) (i_mon i) q (Go (named d)) c (c_does i (named d) a c)"
  have "small_steps {d} \<subseteq> small_steps UNIV" unfolding small_steps_def domain_steps_def by auto
  then have "(((g, m), h), ((g1, m), h)) \<in> domains_do UNIV named said (s, s')" using assms(3) unfolding domains_do_def by auto
  then have "((((g, m), h), w, told_of c), (((g1, m), h), w, told_of (c_does i (named d) a c))) \<in> domain_acts (s, s')" unfolding domain_acts_def by blast
  from real_event[OF out assms(1) at assms(2) disjI1[OF this]]
  show "((((g, m), h), w, told_of c), (((g1, m), h), w, told_of (c_does i (named d) a c))) \<in> k_acts (c_sel4 i q) (Go (named d), c)" .
qed

lemma my_slot:
  assumes "s_grants (shown_of (c_plat c)) (num d) sl = Some (x, rs, b)"
  shows "c_slot (i_names i) (i_mon i) c (named d) (unat sl) = Some (x, rs, b)"
proof -
  have n: "num d < i_pds i" "c_pd_name (i_names i) (num d) = named d" using numbers unfolding same_numbers_def by blast+
  have pd: "c_pd (i_names i) (i_mon i) c (named d) = Some (num d)"
    using c_rel_awake(1)[OF state_of(2)[OF numbers r] order_less_le_trans[OF n(1) counts(1)[OF numbers r]]] unfolding n(2) .
  have "r_slot (c_rules (config_of i) (i_names i) (i_mon i) c (num d)) sl" by (rule grants_at[OF numbers r assms])
  then show ?thesis using assms by (simp add: c_slot_def pd c_rules_def shown_of_def word_le_nat_alt)
qed

text \<open>A step that changes no text on a shared page does nothing, or asks a tool for something.\<close>

lemma quiet_action:
  assumes quiet: "\<And>x. x \<in> objects \<Longrightarrow> text_of g1 x = text_of g x"
  shows "\<exists>a. only_asks (config_of i) (i_names i) (i_mon i) c (named d) a \<and> acts_as a"
proof -
  let ?Z = "sanitisers i" and ?s = "shown_of (c_plat c)"
  obtain s s' where s: "but_at ?Z ?s s" "kernel_shows sel4_served (((g, m), h), w, told_of c) s (told_of c)" "(((g, m), h), ((g1, m), h)) \<in> domains_do {d} named said (s, s')"
    and change: "domain_changes (sel4_rules (\<lambda>x. x \<in> objects)) (num d) (named d) s s'"
    and texts: "\<And>x. x \<in> objects \<Longrightarrow> s_contents s x = text_of g x \<and> s_contents s' x = text_of g1 x" by (rule step_shown) blast
  note same = but_at_same[OF s(1)]
  note event = as_event[OF s(1-3)]
  have none: "\<exists>a. only_asks (config_of i) (i_names i) (i_mon i) c (named d) a \<and> acts_as a" if "but_at ?Z ?s s'"
    by (rule exI[of _ "DCopy 0 {}"], rule conjI, simp add: only_asks_def, rule event, simp add: Agentic_C_Domains.shown_after that)
  have tool: "g_kind (config_of i) (c_obj_name (i_names i) x) = Some Tool" if "x \<in> tools" "x \<notin> ?Z" for x
    using numbers that unfolding same_numbers_def sanitisers_def by auto
  have cap: "\<forall>y. c_caps (i_names i) (i_mon i) c (named d) (unat sl) = Some y \<longrightarrow> g_kind (config_of i) (k_obj y) = Some Tool"
    if slot: "c_slot (i_names i) (i_mon i) c (named d) (unat sl) = Some (x, rs, b)" and x: "x \<in> tools" "x \<notin> ?Z" for sl x rs b
    using slot_cap[OF slot] tool[OF x] by auto
  from change show ?thesis
  proof cases
    case domain_nothing
    then show ?thesis using none s(1) by simp
  next
    case (domain_writes sl x rs b t)
    then have x: "x \<in> objects" by (simp add: sel4_rules_def)
    have "t = s_contents s x" using texts[OF x] quiet[OF x] unfolding domain_writes(1) by simp
    then have "s' = s" unfolding domain_writes(1) by simp
    then show ?thesis using none s(1) by simp
  next
    case (domain_sends sl x rs b t)
    show ?thesis
    proof (cases "x \<in> ?Z")
      case True
      show ?thesis by (rule none, unfold domain_sends(1), rule but_atI) (use True in \<open>auto simp: same\<close>)
    next
      case False
      have x: "x \<in> tools" using domain_sends(4) by (simp add: sel4_rules_def)
      note slot = my_slot[OF domain_sends(2)[unfolded same(2)]]
      have "only_asks (config_of i) (i_names i) (i_mon i) c (named d) (DWrite (unat sl) t)" unfolding only_asks_def using cap[OF slot x False] by blast
      moreover have "acts_as (DWrite (unat sl) t)"
      proof (rule event)
        have "shown_of (c_plat (c_does i (named d) (DWrite (unat sl) t) c)) = ?s\<lparr>s_queue := (s_queue ?s)(x := s_queue ?s x @ [(unat b, named d, t)])\<rparr>"
          using domain_sends(5,6) tool[OF x False] by (simp add: slot sel4_rules_def Write_in_bits_to_rights Agentic_C_Domains.shown_after is_mem_def, simp add: shown_of_def)
        then show "but_at ?Z (shown_of (c_plat (c_does i (named d) (DWrite (unat sl) t) c))) s'"
          unfolding domain_sends(1) by (intro but_atI) (use False in \<open>auto simp: same sel4_rules_def\<close>)
      qed
      ultimately show ?thesis by blast
    qed
  next
    case (domain_calls sl x rs b t)
    show ?thesis
    proof (cases "x \<in> ?Z")
      case True
      show ?thesis by (rule none, unfold domain_calls(1), rule but_atI) (use True in \<open>auto simp: same\<close>)
    next
      case False
      have x: "x \<in> tools" using domain_calls(4) by (simp add: sel4_rules_def)
      note slot = my_slot[OF domain_calls(2)[unfolded same(2)]]
      have "only_asks (config_of i) (i_names i) (i_mon i) c (named d) (DCall (unat sl) t True)" unfolding only_asks_def using cap[OF slot x False] by blast
      moreover have "acts_as (DCall (unat sl) t True)"
      proof (rule event)
        have "shown_of (c_plat (c_does i (named d) (DCall (unat sl) t True) c)) = ?s\<lparr>s_inflight := (s_inflight ?s)(x := s_inflight ?s x @ [(unat b, named d, t)])\<rparr>"
          using domain_calls(5,6) tool[OF x False] by (simp add: slot sel4_rules_def Call_in_bits_to_rights Agentic_C_Domains.shown_after Let_def, simp add: shown_of_def)
        then show "but_at ?Z (shown_of (c_plat (c_does i (named d) (DCall (unat sl) t True) c))) s'"
          unfolding domain_calls(1) by (intro but_atI) (use False in \<open>auto simp: same sel4_rules_def\<close>)
      qed
      ultimately show ?thesis by blast
    qed
  qed
qed

text \<open>A step that changes a text writes to that page, through a slot with a grant to write. Any such slot will do for the event.\<close>

lemma writing_action:
  assumes x: "x \<in> objects" "text_of g1 x \<noteq> text_of g x"
  shows "\<exists>n rs b. c_slot (i_names i) (i_mon i) c (named d) n = Some (x, rs, b) \<and> rs AND 2 \<noteq> 0"
    and "c_slot (i_names i) (i_mon i) c (named d) n = Some (x, rs, b) \<Longrightarrow> rs AND 2 \<noteq> 0 \<Longrightarrow> acts_as (DWrite n (text_of g1 x))"
    and "is_mem (config_of i) (c_obj_name (i_names i) x)"
proof -
  let ?Z = "sanitisers i" and ?s = "shown_of (c_plat c)"
  obtain s s' where s: "but_at ?Z ?s s" "kernel_shows sel4_served (((g, m), h), w, told_of c) s (told_of c)" "(((g, m), h), ((g1, m), h)) \<in> domains_do {d} named said (s, s')"
    and change: "domain_changes (sel4_rules (\<lambda>x. x \<in> objects)) (num d) (named d) s s'"
    and texts: "\<And>x. x \<in> objects \<Longrightarrow> s_contents s x = text_of g x \<and> s_contents s' x = text_of g1 x" by (rule step_shown) blast
  note same = but_at_same[OF s(1)]
  show mem: "is_mem (config_of i) (c_obj_name (i_names i) x)"
    using numbers x(1) unfolding same_numbers_def objects_def is_mem_def by (auto split: if_splits)
  have differ: "s_contents s' x \<noteq> s_contents s x" using texts[OF x(1)] x(2) by simp
  have wrote: "s' = s\<lparr>s_contents := (s_contents s)(x := text_of g1 x)\<rparr> \<and> (\<exists>sl rs b. s_grants s (num d) sl = Some (x, rs, b) \<and> rs AND 2 \<noteq> 0)"
    using change
  proof cases
    case (domain_writes sl y rs b t)
    have y: "y = x" using differ unfolding domain_writes(1) by (auto split: if_splits)
    then have "t = text_of g1 x" using texts[OF x(1)] unfolding domain_writes(1) by simp
    then show ?thesis using domain_writes y by (auto simp: sel4_rules_def)
  qed (use differ in simp_all)
  then obtain sl u z where "s_grants ?s (num d) sl = Some (x, u, z)" "u AND 2 \<noteq> 0" unfolding same(2) by blast
  then show "\<exists>n rs b. c_slot (i_names i) (i_mon i) c (named d) n = Some (x, rs, b) \<and> rs AND 2 \<noteq> 0" using my_slot by blast
  assume slot: "c_slot (i_names i) (i_mon i) c (named d) n = Some (x, rs, b)" "rs AND 2 \<noteq> 0"
  show "acts_as (DWrite n (text_of g1 x))"
  proof (rule as_event[OF s(1-3)])
    have "shown_of (c_plat (c_does i (named d) (DWrite n (text_of g1 x)) c)) = ?s\<lparr>s_contents := (s_contents ?s)(x := text_of g1 x)\<rparr>"
      using mem slot(2) by (simp add: slot(1) Write_in_bits_to_rights Agentic_C_Domains.shown_after)
    then show "but_at ?Z (shown_of (c_plat (c_does i (named d) (DWrite n (text_of g1 x)) c))) s'"
      unfolding conjunct1[OF wrote] by (intro but_atI) (simp_all add: same)
  qed
qed

text \<open>The domain can also read a page that it changes, as far as the hardware goes.\<close>

lemma written_readable:
  assumes x: "x \<in> objects" "text_of g1 x \<noteq> text_of g x"
  shows "can_read (full_access (plat_access (c_plat c)) h) x d"
proof -
  obtain s where s: "but_at (sanitisers i) (shown_of (c_plat c)) s" "kernel_shows sel4_served (((g, m), h), w, told_of c) s (told_of c)" using told_part_of(2)[OF numbers r] by blast
  have all: "pages_in_place g (full_access (s_access s) h)" "hidden (snd (fst g))"
    using shows_all_shown[OF s(2)] unfolding shows_all_def shows_contents_def by auto
  have st: "(g, g1) \<in> untrusted_step aag U" "no_vcpu_active (arch_state (snd (fst g)))" "ct_running (snd (fst g)) \<Longrightarrow> cur_thread (snd (fst g)) = thread d"
    using step unfolding small_steps_def domain_steps_def by auto
  have "page_bytes (snd (fst g1)) x \<noteq> page_bytes (snd (fst g)) x" using x(2) unfolding text_of_def by auto
  from domain_step_pages(2)[OF st(1) all st(2,3) x(1) this] have "can_write (full_access (s_access s) h) x d" by blast
  moreover have "s_access s = plat_access (c_plat c)" using but_at_same(3)[OF s(1)] by (simp add: shown_of_def)
  ultimately show ?thesis unfolding can_write_def can_read_def by auto
qed

end

subsection \<open>A step of a server\<close>

definition srv_event :: "32 word \<Rightarrow> 32 word server_act \<Rightarrow> srv_action" where
  "srv_event x act = (if x \<in> sanitisers i then VRest else case act of Fills y t \<Rightarrow> if y \<in> objects then srv_of (i_names i) act else VRest | _ \<Rightarrow> srv_of (i_names i) act)"

lemma srv_event_rests: "srv_event x Rests = VRest"
  by (simp add: srv_event_def)

lemma server_event:
  assumes here: "stands (c_sel4 i p) (k, w, told_of c) c" and rel: "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c y"
    and x: "x \<in> tools" and step: "((k, w, ()), (k', w', ())) \<in> server_does x act"
    and own: "may_fill (\<lambda>y. y \<in> objects \<longrightarrow> c_fills (config_of i) (i_names i) (c_obj_name (i_names i) x) y) act"
    and out: "c_outside (config_of i) (i_names i) (i_mon i) q (Serve (c_obj_name (i_names i) x) (\<lambda>_. srv_event x act)) c c'"
      "c' = serves i (c_obj_name (i_names i) x) (srv_event x act) c"
  shows "((k, w, told_of c), (k', w', told_of c')) \<in> k_acts (c_sel4 i q) (Serve (c_obj_name (i_names i) x) (\<lambda>_. srv_event x act), c)"
proof -
  let ?Z = "sanitisers i" and ?s = "shown_of (c_plat c)" and ?x = "c_obj_name (i_names i) x"
  obtain s where s: "but_at ?Z ?s s" "kernel_shows sel4_served (k, w, told_of c) s (told_of c)" using kernel_here(2)[OF here] by blast
  have cnt: "i_count i \<le> obj_cnt (c_mem c) (i_mon i)" using rel unfolding c_rel_def by blast
  have ok: "c_cfg_ok (i_names i)" "obj_cnt (c_mem c) (i_mon i) \<le> 32"
  proof -
    obtain st where st: "op_state_rel (i_names i) (i_mon i) {} {} (c_mem c) st" "c_cfg_ok (i_names i)" by (rule c_relD[OF rel])
    show "c_cfg_ok (i_names i)" "obj_cnt (c_mem c) (i_mon i) \<le> 32" using st(2) op_state_relD(8)[OF st(1)] by blast+
  qed
  have obs: "y < obj_cnt (c_mem c) (i_mon i)" if "y \<in> objects" for y using numbers that cnt unfolding same_numbers_def objects_def by auto
  have x': "x < obj_cnt (c_mem c) (i_mon i)" using numbers x cnt unfolding same_numbers_def by auto
  define a where "a = (case act of Fills y _ \<Rightarrow> if y \<in> objects then act else Rests | _ \<Rightarrow> act)"
  have did: "((k, w, u), (k', w', u')) \<in> server_does x a" for u u' :: told
    using step unfolding server_does_def a_def
    by (cases k; cases "fst k"; cases k'; cases "fst k'"; cases act) (auto split: if_splits)
  have fill: "may_fill (\<lambda>y. y < obj_cnt (c_mem c) (i_mon i) \<and> c_fills (config_of i) (i_names i) ?x y) a"
    using own obs unfolding a_def by (cases act) auto
  have at: "but_at ?Z (shown_of (c_plat c')) (server_effect x a s)"
  proof (cases "x \<in> ?Z")
    case False
    have "srv_event x act = srv_of (i_names i) a" using False unfolding srv_event_def a_def by (cases act) auto
    then have "shown_of (c_plat c') = server_effect x a ?s" unfolding out(2) using srv_of_does[OF ok x' fill] by simp
    then show ?thesis using server_but_at[OF s(1) False] by simp
  next
    case True
    then have "a \<noteq> Fills y u" for y u using fill unfolding c_fills_def sanitisers_def by auto
    moreover have "c' = c" using True unfolding out(2) srv_event_def by simp
    ultimately show ?thesis using aside_but_at[OF s(1) True, of a] by simp
  qed
  have "\<exists>z \<in> tools. \<exists>act. ((k, w, told_of c), (k', w', told_of c')) \<in> server_does z act \<and> server_effect x a s = server_effect z act s"
    using x did by blast
  from real_event[OF out(1) s(1) at s(2) disjI2[OF this]] show ?thesis .
qed

section \<open>Steps of a pair of runs\<close>

lemma twin_facts:
  assumes "twinned L v v' c (k, w, t) c' (k', w', t')"
  obtains prog es x prog' es' x' where
    "reached i (c_sel4 i) pool v prog es c (k, w, told_of c)" "reached i (c_sel4 i) pool v' prog' es' c' (k', w', told_of c')"
    "stands (c_sel4 i prog) (k, w, told_of c) c" "stands (c_sel4 i prog') (k', w', told_of c') c'"
    "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c x" "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c' x'"
    "t = told_of c" "t' = told_of c'"
proof -
  obtain y y' where l: "led_to v c (k, w, t) y" "led_to v' c' (k', w', t') y'" using assms unfolding twins_def[OF c_sel4_follows] by blast
  obtain prog es x where a: "reached i (c_sel4 i) pool v prog es c (k, w, t)" "stands (c_sel4 i prog) (k, w, t) c"
    "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c x" by (rule on_sel4[OF l(1)]) blast
  obtain prog' es' x' where b: "reached i (c_sel4 i) pool v' prog' es' c' (k', w', t')" "stands (c_sel4 i prog') (k', w', t') c'"
    "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c' x'" by (rule on_sel4[OF l(2)]) blast
  have t: "t = told_of c" "t' = told_of c'" using kernel_here(1)[OF a(2)] kernel_here(1)[OF b(2)] by blast+
  show ?thesis by (rule that[OF a(1)[unfolded t] b(1)[unfolded t] a(2)[unfolded t] b(2)[unfolded t] a(3) b(3) t])
qed

context
  assumes tight: "tight_config (config_of i)"
begin

lemmas both_do = twins_both[OF c_sel4_follows tight]
lemmas high_does = twins_high[OF c_sel4_follows tight]
lemmas both_serve = twins_serve_both[OF c_sel4_follows tight]
lemmas high_serves = twins_serve_high[OF c_sel4_follows tight]
lemmas turned = twins_sym[OF c_sel4_follows]

text \<open>A step of a domain in one run alone. If the domain is within \<open>L\<close>, then it changes no text on a shared page.\<close>

lemma domain_alone:
  assumes t: "twinned L v v' c (((g, m), h), w, t) c' (k', w', t')" and room: "in_reach (shown_of (c_plat c))"
    and step: "(g, g1) \<in> small_steps {d}"
    and quiet: "\<And>x. c_taint (i_names i) (i_mon i) c (named d) \<subseteq> L \<Longrightarrow> x \<in> objects \<Longrightarrow> text_of g1 x = text_of g x"
  shows "\<exists>c1 c1'. twinned L v v' c1 (((g1, m), h), w, told_of c1) c1' (k', w', told_of c1') \<and> data_only c c1 \<and> data_only c' c1'"
proof -
  obtain prog es x prog' es' x' where f: "reached i (c_sel4 i) pool v prog es c (((g, m), h), w, told_of c)"
    "stands (c_sel4 i prog') (k', w', told_of c') c'" "t = told_of c" "t' = told_of c'"
    by (rule twin_facts[OF t]) blast
  note t' = t[unfolded f(3,4)]
  show ?thesis
  proof (cases "c_taint (i_names i) (i_mon i) c (named d) \<subseteq> L")
    case True
    obtain a where a: "only_asks (config_of i) (i_names i) (i_mon i) c (named d) a"
      and acts: "\<forall>q. c_outside (config_of i) (i_names i) (i_mon i) q (Go (named d)) c (c_does i (named d) a c)
        \<longrightarrow> ((((g, m), h), w, told_of c), (((g1, m), h), w, told_of (c_does i (named d) a c))) \<in> k_acts (c_sel4 i q) (Go (named d), c)"
      using quiet_action[OF f(1) room step quiet[OF True]] by blast
    have caps: "c_caps (i_names i) (i_mon i) c (named d) = c_caps (i_names i) (i_mon i) c' (named d)" using twins_low(2)[OF c_sel4_follows t' True] by blast
    then have a': "only_asks (config_of i) (i_names i) (i_mon i) c' (named d) a" using a unfolding only_asks_def by simp
    have "twinned L v v' (c_does i (named d) a c) (((g1, m), h), w, told_of (c_does i (named d) a c)) (c_does i (named d) a c') (k', w', told_of (c_does i (named d) a c'))"
      by (rule both_do[OF t' True asks_can(1)[OF a] asks_can(2)[OF a]]) (use acts still_event[OF f(2) asks_more[OF a']] in blast)+
    then show ?thesis using does_data by blast
  next
    case False
    have "\<exists>a. a \<noteq> DIdle \<and> (\<forall>n R. a = DCopy n R \<longrightarrow> R = {})
        \<and> (\<forall>n e l y. a = DCall n e l \<longrightarrow> c_caps (i_names i) (i_mon i) c (named d) n = Some y \<longrightarrow> g_kind (config_of i) (k_obj y) \<noteq> Some Sanitiser)
        \<and> (\<forall>q. c_outside (config_of i) (i_names i) (i_mon i) q (Go (named d)) c (c_does i (named d) a c)
          \<longrightarrow> ((((g, m), h), w, told_of c), (((g1, m), h), w, told_of (c_does i (named d) a c))) \<in> k_acts (c_sel4 i q) (Go (named d), c))"
    proof (cases "\<forall>x \<in> objects. text_of g1 x = text_of g x")
      case True
      then obtain a where a: "only_asks (config_of i) (i_names i) (i_mon i) c (named d) a"
        and acts: "\<forall>q. c_outside (config_of i) (i_names i) (i_mon i) q (Go (named d)) c (c_does i (named d) a c)
          \<longrightarrow> ((((g, m), h), w, told_of c), (((g1, m), h), w, told_of (c_does i (named d) a c))) \<in> k_acts (c_sel4 i q) (Go (named d), c)"
        using quiet_action[OF f(1) room step] by blast
      show ?thesis by (rule exI[of _ a]) (use asks_can[OF a] acts in blast)
    next
      case False
      then obtain x where x: "x \<in> objects" "text_of g1 x \<noteq> text_of g x" by blast
      note w = writing_action[OF f(1) room step x]
      obtain n rs b where slot: "c_slot (i_names i) (i_mon i) c (named d) n = Some (x, rs, b)" "rs AND 2 \<noteq> 0" using w(1) by blast
      show ?thesis by (rule exI[of _ "DWrite n (text_of g1 x)"]) (use w(2)[OF slot] in simp)
    qed
    then obtain a where a: "a \<noteq> DIdle" "\<And>n R. a = DCopy n R \<Longrightarrow> R = {}"
        "\<And>n e l y. a = DCall n e l \<Longrightarrow> c_caps (i_names i) (i_mon i) c (named d) n = Some y \<Longrightarrow> g_kind (config_of i) (k_obj y) \<noteq> Some Sanitiser"
      and acts: "\<And>q. c_outside (config_of i) (i_names i) (i_mon i) q (Go (named d)) c (c_does i (named d) a c)
          \<Longrightarrow> ((((g, m), h), w, told_of c), (((g1, m), h), w, told_of (c_does i (named d) a c))) \<in> k_acts (c_sel4 i q) (Go (named d), c)" by blast
    have "twinned L v v' (c_does i (named d) a c) (((g1, m), h), w, told_of (c_does i (named d) a c)) c' (k', w', told_of c')"
      by (rule high_does[OF t' False a(1)], erule a(2), erule(1) a(3), erule acts)
    then show ?thesis using does_data data_only_steps(1) by blast
  qed
qed

text \<open>A domain within \<open>L\<close> has its turn in both runs. If it changes a text, then it changes the same one in both, to the same.\<close>

lemma domain_both:
  assumes t: "twinned L v v' c (((g, m), h), w, t) c' (((g', m'), h'), w', t')" and room: "in_reach (shown_of (c_plat c))" "in_reach (shown_of (c_plat c'))"
    and step: "(g, g1) \<in> small_steps {d}" "(g', g1') \<in> small_steps {d}" and low: "c_taint (i_names i) (i_mon i) c (named d) \<subseteq> L"
    and same: "\<And>x. x \<in> objects \<Longrightarrow> text_of g1 x \<noteq> text_of g x \<or> text_of g1' x \<noteq> text_of g' x
      \<Longrightarrow> text_of g1 x = text_of g1' x \<and> text_of g x = text_of g' x"
  shows "\<exists>c1 c1'. twinned L v v' c1 (((g1, m), h), w, told_of c1) c1' (((g1', m'), h'), w', told_of c1') \<and> data_only c c1 \<and> data_only c' c1'"
proof (cases "\<exists>x \<in> objects. text_of g1 x \<noteq> text_of g x")
  case True
  then obtain x where x: "x \<in> objects" "text_of g1 x \<noteq> text_of g x" by blast
  have x': "text_of g1 x = text_of g1' x" "text_of g1' x \<noteq> text_of g' x" using same[OF x(1)] x(2) by auto
  obtain prog es y prog' es' y' where f: "reached i (c_sel4 i) pool v prog es c (((g, m), h), w, told_of c)"
    "reached i (c_sel4 i) pool v' prog' es' c' (((g', m'), h'), w', told_of c')"
    "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c y" "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c' y'"
    "t = told_of c" "t' = told_of c'"
    by (rule twin_facts[OF t]) blast
  note t' = t[unfolded f(5,6)]
  note w = writing_action[OF f(1) room(1) step(1) x] and w' = writing_action[OF f(2) room(2) step(2) x(1) x'(2)]
  obtain n rs b where slot: "c_slot (i_names i) (i_mon i) c (named d) n = Some (x, rs, b)" "rs AND 2 \<noteq> 0" using w(1) by blast
  have caps: "c_caps (i_names i) (i_mon i) c (named d) = c_caps (i_names i) (i_mon i) c' (named d)" using twins_low(2)[OF c_sel4_follows t' low] by blast
  obtain rs' b' where slot': "c_slot (i_names i) (i_mon i) c' (named d) n = Some (x, rs', b')" "rs' AND 2 \<noteq> 0" using same_slot[OF f(3,4) caps slot] by blast
  let ?a = "DWrite n (text_of g1 x)"
  have "twinned L v v' (c_does i (named d) ?a c) (((g1, m), h), w, told_of (c_does i (named d) ?a c)) (c_does i (named d) ?a c') (((g1', m'), h'), w', told_of (c_does i (named d) ?a c'))"
    by (rule both_do[OF t' low]) (simp, simp, use w(2)[OF slot] in blast, use w'(2)[OF slot', folded x'(1)] in blast)
  then show ?thesis using does_data by blast
next
  case False
  then have q: "\<And>x. x \<in> objects \<Longrightarrow> text_of g1 x = text_of g x" "\<And>x. x \<in> objects \<Longrightarrow> text_of g1' x = text_of g' x" using same by metis+
  obtain c1 c1' where one: "twinned L v v' c1 (((g1, m), h), w, told_of c1) c1' (((g', m'), h'), w', told_of c1')" "data_only c c1" "data_only c' c1'"
    using domain_alone[OF t room(1) step(1) q(1)] by blast
  have room': "in_reach (shown_of (c_plat c1'))" using room(2) unfolding in_reach_def data_only_frame(2)[OF one(3)] .
  obtain c2 c2' where "twinned L v' v c2' (((g1', m'), h'), w', told_of c2') c2 (((g1, m), h), w, told_of c2)" "data_only c1' c2'" "data_only c1 c2"
    using domain_alone[OF turned[OF one(1)] room' step(2) q(2)] by blast
  then show ?thesis using turned data_only_trans one(2,3) by blast
qed

lemma server_alone:
  assumes t: "twinned L v v' c (k, w, t) c' (k', w', t')" and x: "x \<in> tools" and step: "((k, w, ()), (k1, w1, ())) \<in> server_does x act"
    and own: "may_fill (\<lambda>y. y \<in> objects \<longrightarrow> c_fills (config_of i) (i_names i) (c_obj_name (i_names i) x) y) act"
    and quiet: "g_label (config_of i) (c_obj_name (i_names i) x) \<subseteq> L \<Longrightarrow> act = Rests"
  shows "\<exists>c1 c1'. twinned L v v' c1 (k1, w1, told_of c1) c1' (k', w', told_of c1') \<and> data_only c c1 \<and> data_only c' c1'"
proof -
  obtain prog es y prog' es' y' where f: "stands (c_sel4 i prog) (k, w, told_of c) c" "stands (c_sel4 i prog') (k', w', told_of c') c'"
    "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c y" "t = told_of c" "t' = told_of c'"
    by (rule twin_facts[OF t]) blast
  note t' = t[unfolded f(4,5)]
  let ?x = "c_obj_name (i_names i) x" and ?a = "srv_event x act"
  let ?c = "serves i ?x ?a c"
  note acts = server_event[OF f(1,3) x step own _ refl]
  show ?thesis
  proof (cases "g_label (config_of i) ?x \<subseteq> L")
    case False
    from high_serves[OF t' False acts] show ?thesis using serves_data data_only_steps(1) by blast
  next
    case True
    then have a: "?a = VRest" using quiet srv_event_rests by simp
    have still: "((k', w', told_of c'), (k', w', told_of (serves i ?x ?a c'))) \<in> k_acts (c_sel4 i q) (Serve ?x (\<lambda>_. ?a), c')"
      if "c_outside (config_of i) (i_names i) (i_mon i) q (Serve ?x (\<lambda>_. ?a)) c' (serves i ?x ?a c')" for q
      by (rule still_event[OF f(2) _ that]) (simp add: a more_waits_def)
    from both_serve[OF t' acts still] show ?thesis using serves_data by blast
  qed
qed

lemma server_both:
  assumes t: "twinned L v v' c (k, w, t) c' (k', w', t')" and x: "x \<in> tools"
    and step: "((k, w, ()), (k1, w1, ())) \<in> server_does x act" "((k', w', ()), (k1', w1', ())) \<in> server_does x act"
    and own: "may_fill (\<lambda>y. y \<in> objects \<longrightarrow> c_fills (config_of i) (i_names i) (c_obj_name (i_names i) x) y) act"
  shows "\<exists>c1 c1'. twinned L v v' c1 (k1, w1, told_of c1) c1' (k1', w1', told_of c1') \<and> data_only c c1 \<and> data_only c' c1'"
proof -
  obtain prog es y prog' es' y' where f: "stands (c_sel4 i prog) (k, w, told_of c) c" "stands (c_sel4 i prog') (k', w', told_of c') c'"
    "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c y" "c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i) c' y'"
    "t = told_of c" "t' = told_of c'"
    by (rule twin_facts[OF t]) blast
  from both_serve[OF t[unfolded f(5,6)] server_event[OF f(1,3) x step(1) own _ refl] server_event[OF f(2,4) x step(2) own _ refl]]
  show ?thesis using serves_data by blast
qed

lemma monitor_alone:
  assumes t: "twinned L v v' c (k, w, t) c' (k', w', t')" and step: "((k, w, ()), (k1, w1, ())) \<in> monitor_quiet"
  shows "twinned L v v' c (k1, w1, t) c' (k', w', t')"
proof (rule twins_quiet[OF c_sel4_follows t])
  have "((k, w, t), (k1, w1, t)) \<in> monitor_quiet" by (rule iffD1[OF told_free(2) step])
  then show "((k, w, t), (k1, w1, t)) \<in> k_quiet (c_sel4 i q)" for q
    unfolding c_sel4_def on_c_def by (simp add: set_aside_fields looking_fields) (simp add: sel4_served_def)
qed

end

end

end

end
