(*
 * The C monitor starts in a state that stands for a model that has just booted (init_some and
 * init_rel in Agentic_Refinement.thy).
 *)

theory Agentic_C_Boot
  imports Agentic_C_Observe Agentic_C_Start
begin

setup \<open>Cached_Theory_Simproc.init_thy\<close>

hide_const (open) com.Call

section \<open>What core.c does not know\<close>

text \<open>
  How each tool server answers, and where each sanitiser puts what it lets through. The C monitor
  has no counterpart for these. They are the same whatever the secret data are.
\<close>

record tools =
  t_answer :: "obj_id \<Rightarrow> string \<Rightarrow> string list \<Rightarrow> string"
  t_sink :: "obj_id \<Rightarrow> obj_id option"
  t_filter :: "obj_id \<Rightarrow> string \<Rightarrow> bool"

text \<open>What the memory objects contain at first, and what each tool server holds.\<close>

record secrets =
  v_contents :: "obj_id \<Rightarrow> string"
  v_response :: "obj_id \<Rightarrow> string"

section \<open>The model, booted with the table\<close>

text \<open>Row \<open>i\<close> of the table that the boot task gives to @{const agentic_set_up'} describes this object.\<close>

definition described :: "c_cfg \<Rightarrow> 8 word \<Rightarrow> tools \<Rightarrow> secrets \<Rightarrow> nat \<Rightarrow> agentic_object_setup_C \<Rightarrow> obj_state" where
  "described cf labels T v i r = (let x = c_obj_name cf (of_nat i); k = to_kind (agentic_object_setup_C.kind_C r) in
    a_store\<lparr>o_name := x, o_kind := k, o_label := bits_to_label (c_lbl_name cf) (row_label labels r),
      o_clearance := to_clearance (c_lbl_name cf) k (agentic_object_setup_C.clearance_C r),
      o_server := to_server (c_pd_name cf) (agentic_object_setup_C.server_C r),
      o_selected_by := badge_range (agentic_object_setup_C.badge_first_C r) (agentic_object_setup_C.badge_last_C r),
      o_contents := v_contents v x, o_response := v_response v x,
      o_answer := t_answer T x, o_sink := t_sink T x, o_filter := t_filter T x\<rparr>)"

definition c_boot :: "c_cfg \<Rightarrow> 8 word \<Rightarrow> (nat \<Rightarrow> agentic_object_setup_C) \<Rightarrow> nat \<Rightarrow> tools \<Rightarrow> secrets \<Rightarrow> monitor_state" where
  "c_boot cf labels f n T v = fold (\<lambda>i s. the (add_object (described cf labels T v i (f i)) s)) [0..<n] init_state"

definition c_config :: "c_cfg \<Rightarrow> 8 word \<Rightarrow> (nat \<Rightarrow> agentic_object_setup_C) \<Rightarrow> nat \<Rightarrow> tools \<Rightarrow> Agentic_Flow_System.config" where
  "c_config cf labels f n T = cfg (c_boot cf labels f n T \<lparr>v_contents = \<lambda>_. '''', v_response = \<lambda>_. ''''\<rparr>)"

lemma described_fields [simp]:
  "o_name (described cf labels T v i r) = c_obj_name cf (of_nat i)"
  "o_kind (described cf labels T v i r) = to_kind (agentic_object_setup_C.kind_C r)"
  "o_badges (described cf labels T v i r) = {}" "\<not> o_external (described cf labels T v i r)"
  "o_queue (described cf labels T v i r) = []" "o_inflight (described cf labels T v i r) = []"
  "o_received (described cf labels T v i r) = []"
  "o_kind (described cf labels T v i r) = Sanitiser \<Longrightarrow> o_clearance (described cf labels T v i r) = None"
  by (simp_all add: described_def Let_def a_store_def to_clearance_def)

lemma add_new:
  assumes "m_objects s (o_name ob) = None" "o_kind ob = Sanitiser \<Longrightarrow> o_clearance ob = None" "\<not> o_external ob"
    and "o_queue ob = []" "o_inflight ob = []" "o_received ob = []"
  shows "\<exists>s' M. add_object ob s = Some s' \<and> m_objects s' = (m_objects s)(o_name ob \<mapsto> ob\<lparr>o_mapped := M\<rparr>)"
proof -
  let ?M = "case o_server ob of Some srv \<Rightarrow> if o_kind ob = Buffer then {srv} else {} | None \<Rightarrow> {}"
  have "ob\<lparr>o_clearance := if o_kind ob = Sanitiser then None
      else if o_external ob \<and> o_clearance ob = None then Some {} else o_clearance ob,
      o_mapped := ?M, o_queue := [], o_inflight := [], o_received := []\<rparr> = ob\<lparr>o_mapped := ?M\<rparr>"
    using assms by (cases ob) auto
  moreover have "m_objects (use_slot monitor_pd u) = m_objects u" for u by (simp add: use_slot_def split: option.split)
  moreover have "m_objects (case o_server ob of Some srv \<Rightarrow> ensure_pd srv s | None \<Rightarrow> s) = m_objects s"
    by (simp split: option.split)
  ultimately show ?thesis using assms(1) unfolding add_object_def Let_def by (simp add: domIff) blast
qed

lemma c_boot_objects:
  assumes cf: "c_cfg_ok cf" and n: "n \<le> 32"
  shows "booted (c_boot cf labels f n T v)"
    and "dom (m_objects (c_boot cf labels f n T v)) = (\<lambda>i. c_obj_name cf (of_nat i)) ` {..<n}"
    and "i < n \<Longrightarrow> \<exists>M. m_objects (c_boot cf labels f n T v) (c_obj_name cf (of_nat i)) =
      Some (described cf labels T v i (f i)\<lparr>o_mapped := M\<rparr>)"
proof -
  have name: "c_obj_name cf (of_nat i) = c_obj_name cf (of_nat j) \<longleftrightarrow> i = j" if "i < 32" "j < 32" for i j
  proof -
    have u: "unat (of_nat i :: 32 word) = i" "unat (of_nat j :: 32 word) = j"
      using that by (simp_all add: unat_of_nat_eq)
    have "(of_nat i :: 32 word) < 32" "(of_nat j :: 32 word) < 32" unfolding word_less_nat_alt u using that by simp_all
    from obj_name_eq'[OF cf this] show ?thesis using u by metis
  qed
  have "booted (c_boot cf labels f n T v) \<and>
      dom (m_objects (c_boot cf labels f n T v)) = (\<lambda>i. c_obj_name cf (of_nat i)) ` {..<n} \<and>
      (\<forall>i < n. \<exists>M. m_objects (c_boot cf labels f n T v) (c_obj_name cf (of_nat i)) =
        Some (described cf labels T v i (f i)\<lparr>o_mapped := M\<rparr>))"
    using n
  proof (induction n)
    case 0
    then show ?case by (simp add: c_boot_def booted_init) (simp add: init_state_def)
  next
    case (Suc n)
    let ?s = "c_boot cf labels f n T v" and ?ob = "described cf labels T v n (f n)"
    have IH: "booted ?s" "dom (m_objects ?s) = (\<lambda>i. c_obj_name cf (of_nat i)) ` {..<n}"
      "\<And>i. i < n \<Longrightarrow> \<exists>M. m_objects ?s (c_obj_name cf (of_nat i)) = Some (described cf labels T v i (f i)\<lparr>o_mapped := M\<rparr>)"
      using Suc by simp_all
    have "o_name ?ob \<notin> dom (m_objects ?s)" unfolding IH(2) using name Suc.prems by auto
    then have "m_objects ?s (o_name ?ob) = None" by blast
    then obtain s' M where s': "add_object ?ob ?s = Some s'" "m_objects s' = (m_objects ?s)(o_name ?ob \<mapsto> ?ob\<lparr>o_mapped := M\<rparr>)"
      using add_new[of ?s ?ob] by auto
    have eq: "c_boot cf labels f (Suc n) T v = s'" using s'(1) by (simp add: c_boot_def)
    show ?case
      unfolding eq
    proof (intro conjI allI impI)
      show "booted s'" by (rule booted_add[OF IH(1) s'(1)])
      show "dom (m_objects s') = (\<lambda>i. c_obj_name cf (of_nat i)) ` {..<Suc n}"
        unfolding s'(2) lessThan_Suc using IH(2) by simp
      show "\<exists>M. m_objects s' (c_obj_name cf (of_nat i)) = Some (described cf labels T v i (f i)\<lparr>o_mapped := M\<rparr>)"
        if "i < Suc n" for i
      proof (cases "i = n")
        case True
        then show ?thesis unfolding s'(2) by auto
      next
        case False
        then have i: "i < n" using that by simp
        then have "c_obj_name cf (of_nat i) \<noteq> o_name ?ob" using name[of i n] False Suc.prems by simp
        then show ?thesis using IH(3)[OF i] unfolding s'(2) fun_upd_apply by (simp only: if_False)
      qed
    qed
  qed
  then show "booted (c_boot cf labels f n T v)"
    "dom (m_objects (c_boot cf labels f n T v)) = (\<lambda>i. c_obj_name cf (of_nat i)) ` {..<n}"
    "i < n \<Longrightarrow> \<exists>M. m_objects (c_boot cf labels f n T v) (c_obj_name cf (of_nat i)) =
      Some (described cf labels T v i (f i)\<lparr>o_mapped := M\<rparr>)" by blast+
qed

lemma c_boot_badges:
  assumes "c_cfg_ok cf" "n \<le> 32"
  shows "unused_badges (c_boot cf labels f n T v)"
  unfolding unused_badges_def
proof (intro allI impI)
  fix x ob assume ob: "m_objects (c_boot cf labels f n T v) x = Some ob"
  then obtain i where i: "i < n" "x = c_obj_name cf (of_nat i)" using c_boot_objects(2)[OF assms] by blast
  obtain M where "m_objects (c_boot cf labels f n T v) x = Some (described cf labels T v i (f i)\<lparr>o_mapped := M\<rparr>)"
    using c_boot_objects(3)[OF assms i(1), of labels f T v] unfolding i(2) by blast
  then show "o_badges ob = {}" using ob by simp
qed

text \<open>What the observations and the configuration depend on.\<close>

definition same_view :: "obj_state \<Rightarrow> obj_state \<Rightarrow> bool" where
  "same_view ob ob' \<equiv> o_kind ob' = o_kind ob \<and> o_label ob' = o_label ob \<and> o_clearance ob' = o_clearance ob \<and>
    o_server ob' = o_server ob \<and> o_sink ob' = o_sink ob \<and> o_filter ob' = o_filter ob \<and>
    o_selected_by ob' = o_selected_by ob \<and> o_answer ob' = o_answer ob \<and>
    o_contents ob' = o_contents ob \<and> o_response ob' = o_response ob"

lemma same_view_mapped: "same_view ob ob' \<Longrightarrow> same_view (ob\<lparr>o_mapped := M\<rparr>) ob'"
  by (simp add: same_view_def)

lemma same_view_cfg:
  assumes "\<And>x. rel_option same_view (m_objects s x) (m_objects t x)"
  shows "cfg t = cfg s"
  by (rule cfg_same, rule option.rel_mono_strong[OF assms]) (simp add: same_view_def)

lemma same_view_fields:
  assumes "\<And>x. rel_option same_view (m_objects s x) (m_objects t x)"
  shows "obj_field t '''' o_contents = obj_field s '''' o_contents" "obj_field t '''' o_response = obj_field s '''' o_response"
proof -
  have "obj_field t '''' o_contents x = obj_field s '''' o_contents x \<and> obj_field t '''' o_response x = obj_field s '''' o_response x" for x
    using assms[of x] by (cases rule: option.rel_cases) (simp_all add: obj_field_def same_view_def)
  then show "obj_field t '''' o_contents = obj_field s '''' o_contents" "obj_field t '''' o_response = obj_field s '''' o_response"
    by blast+
qed

lemma same_views:
  assumes "dom (m_objects s) = g ` I" "dom (m_objects t) = g ` I"
    and "\<And>i. i \<in> I \<Longrightarrow> \<exists>a b. m_objects s (g i) = Some a \<and> m_objects t (g i) = Some b \<and> same_view a b"
  shows "rel_option same_view (m_objects s x) (m_objects t x)"
proof (cases "x \<in> g ` I")
  case True
  then show ?thesis using assms(3) by fastforce
next
  case False
  then have "m_objects s x = None" "m_objects t x = None" using assms(1,2) by blast+
  then show ?thesis by simp
qed

text \<open>The configuration does not depend on the secret data.\<close>

lemma c_config_any:
  assumes "c_cfg_ok cf" "n \<le> 32"
  shows "cfg (c_boot cf labels f n T v) = c_config cf labels f n T"
  unfolding c_config_def
proof (rule cfg_same)
  fix x
  let ?z = "\<lparr>v_contents = \<lambda>_. '''', v_response = \<lambda>_. ''''\<rparr>"
  note at = c_boot_objects[OF assms, where labels = labels and f = f and T = T]
  show "rel_option (\<lambda>ob ob'. o_kind ob' = o_kind ob \<and> o_label ob' = o_label ob \<and>
      o_clearance ob' = o_clearance ob \<and> o_server ob' = o_server ob \<and> o_sink ob' = o_sink ob \<and>
      o_filter ob' = o_filter ob \<and> o_selected_by ob' = o_selected_by ob \<and> o_answer ob' = o_answer ob)
    (m_objects (c_boot cf labels f n T ?z) x) (m_objects (c_boot cf labels f n T v) x)"
  proof (cases "x \<in> (\<lambda>i. c_obj_name cf (of_nat i)) ` {..<n}")
    case True
    then obtain i where i: "i < n" "x = c_obj_name cf (of_nat i)" by blast
    obtain M M' where "m_objects (c_boot cf labels f n T ?z) x = Some (described cf labels T ?z i (f i)\<lparr>o_mapped := M\<rparr>)"
      "m_objects (c_boot cf labels f n T v) x = Some (described cf labels T v i (f i)\<lparr>o_mapped := M'\<rparr>)"
      using at(3)[OF i(1), of ?z] at(3)[OF i(1), of v] unfolding i(2) by blast
    then show ?thesis by (simp add: described_def Let_def)
  next
    case False
    then have "m_objects (c_boot cf labels f n T ?z) x = None" "m_objects (c_boot cf labels f n T v) x = None"
      using at(2) by blast+
    then show ?thesis by simp
  qed
qed

section \<open>The model that the set-up proofs give\<close>

text \<open>Fill in what the C monitor does not know. None of it is in @{const state_rel}.\<close>

definition equip :: "tools \<Rightarrow> secrets \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "equip T v s = s\<lparr>m_objects := \<lambda>x. map_option (\<lambda>ob. ob\<lparr>o_response := v_response v x, o_answer := t_answer T x,
    o_sink := t_sink T x, o_filter := t_filter T x\<rparr>) (m_objects s x)\<rparr>"

lemma equip_fields [simp]:
  "m_caps (equip T v s) = m_caps s" "m_pds (equip T v s) = m_pds s"
  "m_originals (equip T v s) = m_originals s" "m_next_id (equip T v s) = m_next_id s"
  "m_objects (equip T v s) x = map_option (\<lambda>ob. ob\<lparr>o_response := v_response v x, o_answer := t_answer T x,
    o_sink := t_sink T x, o_filter := t_filter T x\<rparr>) (m_objects s x)"
  "dom (m_objects (equip T v s)) = dom (m_objects s)"
  by (auto simp: equip_def)

lemma equip_ensure_pd: "equip T v (ensure_pd p s) = ensure_pd p (equip T v s)"
  by (cases "m_pds s p") (simp_all add: ensure_pd_def equip_def)

lemma equip_fold: "equip T v (fold ensure_pd ps b) = fold ensure_pd ps (equip T v b)"
  by (induction ps arbitrary: b) (simp_all add: equip_ensure_pd)

lemma equip_add_object:
  assumes "add_object ob s = Some t"
  shows "add_object (ob\<lparr>o_response := v_response v (o_name ob), o_answer := t_answer T (o_name ob),
    o_sink := t_sink T (o_name ob), o_filter := t_filter T (o_name ob)\<rparr>) (equip T v s) = Some (equip T v t)"
proof -
  have slot: "use_slot monitor_pd (equip T v u) = equip T v (use_slot monitor_pd u)"
    "next_slot (equip T v u) monitor_pd = next_slot u monitor_pd" for u
    by (simp_all add: use_slot_def next_slot_def equip_def split: option.split)
  show ?thesis
    using assms
    apply (cases "o_server ob")
    apply (auto simp: add_object_def Let_def slot simp flip: equip_ensure_pd split: if_split_asm)
    apply (auto simp: equip_def use_slot_def ensure_pd_def next_slot_def fun_eq_iff split: option.split)
    done
qed

lemma booted_equip: "booted b \<Longrightarrow> booted (equip T v b)"
proof (induction rule: booted.induct)
  case booted_init
  have "equip T v init_state = init_state" by (simp add: equip_def init_state_def)
  then show ?case by (simp add: booted.booted_init)
next
  case (booted_add s ob s')
  show ?case by (rule booted.booted_add[OF booted_add.IH equip_add_object[OF booted_add.hyps(2)]])
qed

lemma set_up_equip:
  assumes "set_up st"
  shows "set_up (equip T v st)"
proof -
  obtain b ps where "booted b" "monitor_pd \<notin> set ps" "st = fold ensure_pd ps b"
    using assms unfolding set_up_def by blast
  then show ?thesis using booted_equip equip_fold unfolding set_up_def by blast
qed

lemma state_rel_equip:
  assumes rel: "state_rel cf m s st" and up: "set_up st"
  shows "state_rel cf m s (equip T v st)"
proof -
  let ?st = "equip T v st"
  have core: "core_inv ?st" using reachable_core[OF set_up_reachable[OF set_up_equip[OF up]]] .
  have op: "op_state_rel cf m {} {} s st" and q: "queue_has_write st"
    using rel unfolding state_rel_def base_state_rel_def by blast+
  have obj: "\<exists>ao. m_objects ?st (c_obj_name cf ob) = Some ao \<and>
      obj_rel cf (phantom_machine_state_'' s) (pd_cnt s m) ob (get_c_obj s m ob) ao" if "ob < obj_cnt s m" for ob
    by (rule op_state_rel_obj[OF op that]) (auto simp: obj_rel_def)
  have named: "caps_named ?st = caps_named st" "badge_owner ?st = badge_owner st" "slot_order ?st = slot_order st"
    by (simp_all only: caps_named_def badge_owner_def slot_order_def equip_fields)
  have match: "cap_matches cf ?st pd sl cc ac = cap_matches cf st pd sl cc ac" for pd sl cc ac
    by (simp only: cap_matches_def equip_fields)
  have "op_state_rel cf m {} {} s ?st"
    using op unfolding op_state_rel_def named match equip_fields(1-4,6)
    by (elim conjE, intro conjI) (assumption | use obj in blast)+
  moreover have "queue_has_write ?st"
    unfolding queue_has_write_def
  proof (intro allI impI, elim conjE)
    fix x ob b p d assume ob: "m_objects ?st x = Some ob" "(b, p, d) \<in> set (o_queue ob)"
    then obtain o1 where "m_objects st x = Some o1" "o_queue ob = o_queue o1" by auto
    then have "has_badge_right st x b Write" using q ob(2) unfolding queue_has_write_def by metis
    then show "has_badge_right ?st x b Write" by (simp add: has_badge_right_def live_caps_def)
  qed
  ultimately show ?thesis using core unfolding state_rel_def core_inv_def base_state_rel_def by blast
qed

lemma linked_fold:
  assumes "linked b h"
  shows "linked (fold ensure_pd ps b) h \<and> see (fold ensure_pd ps b) h = see b h \<and> cfg (fold ensure_pd ps b) = cfg b"
  using assms
proof (induction ps arbitrary: b)
  case (Cons p ps)
  have "linked (ensure_pd p b) h"
    using Cons.prems ensure_pd_core plain_ensure unfolding linked_def cfg_ensure see_ensure by blast
  then show ?case using Cons.IH[of "ensure_pd p b"] by (simp add: cfg_ensure)
qed simp

lemma set_up_linked:
  assumes "set_up st" "unused_badges st"
  shows "linked st (\<lambda>_. [])" "see st (\<lambda>_. []) = yboot (obj_field st '''' o_contents) (obj_field st '''' o_response)"
proof -
  obtain b ps where b: "booted b" "st = fold ensure_pd ps b" using assms(1) unfolding set_up_def by blast
  have obj: "m_objects st = m_objects b" unfolding b(2) by (induction ps arbitrary: b) simp_all
  then have "unused_badges b" using assms(2) by (simp add: unused_badges_def)
  note l = booted_linked[OF b(1) this]
  show "linked st (\<lambda>_. [])" "see st (\<lambda>_. []) = yboot (obj_field st '''' o_contents) (obj_field st '''' o_response)"
    using linked_fold[OF l(1), of ps] l(2) unfolding b(2)[symmetric] obj_field_def obj by simp_all
qed

section \<open>The start\<close>

text \<open>
  The states in which the monitor can start to wait for requests, if memory was in the state \<open>s\<close>.
  The set-up has accepted the table. What the boot task then has to ensure about the platform is
  \<open>ready_table\<close>, that domains can be suspended, and that the memory objects and the tools hold the secret data. No
  domain has read anything, and no tool has acted.
\<close>

definition c_starts :: "c_cfg \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> agentic_object_setup_C ptr \<Rightarrow> 32 word \<Rightarrow> 8 word \<Rightarrow>
    lifted_globals \<Rightarrow> secrets \<Rightarrow> c_state \<Rightarrow> bool" where
  "c_starts cf m pds rows n labels s v c \<longleftrightarrow> (\<exists>r t ps. can_end (agentic_set_up' m pds rows n labels) s r t \<and> r \<noteq> 0 \<and>
    ready_table pds (row s rows) n ps \<and> plat_can_stop ps \<and>
    (\<forall>i < unat n. plat_contents ps (of_nat i) = v_contents v (c_obj_name cf (of_nat i))) \<and>
    c = \<lparr>c_mem = put_plat ps t, c_seen = \<lambda>_. [], c_recv = \<lambda>_. [],
      c_resp = \<lambda>x. if \<exists>i < unat n. x = c_obj_name cf (of_nat i) then v_response v x else ''''\<rparr>)"

theorem c_starts_rel:
  assumes start: "zeroed cf m s" and rows: "rows_ok s rows n" and c: "c_starts cf m pds rows n labels s v c"
  shows "c_rel (c_config cf labels (row s rows) (unat n) T) cf m pds n c
    (c_boot cf labels (row s rows) (unat n) T v, \<lambda>_. [])"
proof -
  let ?f = "row s rows" and ?n = "unat n"
  let ?b = "c_boot cf labels ?f ?n T"
  obtain r t ps where t: "can_end (agentic_set_up' m pds rows n labels) s r t" "r \<noteq> 0"
    and ps: "ready_table pds ?f n ps" "plat_can_stop ps"
      "\<And>i. i < ?n \<Longrightarrow> plat_contents ps (of_nat i) = v_contents v (c_obj_name cf (of_nat i))"
    and c: "c = \<lparr>c_mem = put_plat ps t, c_seen = \<lambda>_. [], c_recv = \<lambda>_. [],
      c_resp = \<lambda>x. if \<exists>i < ?n. x = c_obj_name cf (of_nat i) then v_response v x else ''''\<rparr>"
    using c unfolding c_starts_def by blast
  have cf: "c_cfg_ok cf" using start unfolding zeroed_def by blast
  have "r \<noteq> 0 \<longrightarrow> holds_rows m labels pds ?f ?n t \<and>
      (\<forall>ps. ready_table pds ?f n ps \<longrightarrow> (\<exists>st. set_up st \<and> state_rel cf m (put_plat ps t) st))"
    by (rule can_endD[OF _ t(1)], rule runs_to_weaken[OF set_up_establishes_state_rel[OF start rows, of pds labels]])
      (auto split: exception_or_result_splits)
  then obtain st where tab: "holds_rows m labels pds ?f ?n t" and st: "set_up st" "state_rel cf m (put_plat ps t) st"
    using t(2) ps(1) by blast
  let ?st = "equip T v st"
  have cnt: "pd_cnt t m = pds" "obj_cnt t m = n" and n32: "?n \<le> 32" using tab unfolding holds_rows_def by simp_all
  have up: "set_up ?st" and rel: "state_rel cf m (put_plat ps t) ?st"
    using set_up_equip[OF st(1)] state_rel_equip[OF st(2,1)] by blast+
  note op = base_state_rel_op[OF state_rel_base[OF rel]]
  note boot = c_boot_objects[OF cf n32, where labels = labels and f = ?f and T = T]
  have small: "(of_nat i :: 32 word) < n" "(of_nat i :: 32 word) < 32" if "i < ?n" for i
  proof -
    have "unat (of_nat i :: 32 word) = i" using that n32 by (simp add: unat_of_nat_eq)
    then show "(of_nat i :: 32 word) < n" "(of_nat i :: 32 word) < 32" using that n32 by (simp_all add: word_less_nat_alt)
  qed
  have dom: "dom (m_objects ?st) = (\<lambda>i. c_obj_name cf (of_nat i)) ` {..<?n}"
  proof -
    have "{ob. ob < n} = of_nat ` {..<?n}"
    proof (intro equalityI subsetI)
      fix ob :: "32 word" assume "ob \<in> {ob. ob < n}"
      then have "ob = of_nat (unat ob)" "unat ob < ?n" by (simp_all add: word_less_nat_alt)
      then show "ob \<in> of_nat ` {..<?n}" by blast
    qed (use small in auto)
    then show ?thesis using op_state_relD(10)[OF op] cnt(2) by (simp add: image_image)
  qed
  have obj: "\<exists>ao. m_objects ?st (c_obj_name cf (of_nat i)) = Some ao \<and> o_badges ao = {} \<and>
      same_view (described cf labels T v i (?f i)) ao" if i: "i < ?n" for i
  proof -
    let ?x = "of_nat i :: 32 word" and ?r = "?f i"
    let ?oc = "get_c_obj t m ?x"
    obtain ao where ao: "m_objects st (c_obj_name cf ?x) = Some ao" "obj_rel cf ps pds ?x ?oc ao"
      by (rule op_state_rel_obj[OF base_state_rel_op[OF state_rel_base[OF st(2)]], of ?x]) (use small(1)[OF i] cnt in simp_all)
    have row: "holds_row labels ?r ?oc" and unused: "badge_used_C ?oc.[b] = 0" if "b < 256" for b
      using tab i small(2)[OF i] that unfolding holds_rows_def by blast+
    have "o_badges ao = {}"
    proof (rule ccontr)
      assume "o_badges ao \<noteq> {}"
      then obtain b where b: "b \<in> o_badges ao" by blast
      have "o_badges ao \<subseteq> {1..255}" using ao(2) unfolding obj_rel_def by (elim conjE)
      then have "1 \<le> b \<and> b \<le> 255" using b by auto
      moreover have "\<forall>b. 1 \<le> b \<and> b \<le> 255 \<longrightarrow> (b \<in> o_badges ao \<longleftrightarrow> badge_used_C ?oc.[b] \<noteq> 0)"
        using ao(2) unfolding obj_rel_def by (elim conjE)
      ultimately have "badge_used_C ?oc.[b] \<noteq> 0" "b < 256" using b by simp_all
      then show False using unused by blast
    qed
    moreover have "same_view (described cf labels T v i ?r) (ao\<lparr>o_response := v_response v (c_obj_name cf ?x),
        o_answer := t_answer T (c_obj_name cf ?x), o_sink := t_sink T (c_obj_name cf ?x), o_filter := t_filter T (c_obj_name cf ?x)\<rparr>)"
      using ao(2) row[of 0] ps(3)[OF i]
      by (simp add: same_view_def described_def Let_def obj_rel_def holds_row_def to_clearance_def)
    ultimately show ?thesis using ao(1) by simp
  qed
  have views: "rel_option same_view (m_objects (?b v) x) (m_objects ?st x)" for x
  proof (rule same_views[OF boot(2) dom])
    fix i assume "i \<in> {..<?n}"
    then have i: "i < ?n" by simp
    show "\<exists>a b. m_objects (?b v) (c_obj_name cf (of_nat i)) = Some a \<and> m_objects ?st (c_obj_name cf (of_nat i)) = Some b \<and> same_view a b"
      using boot(3)[OF i, of v] obj[OF i] same_view_mapped by blast
  qed
  have "unused_badges ?st"
    unfolding unused_badges_def
  proof (intro allI impI)
    fix x ob assume ob: "m_objects ?st x = Some ob"
    then obtain i where "i < ?n" "x = c_obj_name cf (of_nat i)" using dom by blast
    then show "o_badges ob = {}" using obj ob by fastforce
  qed
  note link = set_up_linked[OF up this]
  note blink = booted_linked[OF boot(1)[of v] c_boot_badges[OF cf n32, of labels ?f T v]]
  have "see ?st (\<lambda>_. []) = see (?b v) (\<lambda>_. [])"
    unfolding link(2) blink(2) using same_view_fields[OF views] by simp
  moreover have "cfg ?st = c_config cf labels ?f ?n T"
    using same_view_cfg[OF views] c_config_any[OF cf n32] by simp
  moreover have "cfg (?b v) = c_config cf labels ?f ?n T" by (rule c_config_any[OF cf n32])
  moreover have "y_taint (see (?b v) (\<lambda>_. [])) monitor_pd = {}" "y_recv (see (?b v) (\<lambda>_. [])) = (\<lambda>_. [])"
    unfolding blink(2) by (simp_all add: yboot_def)
  moreover have "obj_field (?b v) '''' o_response x = (if \<exists>i < ?n. x = c_obj_name cf (of_nat i) then v_response v x else '''')" for x
  proof (cases "\<exists>i < ?n. x = c_obj_name cf (of_nat i)")
    case True
    then obtain i where i: "i < ?n" "x = c_obj_name cf (of_nat i)" by blast
    show ?thesis using boot(3)[OF i(1), of v] i by (auto simp: obj_field_def described_def Let_def)
  next
    case False
    then have "m_objects (?b v) x = None" using boot(2)[of v] by blast
    then show ?thesis unfolding if_not_P[OF False] by (simp add: obj_field_def)
  qed
  then have "y_resp (see (?b v) (\<lambda>_. [])) = c_resp c" unfolding blink(2) c by (simp add: yboot_def fun_eq_iff)
  moreover have "Agentic_Authority.plain (c_config cf labels ?f ?n T) (see (?b v) (\<lambda>_. []))" unfolding blink(2) by (rule plain_boot)
  ultimately show ?thesis unfolding c_rel_def c using blink(1) link(1) rel ps(2) cnt by auto
qed

lemma set_up_progress: "always_progress (agentic_set_up' m pds rows n labels)"
proof -
  have [progress]: "always_progress (agentic_init' a)" "always_progress (agentic_add_pd' a)"
    "always_progress (agentic_add_object' a b c d e)" "always_progress (agentic_set_badges' a x y z)" for a b c d e x y z
    unfolding agentic_init'_def agentic_add_pd'_def agentic_add_object'_def agentic_set_badges'_def by progress
  have [progress]: "always_progress (add_described' a b c d)" for a b c d
    unfolding add_described'_def by progress
  show ?thesis unfolding agentic_set_up'_def by progress
qed

text \<open>The monitor can start with any secret data, if it accepts the table.\<close>

lemma c_starts_works:
  assumes start: "zeroed cf m s" and rows: "rows_ok s rows n"
    and acc: "all_accepted m (table_calls labels pds (row s rows) n) (c_init m s)"
  shows "\<exists>c. c_starts cf m pds rows n labels s v c \<and> plat_ok (c_plat c)"
proof -
  have mv: "mon_valid s m" using start unfolding zeroed_def by blast
  note run = agentic_set_up'_does[OF mv rows, of pds labels]
  obtain r t where t: "can_end (agentic_set_up' m pds rows n labels) s r t"
    using can_end_some[OF run set_up_progress] by blast
  have "r \<noteq> 0" by (rule can_endD[OF _ t], rule runs_to_weaken[OF run]) (use acc in \<open>auto simp: Let_def split: exception_or_result_splits\<close>)
  moreover define ps where "ps = \<lparr>plat_ok = True, plat_can_stop = True, plat_running = \<lambda>_. True,
    plat_contents = \<lambda>x. v_contents v (c_obj_name cf x), plat_queue = \<lambda>_. [], plat_inflight = \<lambda>_. [],
    plat_access = \<lambda>_ _. 0, plat_caps = \<lambda>_ _. None\<rparr>"
  moreover have "ready_table pds (row s rows) n ps" by (simp add: ready_table_def ps_def)
  ultimately show ?thesis unfolding c_starts_def using t by (intro exI conjI) (assumption | rule refl | simp)+
qed

theorem c_starts_some:
  assumes "zeroed cf m s" "rows_ok s rows n" "all_accepted m (table_calls labels pds (row s rows) n) (c_init m s)"
  shows "\<exists>c. c_starts cf m pds rows n labels s v c"
  using c_starts_works[OF assms] by blast

section \<open>The assumptions can be met\<close>

text \<open>
  The table of @{thm [source] set_up_witness}. With it the model's configuration is one that the
  confidentiality theorems allow, and some state satisfies @{const c_rel}.
\<close>

lemma c_table_tight: "tight_config (c_config w_cfg 1 (row t_state t_rows) 2 T)"
proof -
  let ?z = "\<lparr>v_contents = \<lambda>_. '''', v_response = \<lambda>_. ''''\<rparr>"
  let ?b = "c_boot w_cfg 1 (row t_state t_rows) 2 T ?z"
  have at: "m_objects ?b x = None \<or> (\<exists>ob. m_objects ?b x = Some ob \<and>
      (o_kind ob = Sanitiser \<and> o_clearance ob = None \<or> o_kind ob = Buffer))" for x
  proof (cases "x \<in> dom (m_objects ?b)")
    case True
    then obtain i :: nat where i: "i < 2" "x = c_obj_name w_cfg (of_nat i)"
      using c_boot_objects(2)[OF w_cfg_ok, of 2] by auto
    obtain M where "m_objects ?b x = Some (described w_cfg 1 T ?z i (row t_state t_rows i)\<lparr>o_mapped := M\<rparr>)"
      using c_boot_objects(3)[OF w_cfg_ok _ i(1), of 1 "row t_state t_rows" T ?z] unfolding i(2) by auto
    moreover have "i = 0 \<or> i = 1" using i(1) by auto
    ultimately show ?thesis using t_table(3,4) by (auto simp: described_def Let_def to_clearance_def)
  qed auto
  have clear: "g_kind (cfg ?b) x \<noteq> Some Tool \<and> (g_kind (cfg ?b) x = Some Sanitiser \<longrightarrow> g_clear (cfg ?b) x = None) \<and>
      (g_kind (cfg ?b) x \<noteq> Some Sanitiser \<longrightarrow> (\<exists>C. g_clear (cfg ?b) x = Some C \<and> C \<subseteq> g_label (cfg ?b) x))" for x
    using at[of x] by (auto simp: cfg_def obj_field_def eff_clearance_def split: option.split)
  show ?thesis
    unfolding tight_config_def open_sanitisers_def covering_buffers_def c_config_def using clear by blast
qed

theorem c_starts_witness:
  "\<exists>cf m s rows. zeroed cf m s \<and> rows_ok s rows 2 \<and> (\<forall>T. tight_config (c_config cf 1 (row s rows) 2 T)) \<and>
    (\<forall>v T. \<exists>c. c_starts cf m 2 rows 2 1 s v c \<and>
      c_rel (c_config cf 1 (row s rows) 2 T) cf m 2 2 c (c_boot cf 1 (row s rows) 2 T v, \<lambda>_. []))"
proof -
  have two: "unat (2 :: 32 word) = 2" by simp
  have "\<exists>c. c_starts w_cfg w_mon 2 t_rows 2 1 t_state v c \<and>
      c_rel (c_config w_cfg 1 (row t_state t_rows) 2 T) w_cfg w_mon 2 2 c (c_boot w_cfg 1 (row t_state t_rows) 2 T v, \<lambda>_. [])" for v T
    using c_starts_some[OF t_table(1,2,6), of v] c_starts_rel[OF t_table(1,2), of 2 1 v _ T] unfolding two by blast
  then show ?thesis using t_table(1,2) c_table_tight by blast
qed

end
