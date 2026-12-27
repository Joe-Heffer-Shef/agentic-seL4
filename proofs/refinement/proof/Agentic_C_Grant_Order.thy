(*
 * Facts about the abstract state alone: leaving servers once before a capability to memory is issued,
 * and again when the taint of its holder rises, ends in the state that the model reaches in one go.
 *)

theory Agentic_C_Grant_Order
  imports Agentic_C_Evict
begin

section \<open>Leaving servers early or late\<close>

text \<open>
  The C code cuts evicted domains off from the buffer's server before it issues the new capability.
  The model does it at the end, together with what the taint of the holder cuts off. The two orders
  give the same state.
\<close>

lemma cut_caps_cut_set:
  assumes X: "X \<subseteq> holds s pd" and H: "H \<inter> holds s pd = {}"
  shows "cut_caps pd X (cut_set H s) = cut_set H (cut_caps pd X s)"
proof (rule monitor_state_eqI)
  have keep: "m_caps (cut_set H s) cid = m_caps s cid" if "cid \<in> holds s pd" for cid
    using H that by (cases "m_caps s cid") auto
  have mine: "m_caps (cut_set H s) cid = Some c \<and> c_holder c = pd \<longleftrightarrow> m_caps s cid = Some c \<and> c_holder c = pd" for cid c
  proof (cases "cid \<in> H")
    case True
    then have "c_holder d \<noteq> pd" if "m_caps s cid = Some d" for d using H that unfolding holds_def by blast
    then show ?thesis by (cases "m_caps s cid") auto
  next
    case False
    then show ?thesis by (cases "m_caps s cid") simp_all
  qed
  have a: "cuts_write X (cut_set H s) y = cuts_write X s y" "cut_badges X (cut_set H s) y r = cut_badges X s y r" for y r
  proof -
    have k: "m_caps (cut_set H s) cid = m_caps s cid" if "cid \<in> X" for cid by (rule keep[OF subsetD[OF X that]])
    show "cuts_write X (cut_set H s) y = cuts_write X s y"
      unfolding cuts_write_def by (rule bex_cong[OF refl]) (simp only: k)
    show "cut_badges X (cut_set H s) y r = cut_badges X s y r"
      unfolding cut_badges_def by (rule Collect_cong, rule bex_cong[OF refl]) (simp only: k)
  qed
  have b: "rw_left pd X (cut_set H s) y = rw_left pd X s y" for y
    unfolding rw_left_def using mine by metis
  have c: "taint_of (cut_set H s) = taint_of s" by (rule taint_of_cong) simp
  have hits: "cut_hits H (cut_caps pd X s) y r b = cut_hits H s y r b" for y r b
  proof -
    have "m_caps (cut_caps pd X s) cid = m_caps s cid" if "cid \<in> H" for cid
      using that X H unfolding cut_caps_cap by auto
    then show ?thesis unfolding cut_hits_def by metis
  qed
  fix y show "m_objects (cut_caps pd X (cut_set H s)) y = m_objects (cut_set H (cut_caps pd X s)) y"
  proof (cases "m_objects s y")
    case (Some ob)
    have swap: "filter P (filter Q xs) = filter Q (filter P xs)" for P Q and xs :: "(nat \<times> pd_id \<times> string) list"
      by (induction xs) simp_all
    note defs = cut_caps_object cut_set_object Some option.map(2) hits option.inject cut_obj_def a b c
    show ?thesis
    proof (cases "o_kind ob = Buffer")
      case True
      have srv: "server_set (z\<lparr>o_queue := q, o_inflight := i\<rparr>) = server_set z" for z q i by (simp add: server_set_def)
      define w where "w = (cuts_write X s y \<and> \<not> rw_left pd X s y)"
      show ?thesis
      proof (cases w)
        case w: True
        show ?thesis unfolding defs w_def[symmetric] srv
          by (rule obj_state.equality) (simp_all add: w True)
      qed (simp add: defs w_def[symmetric] True)
    next
      case False
      then show ?thesis unfolding defs by (cases "o_kind ob = Store") (simp_all add: case_prod_unfold conj_commute)
    qed
  qed (simp add: cut_caps_object cut_set_object)
next
  fix cid show "m_caps (cut_caps pd X (cut_set H s)) cid = m_caps (cut_set H (cut_caps pd X s)) cid"
    using X H unfolding cut_caps_cap cut_set_fields by (cases "m_caps s cid"; cases "cid \<in> X"; cases "cid \<in> H") auto
qed simp_all

lemma ruled_out_cut_set:
  assumes H: "H \<inter> holds s pd = {}"
  shows "ruled_out pd l (cut_set H s) = ruled_out pd l s"
proof (rule set_eqI)
  fix cid
  have adm: "admits (ob\<lparr>o_queue := a, o_inflight := b\<rparr>) = admits ob" for ob a b
    by (simp add: admits_def eff_clearance_def fun_eq_iff cong: option.case_cong)
  have obj: "(\<exists>ob. m_objects (cut_set H s) y = Some ob \<and> \<not> admits ob l) \<longleftrightarrow> (\<exists>ob. m_objects s y = Some ob \<and> \<not> admits ob l)" for y
    unfolding cut_set_object by (cases "m_objects s y") (simp_all add: adm)
  show "cid \<in> ruled_out pd l (cut_set H s) \<longleftrightarrow> cid \<in> ruled_out pd l s"
  proof (cases "m_caps s cid")
    case (Some c)
    show ?thesis
    proof (cases "cid \<in> H")
      case True
      then have "c_holder c \<noteq> pd" using H Some unfolding holds_def by blast
      then show ?thesis using Some True unfolding ruled_out_def by simp
    next
      case False
      then have "m_caps (cut_set H s) cid = Some c" using Some by simp
      then show ?thesis unfolding ruled_out_def mem_Collect_eq Some using obj[of "c_obj c"] by auto
    qed
  qed (simp add: ruled_out_def)
qed

lemma raise_cut_set: "raise pd l (cut_set H s) = cut_set H (raise pd l s)"
proof (rule monitor_state_eqI)
  have hits: "cut_hits H (raise pd l s) = cut_hits H s" by (intro ext) (simp add: cut_hits_def)
  fix y show "m_objects (raise pd l (cut_set H s)) y = m_objects (cut_set H (raise pd l s)) y"
    unfolding raise_same cut_set_object hits ..
qed (simp_all add: raise_def)

lemma do_taint_cut_set:
  assumes s: "cut_inv s" "inv_flow_admissible s" and t: "cut_inv (cut_set H s)" "inv_flow_admissible (cut_set H s)"
    and p: "m_pds s pd = Some p" "pd \<noteq> monitor_pd" and H: "H \<inter> holds s pd = {}"
  shows "do_taint pd l (cut_set H s) = cut_set H (do_taint pd l s)"
proof -
  have p': "m_pds (cut_set H s) pd = Some p" using p(1) by simp
  have h: "holds (raise pd l s) pd = holds s pd" by (simp add: holds_def)
  show ?thesis
    unfolding do_taint_cut_caps[OF s p] do_taint_cut_caps[OF t p' p(2)] ruled_out_cut_set[OF H] raise_cut_set
    by (rule cut_caps_cut_set) (use H h ruled_out_holds in simp_all)
qed

section \<open>Kinds and servers of objects\<close>

definition sort :: "monitor_state \<Rightarrow> obj_id \<Rightarrow> (obj_kind \<times> pd_id option) option" where
  "sort s y = map_option (\<lambda>ob. (o_kind ob, o_server ob)) (m_objects s y)"

lemma sort_cut_set [simp]: "sort (cut_set H s) y = sort s y"
  unfolding sort_def cut_set_object by (cases "m_objects s y") simp_all

lemma sort_cut_caps [simp]: "sort (cut_caps pd X s) y = sort s y"
  unfolding sort_def cut_caps_object by (cases "m_objects s y") simp_all

lemma sort_raise [simp]: "sort (raise pd l s) y = sort s y"
  by (simp add: sort_def)

lemma lost_buffer_sort:
  assumes b: "bounded s"
  shows "lost_buffer s t q srv \<longleftrightarrow> q \<noteq> monitor_pd \<and> q \<noteq> srv \<and>
    (\<exists>y. sort s y = Some (Buffer, Some srv) \<and> has_rw_cap s q y \<and> \<not> has_rw_cap t q y)"
proof -
  have srt: "(case m_objects s y of None \<Rightarrow> False | Some obj \<Rightarrow> o_kind obj = Buffer \<and> o_server obj = Some srv) \<longleftrightarrow>
      sort s y = Some (Buffer, Some srv)" for y
    by (cases "m_objects s y") (simp_all add: sort_def)
  show ?thesis
    unfolding lost_buffer_def set_live_caps[OF b] Bex_def srt has_rw_cap_iff[OF b] by blast
qed

lemma cut_off_sort:
  "cut_off s t c \<longleftrightarrow> (\<exists>k srv. sort t (c_obj c) = Some (k, Some srv) \<and> k \<notin> {Buffer, Store} \<and>
    lost_buffer s t (c_holder c) srv)"
  unfolding cut_offD sort_def by (cases "m_objects t (c_obj c)") auto

text \<open>A cut at tool servers takes away nobody's access to a buffer.\<close>

lemma has_rw_cut_set:
  assumes b: "bounded s" and H: "\<And>cid c. cid \<in> H \<Longrightarrow> m_caps s cid = Some c \<Longrightarrow> c_obj c \<noteq> y"
  shows "has_rw_cap (cut_set H s) q y \<longleftrightarrow> has_rw_cap s q y"
proof -
  have b': "bounded (cut_set H s)" using b unfolding bounded_def by auto
  have "m_caps (cut_set H s) cid = Some c \<and> c_obj c = y \<longleftrightarrow> m_caps s cid = Some c \<and> c_obj c = y" for cid c
    using H[of cid] by (cases "m_caps s cid"; cases "cid \<in> H") auto
  then show ?thesis unfolding has_rw_cap_iff[OF b] has_rw_cap_iff[OF b'] by metis
qed

section \<open>The state after a capability to memory is issued\<close>

lemma issue_fields:
  assumes "m_objects s x = Some ob" "m_pds s h = Some p"
  shows "m_caps (issue h x rs b orig s) = (m_caps s)(m_next_id s \<mapsto>
      \<lparr>c_id = m_next_id s, c_slot = Suc (p_slots p), c_holder = h, c_obj = x, c_rights = rs, c_issued = rs,
        c_badge = b, c_parent = Some orig\<rparr>)"
    and "m_next_id (issue h x rs b orig s) = Suc (m_next_id s)"
    and "m_originals (issue h x rs b orig s) = m_originals s"
    and "m_pds (issue h x rs b orig s) = (m_pds s)(h \<mapsto> p\<lparr>p_slots := Suc (p_slots p)\<rparr>)"
    and "m_objects (issue h x rs b orig s) = (m_objects s)(x \<mapsto> ob\<lparr>o_mapped :=
      (if (Read \<in> rs \<or> Write \<in> rs) \<and> o_kind ob = Buffer then insert h (o_mapped ob) else o_mapped ob)\<rparr>)"
proof -
  let ?c = "\<lparr>c_id = m_next_id s, c_slot = Suc (p_slots p), c_holder = h, c_obj = x, c_rights = rs, c_issued = rs,
        c_badge = b, c_parent = Some orig\<rparr>"
  let ?t = "s\<lparr>m_caps := (m_caps s)(m_next_id s \<mapsto> ?c), m_next_id := Suc (m_next_id s),
      m_pds := (m_pds s)(h \<mapsto> p\<lparr>p_slots := Suc (p_slots p)\<rparr>)\<rparr>"
  have t: "snd (new_cap h x rs b orig s) = ?t"
    using assms(2) by (simp add: new_cap_def use_slot_def next_slot_def Let_def)
  have i: "issue h x rs b orig s = (if (Read \<in> rs \<or> Write \<in> rs) \<and> o_kind ob = Buffer
      then ?t\<lparr>m_objects := (m_objects s)(x \<mapsto> ob\<lparr>o_mapped := insert h (o_mapped ob)\<rparr>)\<rparr> else ?t)"
    unfolding issue_def t map_buffer_if_rw_def using assms(1) by simp
  show "m_caps (issue h x rs b orig s) = (m_caps s)(m_next_id s \<mapsto> ?c)"
    "m_next_id (issue h x rs b orig s) = Suc (m_next_id s)" "m_originals (issue h x rs b orig s) = m_originals s"
    "m_pds (issue h x rs b orig s) = (m_pds s)(h \<mapsto> p\<lparr>p_slots := Suc (p_slots p)\<rparr>)"
    unfolding i by simp_all
  show "m_objects (issue h x rs b orig s) = (m_objects s)(x \<mapsto> ob\<lparr>o_mapped :=
      (if (Read \<in> rs \<or> Write \<in> rs) \<and> o_kind ob = Buffer then insert h (o_mapped ob) else o_mapped ob)\<rparr>)"
    unfolding i using assms(1) same_fields(2)[of ob] fun_upd_triv[of "m_objects s" x]
    by (cases "(Read \<in> rs \<or> Write \<in> rs) \<and> o_kind ob = Buffer") (simp_all only: if_True if_False simp_thms, simp_all)
qed

lemma issue_cut_set:
  assumes named: "caps_named s" and ob: "m_objects s x = Some ob" and p: "m_pds s h = Some p"
    and H: "H \<subseteq> dom (m_caps s)"
  shows "issue h x rs b orig (cut_set H s) = cut_set H (issue h x rs b orig s)"
proof -
  have old: "cid \<noteq> m_next_id s" if "cid \<in> H" for cid
    using that H caps_namedD(2)[OF named] unfolding bounded_def by blast
  let ?q = "\<lambda>r. filter (\<lambda>p. \<not> cut_hits H s x r (fst p))"
  have ob': "m_objects (cut_set H s) x = Some (ob\<lparr>o_queue := ?q Write (o_queue ob), o_inflight := ?q Call (o_inflight ob)\<rparr>)"
    unfolding cut_set_object ob by simp
  have p': "m_pds (cut_set H s) h = Some p" using p by simp
  note A = issue_fields[OF ob p] and B = issue_fields[OF ob' p']
  have hits: "cut_hits H (issue h x rs b orig s) y r b' = cut_hits H s y r b'" for y r b'
    unfolding cut_hits_def A using old by (metis fun_upd_other)
  show ?thesis
  proof (rule monitor_state_eqI)
    fix y show "m_objects (issue h x rs b orig (cut_set H s)) y = m_objects (cut_set H (issue h x rs b orig s)) y"
      unfolding B cut_set_object hits A using ob by (cases "m_objects s y") simp_all
  next
    fix cid show "m_caps (issue h x rs b orig (cut_set H s)) cid = m_caps (cut_set H (issue h x rs b orig s)) cid"
      unfolding B cut_set_fields A using old by auto
  qed (simp_all add: A B)
qed

section \<open>One change of client for the whole request\<close>

lemma issue_queue:
  assumes named: "caps_named s" and x: "m_objects s x = Some ox" and h: "m_pds s h = Some p" and queue: "queue_has_write s"
  shows "queue_has_write (issue h x rs None orig s)"
proof -
  let ?N = "issue h x rs None orig s"
  note b = caps_namedD(2)[OF named]
  note f = issue_fields[OF x h, of rs None orig]
  have kept: "m_caps ?N cid = Some c" if "m_caps s cid = Some c" for cid c using that b unfolding f bounded_def by auto
  have bN: "bounded ?N" using b unfolding bounded_def f by (auto simp: less_Suc_eq)
  have right: "has_badge_right ?N y b' r" if "has_badge_right s y b' r" for y b' r
    using that kept unfolding has_badge_right_iff[OF b] has_badge_right_iff[OF bN] by blast
  have "\<exists>ob'. m_objects s y = Some ob' \<and> o_queue ob' = o_queue ob''" if "m_objects ?N y = Some ob''" for y ob''
    using that x unfolding f by (cases "y = x") auto
  then show ?thesis using queue right unfolding queue_has_write_def by metis
qed

text \<open>
  \<open>s1\<close> is the model's state after its change of client, and \<open>E\<close> are the domains that lost the object.
  When a grant changes no client, \<open>s1\<close> is the state before the request and \<open>E\<close> is empty.
\<close>

locale given =
  fixes st s1 :: monitor_state and x :: obj_id and ob :: obj_state and E :: "pd_id set"
    and h :: pd_id and p :: pd_state and rs :: "right set" and orig :: cap_id
  assumes named: "caps_named st" "badge_owner st"
    and ob: "m_objects st x = Some ob" "o_kind ob \<in> {Buffer, Store}"
    and p: "m_pds st h = Some p" "h \<noteq> monitor_pd" and orig: "m_originals st x = Some orig"
    and E: "h \<notin> E" "monitor_pd \<notin> E"
    and s1: "s1 = wiped x (take_from E x st) \<or> s1 = st \<and> E = {}"
    and inv: "cut_inv st"
    and core: "core_inv (issue h x rs None orig s1)" "core_inv (leave_servers st s1)"
      "cut_inv (issue h x rs None orig (leave_servers st s1))"
      "inv_flow_admissible (issue h x rs None orig (leave_servers st s1))"
begin

abbreviation "N \<equiv> issue h x rs None orig s1"
abbreviation "H \<equiv> {cid. \<exists>c. m_caps s1 cid = Some c \<and> cut_off st s1 c}"

lemma s1_same: "m_pds s1 = m_pds st" "m_originals s1 = m_originals st" "m_next_id s1 = m_next_id st"
  "m_caps s1 = m_caps (take_from E x st)"
  using s1 by auto

lemma s1_names: "caps_named s1" "badge_owner s1"
  using names_cong[of s1 "take_from E x st"] take_from_names(1)[OF named(1)] take_from_names(2)[OF named(2)] s1_same
  by simp_all

lemma s1_object: "\<exists>ob1. m_objects s1 x = Some ob1 \<and> o_kind ob1 = o_kind ob"
  using s1 ob(1) by auto

lemma sort_s1: "sort s1 y = sort st y"
  using s1 by (cases "m_objects st y") (auto simp: sort_def)

lemma s1_queue: "queue_has_write s1"
proof -
  have plain: "c_badge c = None" if "m_caps st cid = Some c" "c_obj c = x" "c_holder c \<in> E" for cid c
    using cut_invD(3)[OF inv, unfolded no_memory_badges_def, rule_format, of cid c ob] that ob E(2)
    by (cases "c_holder c = monitor_pd") auto
  have "queue_has_write (wiped x (take_from E x st))"
    by (rule wiped_queue[OF take_from_queue[OF caps_namedD(2)[OF named(1)] cut_invD(4)[OF inv] plain]])
  then show ?thesis using s1 cut_invD(4)[OF inv] by auto
qed

lemma N_fields:
  "m_caps N = (m_caps s1)(m_next_id st \<mapsto> \<lparr>c_id = m_next_id st, c_slot = Suc (p_slots p), c_holder = h, c_obj = x,
      c_rights = rs, c_issued = rs, c_badge = None, c_parent = Some orig\<rparr>)"
  "m_next_id N = Suc (m_next_id st)" "m_originals N = m_originals st"
  "m_pds N = (m_pds st)(h \<mapsto> p\<lparr>p_slots := Suc (p_slots p)\<rparr>)"
proof -
  obtain ob1 where ob1: "m_objects s1 x = Some ob1" using s1_object by blast
  have p1: "m_pds s1 h = Some p" using p(1) s1_same(1) by simp
  note f = issue_fields(1-4)[OF ob1 p1, of rs None orig, unfolded s1_same(1-3)]
  show "m_caps N = (m_caps s1)(m_next_id st \<mapsto> \<lparr>c_id = m_next_id st, c_slot = Suc (p_slots p), c_holder = h, c_obj = x,
      c_rights = rs, c_issued = rs, c_badge = None, c_parent = Some orig\<rparr>)"
    "m_next_id N = Suc (m_next_id st)" "m_originals N = m_originals st"
    "m_pds N = (m_pds st)(h \<mapsto> p\<lparr>p_slots := Suc (p_slots p)\<rparr>)" by (fact f)+
qed

lemma sort_N: "sort N y = sort st y"
proof -
  obtain ob1 where ob1: "m_objects s1 x = Some ob1" using s1_object by blast
  have p1: "m_pds s1 h = Some p" using p(1) s1_same(1) by simp
  have "sort N y = sort s1 y" unfolding sort_def issue_fields(5)[OF ob1 p1] using ob1 by simp
  then show ?thesis unfolding sort_s1 .
qed

lemma N_capD:
  assumes "m_caps N cid = Some c"
  shows "cid = m_next_id st \<and> c_obj c = x \<and> c_holder c = h \<and> c_badge c = None \<and> c_parent c = Some orig \<and> c_rights c = rs \<or>
    m_caps s1 cid = Some c"
  using assms unfolding N_fields by (auto split: if_splits)

lemma s1_cap_kept: "m_caps s1 cid = Some c \<Longrightarrow> m_caps N cid = Some c"
  using caps_namedD(2)[OF s1_names(1)] unfolding N_fields bounded_def s1_same(3) by auto

lemma N_bounded: "bounded N"
  using caps_namedD(2)[OF s1_names(1)] unfolding bounded_def N_fields s1_same(3) by (auto simp: less_Suc_eq)

lemma N_inv: "cut_inv N"
proof -
  have old: "\<exists>c0. m_caps st cid = Some c0 \<and> names_eq c0 c" if "m_caps s1 cid = Some c" for cid c
    using take_from_capD that s1_same(4) by metis
  have copies: "no_copies N"
    unfolding no_copies_def
  proof (intro allI impI, elim conjE)
    fix cid c assume c: "m_caps N cid = Some c" "c_holder c \<noteq> monitor_pd"
    show "c_parent c = m_originals N (c_obj c)"
    proof (cases "m_caps s1 cid = Some c")
      case True
      then obtain c0 where c0: "m_caps st cid = Some c0" "names_eq c0 c" using old by blast
      have "c_parent c0 = m_originals st (c_obj c0)"
        using cut_invD(2)[OF inv] c0 c(2) names_eqD(3)[OF c0(2)] unfolding no_copies_def by metis
      then show ?thesis unfolding N_fields using names_eqD(4,6)[OF c0(2)] by simp
    next
      case False
      then show ?thesis using N_capD[OF c(1)] orig unfolding N_fields by auto
    qed
  qed
  have memory: "no_memory_badges N"
    unfolding no_memory_badges_def
  proof (intro allI impI, elim conjE)
    fix cid c o1 assume c: "m_caps N cid = Some c" "c_holder c \<noteq> monitor_pd"
      and o1: "m_objects N (c_obj c) = Some o1" "o_kind o1 \<in> {Buffer, Store}"
    show "c_badge c = None"
    proof (cases "m_caps s1 cid = Some c")
      case True
      then obtain c0 where c0: "m_caps st cid = Some c0" "names_eq c0 c" using old by blast
      have "sort st (c_obj c0) = Some (o_kind o1, o_server o1)"
        using o1(1) sort_N[of "c_obj c"] names_eqD(4)[OF c0(2)] unfolding sort_def by simp
      then obtain o0 where "m_objects st (c_obj c0) = Some o0" "o_kind o0 = o_kind o1" unfolding sort_def by auto
      then have "c_badge c0 = None"
        using cut_invD(3)[OF inv, unfolded no_memory_badges_def, rule_format, of cid c0 o0] c0 o1(2) c(2) names_eqD(3)[OF c0(2)]
        by simp
      then show ?thesis using names_eqD(5)[OF c0(2)] by simp
    next
      case False
      then show ?thesis using N_capD[OF c(1)] by blast
    qed
  qed
  have "queue_has_write N"
  proof -
    obtain ob1 where ob1: "m_objects s1 x = Some ob1" using s1_object by blast
    have p1: "m_pds s1 h = Some p" using p(1) s1_same(1) by simp
    show ?thesis by (rule issue_queue[OF s1_names(1) ob1 p1 s1_queue])
  qed
  then show ?thesis using copies memory core(1) unfolding cut_inv_def core_inv_def by blast
qed

lemma H_cut: "leave_servers st s1 = cut_set H s1"
  by (rule leave_servers_cut_set[OF s1_names])

lemma H_cap:
  assumes "cid \<in> H" "m_caps N cid = Some c"
  shows "m_caps s1 cid = Some c" "c_holder c \<noteq> h" "sort st (c_obj c) = Some (k, sv) \<Longrightarrow> k \<notin> {Buffer, Store}"
proof -
  obtain c1 where c1: "m_caps s1 cid = Some c1" "cut_off st s1 c1" using assms(1) by blast
  then have eq: "c1 = c" using s1_cap_kept[OF c1(1)] assms(2) by simp
  show "m_caps s1 cid = Some c" using c1(1) eq by simp
  obtain k' srv where k: "sort s1 (c_obj c) = Some (k', Some srv)" "k' \<notin> {Buffer, Store}" "lost_buffer st s1 (c_holder c) srv"
    using c1(2) unfolding cut_off_sort eq by blast
  show "k \<notin> {Buffer, Store}" if "sort st (c_obj c) = Some (k, sv)" using that k(1,2) sort_s1 by simp
  obtain y where y: "has_rw_cap st (c_holder c) y" "\<not> has_rw_cap s1 (c_holder c) y"
    using k(3) unfolding lost_buffer_sort[OF caps_namedD(2)[OF named(1)]] by blast
  have "has_rw_cap s1 = has_rw_cap (take_from E x st)" by (rule has_rw_cong) (simp_all add: s1_same)
  then have "c_holder c \<in> E" using y take_from_rw[OF caps_namedD(2)[OF named(1)]] by simp
  then show "c_holder c \<noteq> h" using E(1) by blast
qed

lemma H_holds: "H \<inter> holds N h = {}"
  using H_cap(2) unfolding holds_def by blast

lemma second: "issue h x rs None orig (leave_servers st s1) = cut_set H N"
proof -
  obtain ob1 where ob1: "m_objects s1 x = Some ob1" using s1_object by blast
  have p1: "m_pds s1 h = Some p" using p(1) s1_same(1) by simp
  show ?thesis unfolding H_cut by (rule issue_cut_set[OF s1_names(1) ob1 p1]) blast
qed

abbreviation "M l \<equiv> (if Read \<in> rs then do_taint h l N else N)"

lemma N_pd: "m_pds N h = Some (p\<lparr>p_slots := Suc (p_slots p)\<rparr>)" unfolding N_fields by simp

lemma M_second: "(if Read \<in> rs then do_taint h l (cut_set H N) else cut_set H N) = cut_set H (M l)"
  using do_taint_cut_set[OF N_inv core_flow[OF core(1)] core(3,4)[unfolded second] N_pd p(2) H_holds] by simp

lemma M_taint:
  assumes "Read \<in> rs"
  obtains X where "M l = cut_caps h X (raise h l N)" "X \<subseteq> holds (raise h l N) h"
proof -
  have "M l = cut_caps h (ruled_out h (p_taint p \<union> l) N) (raise h l N)"
    using do_taint_cut_caps[OF N_inv core_flow[OF core(1)] N_pd p(2), of l] assms by simp
  moreover have "ruled_out h (p_taint p \<union> l) N \<subseteq> holds (raise h l N) h"
    using ruled_out_holds[of h _ N] by (simp add: holds_def)
  ultimately show thesis by (rule that)
qed

lemma M_caps:
  "m_caps (M l) cid = Some c \<Longrightarrow> \<exists>c0. m_caps N cid = Some c0 \<and> names_eq c0 c"
  "m_caps N cid = Some c0 \<Longrightarrow> \<exists>c. m_caps (M l) cid = Some c \<and> names_eq c0 c"
proof -
  have "(m_caps (M l) cid = Some c \<longrightarrow> (\<exists>c0. m_caps N cid = Some c0 \<and> names_eq c0 c)) \<and>
      (m_caps N cid = Some c0 \<longrightarrow> (\<exists>c. m_caps (M l) cid = Some c \<and> names_eq c0 c))" for c c0
  proof (cases "Read \<in> rs")
    case True
    obtain X where X: "M l = cut_caps h X (raise h l N)" by (rule M_taint[OF True])
    show ?thesis unfolding X cut_caps_cap raise_same by (cases "m_caps N cid") (auto simp: names_eq_def)
  next
    case False
    then show ?thesis by (simp add: names_eq_def)
  qed
  then show "m_caps (M l) cid = Some c \<Longrightarrow> \<exists>c0. m_caps N cid = Some c0 \<and> names_eq c0 c"
    "m_caps N cid = Some c0 \<Longrightarrow> \<exists>c. m_caps (M l) cid = Some c \<and> names_eq c0 c" by blast+
qed

lemma sort_M: "sort (M l) y = sort st y"
proof (cases "Read \<in> rs")
  case True
  obtain X where X: "M l = cut_caps h X (raise h l N)" by (rule M_taint[OF True])
  show ?thesis unfolding X sort_cut_caps sort_raise by (rule sort_N)
next
  case False
  then show ?thesis using sort_N by simp
qed

lemma N_names: "caps_named N" "badge_owner N"
proof -
  show "caps_named N"
    unfolding caps_named_def using cap_id[OF cut_invD(5)[OF N_inv]] N_bounded unfolding bounded_def by blast
  show "badge_owner N"
    unfolding badge_owner_def using badge_alone[OF cut_invD(1,2)[OF N_inv]] by blast
qed

lemma M_names: "caps_named (M l)" "badge_owner (M l)"
proof -
  have id: "m_next_id (M l) = m_next_id N"
  proof (cases "Read \<in> rs")
    case True
    obtain X where X: "M l = cut_caps h X (raise h l N)" by (rule M_taint[OF True])
    show ?thesis unfolding X by simp
  qed simp
  note k = names_kept[where st = N and st' = "M l", OF M_caps(1)[of l] id]
  show "caps_named (M l)" "badge_owner (M l)" using k(1)[OF _ N_names(1)] k(2)[OF _ N_names(2)] by blast+
qed

lemma M_rw:
  "has_rw_cap (M l) q y \<Longrightarrow> has_rw_cap N q y"
  "Read \<in> rs \<or> Write \<in> rs \<Longrightarrow> has_rw_cap (M l) h x"
proof -
  have new: "m_caps N (m_next_id st) = Some \<lparr>c_id = m_next_id st, c_slot = Suc (p_slots p), c_holder = h, c_obj = x,
      c_rights = rs, c_issued = rs, c_badge = None, c_parent = Some orig\<rparr>" unfolding N_fields by simp
  have "(has_rw_cap (M l) q y \<longrightarrow> has_rw_cap N q y) \<and> (Read \<in> rs \<or> Write \<in> rs \<longrightarrow> has_rw_cap (M l) h x)"
  proof (cases "Read \<in> rs")
    case True
    obtain X where X: "M l = cut_caps h X (raise h l N)" "X \<subseteq> holds (raise h l N) h" by (rule M_taint[OF True])
    have b: "bounded (raise h l N)" using N_bounded unfolding bounded_def by simp
    note rw = has_rw_cut_caps[OF b X(2), folded X(1)]
    have "has_rw_cap (raise h l N) = has_rw_cap N" by (rule has_rw_cong) simp_all
    moreover have "rw_left h X (raise h l N) y \<Longrightarrow> has_rw_cap N h y"
      unfolding rw_left_def has_rw_cap_iff[OF N_bounded] raise_same by blast
    moreover have "rw_left h X (raise h l N) x"
      unfolding rw_left_def raise_same using new True by fastforce
    ultimately show ?thesis unfolding rw by simp
  next
    case False
    have "has_rw_cap N h x" if "Read \<in> rs \<or> Write \<in> rs" unfolding has_rw_cap_iff[OF N_bounded] using new that by fastforce
    then show ?thesis using False by simp
  qed
  then show "has_rw_cap (M l) q y \<Longrightarrow> has_rw_cap N q y" "Read \<in> rs \<or> Write \<in> rs \<Longrightarrow> has_rw_cap (M l) h x" by blast+
qed

lemma N_rw: "has_rw_cap N q y \<longleftrightarrow> has_rw_cap s1 q y \<or> q = h \<and> y = x \<and> (Read \<in> rs \<or> Write \<in> rs)"
proof -
  have caps: "m_caps N cid = Some c \<longleftrightarrow> m_caps s1 cid = Some c \<or> cid = m_next_id st \<and>
      c = \<lparr>c_id = m_next_id st, c_slot = Suc (p_slots p), c_holder = h, c_obj = x,
        c_rights = rs, c_issued = rs, c_badge = None, c_parent = Some orig\<rparr>" for cid c
    using s1_cap_kept[of cid c] unfolding N_fields by auto
  show ?thesis
    unfolding has_rw_cap_iff[OF N_bounded] has_rw_cap_iff[OF caps_namedD(2)[OF s1_names(1)]] caps
  proof (rule iffI)
    assume "(\<exists>cid c. m_caps s1 cid = Some c \<and> c_holder c = q \<and> c_obj c = y \<and> (Read \<in> c_rights c \<or> Write \<in> c_rights c)) \<or> q = h \<and> y = x \<and> (Read \<in> rs \<or> Write \<in> rs)"
    then consider cid c where "m_caps s1 cid = Some c" "c_holder c = q" "c_obj c = y" "Read \<in> c_rights c \<or> Write \<in> c_rights c"
      | "q = h" "y = x" "Read \<in> rs \<or> Write \<in> rs" by blast
    then show "\<exists>cid c. (m_caps s1 cid = Some c \<or> cid = m_next_id st \<and> c = \<lparr>c_id = m_next_id st, c_slot = Suc (p_slots p),
        c_holder = h, c_obj = x, c_rights = rs, c_issued = rs, c_badge = None, c_parent = Some orig\<rparr>) \<and>
        c_holder c = q \<and> c_obj c = y \<and> (Read \<in> c_rights c \<or> Write \<in> c_rights c)"
    proof cases
      case 1 then show ?thesis by blast
    next
      case 2 then show ?thesis by (intro exI[of _ "m_next_id st"] exI) (rule conjI, rule disjI2, rule conjI, rule refl, rule refl, simp)
    qed
  qed (elim exE conjE disjE, blast+, simp_all)
qed

lemma s1_rw: "has_rw_cap s1 q y \<Longrightarrow> has_rw_cap st q y" "has_rw_cap st h y \<Longrightarrow> has_rw_cap s1 h y"
proof -
  have "has_rw_cap s1 = has_rw_cap (take_from E x st)" by (rule has_rw_cong) (simp_all add: s1_same)
  then show "has_rw_cap s1 q y \<Longrightarrow> has_rw_cap st q y" "has_rw_cap st h y \<Longrightarrow> has_rw_cap s1 h y"
    using take_from_rw[OF caps_namedD(2)[OF named(1)]] E(1) by simp_all
qed

text \<open>What a domain loses over the whole request, it loses either before or after the capability is issued.\<close>

lemma lost_split:
  "lost_buffer st (M l) q srv \<longleftrightarrow> lost_buffer (cut_set H N) (cut_set H (M l)) q srv \<or> lost_buffer st s1 q srv"
proof -
  have bs: "bounded st" "bounded N" "bounded (M l)"
    using caps_namedD(2) named(1) N_bounded M_names(1) by blast+
  have b2: "bounded (cut_set H N)" using N_bounded unfolding bounded_def by auto
  have rwN: "has_rw_cap (cut_set H N) q y \<longleftrightarrow> has_rw_cap N q y" if "sort st y = Some (Buffer, Some srv)" for y
  proof (rule has_rw_cut_set[OF bs(2)])
    show "c_obj c \<noteq> y" if "cid \<in> H" "m_caps N cid = Some c" for cid c
      using H_cap(3)[OF that] \<open>sort st y = Some (Buffer, Some srv)\<close> by blast
  qed
  have rwM: "has_rw_cap (cut_set H (M l)) q y \<longleftrightarrow> has_rw_cap (M l) q y" if y: "sort st y = Some (Buffer, Some srv)" for y
  proof (rule has_rw_cut_set[OF bs(3)])
    fix cid c assume c: "cid \<in> H" "m_caps (M l) cid = Some c"
    obtain c0 where c0: "m_caps N cid = Some c0" "names_eq c0 c" using M_caps(1)[OF c(2)] by blast
    show "c_obj c \<noteq> y" using H_cap(3)[OF c(1) c0(1)] y names_eqD(4)[OF c0(2)] by auto
  qed
  have key: "has_rw_cap st q y \<and> \<not> has_rw_cap (M l) q y \<longleftrightarrow>
      has_rw_cap N q y \<and> \<not> has_rw_cap (M l) q y \<or> has_rw_cap st q y \<and> \<not> has_rw_cap s1 q y" for y
    using M_rw[of l] N_rw[of q y] s1_rw(1)[of q y] s1_rw(2)[of y] by blast
  show ?thesis
    unfolding lost_buffer_sort[OF bs(1)] lost_buffer_sort[OF b2] sort_cut_set sort_N using rwN rwM key by blast
qed

lemma ends:
  assumes sorts: "\<And>y. sort t y = sort st y"
    and caps: "m_caps t cid = map_option f (m_caps (M l) cid)"
    and f: "\<And>c. c_obj (f c) = c_obj c" "\<And>c. c_holder (f c) = c_holder c"
  shows "cid \<in> {cid. \<exists>c. m_caps t cid = Some c \<and> cut_off s t c} \<longleftrightarrow> (\<exists>c. m_caps (M l) cid = Some c \<and>
    (\<exists>k srv. sort st (c_obj c) = Some (k, Some srv) \<and> k \<notin> {Buffer, Store} \<and> lost_buffer s t (c_holder c) srv))"
  unfolding mem_Collect_eq cut_off_sort sorts caps by (cases "m_caps (M l) cid") (simp_all add: f)

theorem leave_once:
  "leave_servers (issue h x rs None orig (leave_servers st s1))
     (if Read \<in> rs then do_taint h l (issue h x rs None orig (leave_servers st s1)) else issue h x rs None orig (leave_servers st s1)) =
   leave_servers st (M l)"
proof -
  let ?s2 = "cut_set H N" and ?t = "cut_set H (M l)"
  let ?H2 = "{cid. \<exists>c. m_caps ?t cid = Some c \<and> cut_off ?s2 ?t c}"
  let ?H3 = "{cid. \<exists>c. m_caps (M l) cid = Some c \<and> cut_off st (M l) c}"
  have named_t: "caps_named ?t" "badge_owner ?t" using cut_set_names(1,2) M_names by blast+
  let ?ends = "\<lambda>cid L. \<exists>c. m_caps (M l) cid = Some c \<and>
    (\<exists>k srv. sort st (c_obj c) = Some (k, Some srv) \<and> k \<notin> {Buffer, Store} \<and> L (c_holder c) srv)"
  have h3: "cid \<in> ?H3 \<longleftrightarrow> ?ends cid (lost_buffer st (M l))" for cid
    by (rule ends[where f = "\<lambda>c. c"]) (simp_all add: sort_M option.map_ident)
  have h2: "cid \<in> ?H2 \<longleftrightarrow> ?ends cid (lost_buffer ?s2 ?t)" for cid
    by (rule ends[where f = "\<lambda>c. if cid \<in> H then cut_one c else c"]) (simp_all only: sort_cut_set sort_M cut_set_fields, simp_all)
  have h1: "cid \<in> H \<longleftrightarrow> ?ends cid (lost_buffer st s1)" for cid
  proof
    assume h: "cid \<in> H"
    then obtain c where c: "m_caps s1 cid = Some c" "cut_off st s1 c" by blast
    obtain c' where c': "m_caps (M l) cid = Some c'" "names_eq c c'" using M_caps(2)[OF s1_cap_kept[OF c(1)]] by blast
    show "?ends cid (lost_buffer st s1)"
      using c(2) c'(1) names_eqD(3,4)[OF c'(2)] unfolding cut_off_sort sort_s1 by auto
  next
    assume "?ends cid (lost_buffer st s1)"
    then obtain c' k srv where c': "m_caps (M l) cid = Some c'" "sort st (c_obj c') = Some (k, Some srv)"
      "k \<notin> {Buffer, Store}" "lost_buffer st s1 (c_holder c') srv" by blast
    obtain c where c: "m_caps N cid = Some c" "names_eq c c'" using M_caps(1)[OF c'(1)] by blast
    have "c_obj c \<noteq> x"
    proof
      assume "c_obj c = x"
      then have "sort st (c_obj c') = Some (o_kind ob, o_server ob)" using ob(1) names_eqD(4)[OF c(2)] by (simp add: sort_def)
      then show False using c'(2,3) ob(2) by simp
    qed
    then have old: "m_caps s1 cid = Some c" using N_capD[OF c(1)] by blast
    have "cut_off st s1 c" using c'(2-4) names_eqD(3,4)[OF c(2)] unfolding cut_off_sort sort_s1 by auto
    then show "cid \<in> H" using old by blast
  qed
  have "?H2 \<union> H = ?H3"
  proof (rule set_eqI)
    fix cid show "cid \<in> ?H2 \<union> H \<longleftrightarrow> cid \<in> ?H3" unfolding Un_iff h1 h2 h3 lost_split by blast
  qed
  then have "cut_set ?H2 ?t = cut_set ?H3 (M l)" unfolding cut_set_cut_set by (rule arg_cong)
  then show ?thesis
    unfolding second M_second leave_servers_cut_set[OF named_t] leave_servers_cut_set[OF M_names] .
qed

end

section \<open>What the model does with a grant\<close>

text \<open>\<open>client_step x h rs st\<close> is the state after the model has given a buffer to a new client, if it has to.\<close>

definition client_step :: "obj_id \<Rightarrow> pd_id \<Rightarrow> right set \<Rightarrow> obj_state \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "client_step x h rs ob st =
    (if o_kind ob = Buffer \<and> (Read \<in> rs \<or> Write \<in> rs) \<and> h \<notin> server_set ob then change_client x h st else st)"

lemma client_step_same:
  assumes "core_inv st" "m_objects st x = Some ob"
  shows "m_pds (client_step x h rs ob st) = m_pds st" "m_next_id (client_step x h rs ob st) = m_next_id st"
    "m_originals (client_step x h rs ob st) = m_originals st"
  using change_same[OF assms refl] by (simp_all add: client_step_def)

lemma client_step_object:
  assumes core: "core_inv st" and ob: "m_objects st x = Some ob"
  obtains ob' where "m_objects (leave_servers st (client_step x h rs ob st)) x = Some ob'"
    "o_kind ob' = o_kind ob" "o_label ob' = o_label ob" "admits ob' = admits ob" "server_set ob' = server_set ob"
    "o_kind ob = Buffer \<Longrightarrow> Read \<in> rs \<or> Write \<in> rs \<Longrightarrow> h \<in> server_set ob' \<or> o_mapped ob' - server_set ob' \<subseteq> {h}"
proof (cases "o_kind ob = Buffer \<and> (Read \<in> rs \<or> Write \<in> rs) \<and> h \<notin> server_set ob")
  case True
  let ?ob = "ob\<lparr>o_mapped := o_mapped ob \<inter> insert h (server_set ob), o_contents := ''''\<rparr>"
  have "m_objects (change_client x h st) x = Some ?ob" unfolding change_objects[OF core ob refl] by simp
  then have "m_objects (leave_servers st (change_client x h st)) x = Some ?ob"
    using leave_buffer[OF change_client_core[OF core]] True by simp
  then show thesis
    using True by (intro that[of ?ob]) (auto simp: client_step_def server_set_def admits_def eff_clearance_def fun_eq_iff)
next
  case False
  have "leave_servers st (client_step x h rs ob st) = st"
    unfolding client_step_def if_not_P[OF False] by (rule leave_same_caps) simp_all
  then show thesis using ob False by (intro that[of ob]) auto
qed

lemma raw_grant:
  assumes core: "core_inv st" and ob: "m_objects st x = Some ob" "o_kind ob \<in> {Buffer, Store}"
    and orig: "m_originals st x = Some orig" and p: "m_pds st h = Some p" "h \<noteq> monitor_pd"
    and rs: "rs \<noteq> {}" "Call \<notin> rs"
  shows "exec_raw (OpGrant monitor_pd h x rs) st = Some (
    if Write \<in> rs \<and> \<not> admits ob (p_taint p) then (RetDenied, client_step x h rs ob st)
    else (RetCap (m_next_id st), let N = issue h x rs None orig (client_step x h rs ob st) in
      if Read \<in> rs then do_taint h (o_label ob) N else N))"
proof -
  have e: "ensure_pd h st = st" using p by (simp add: ensure_pd_def)
  have k: "o_kind ob \<noteq> Tool" "o_kind ob \<noteq> Sanitiser" using ob(2) by auto
  note same = client_step_same[OF core ob(1), of h rs]
  have "exec_raw (OpGrant monitor_pd h x rs) st =
      (let s1 = client_step x h rs ob st in case m_pds s1 h of
        Some pd \<Rightarrow> if Write \<in> rs \<and> \<not> admits ob (p_taint pd) then Some (RetDenied, s1)
          else let (cid, s2) = new_cap h x rs None orig s1; s3 = map_buffer_if_rw h x rs s2;
              s4 = (if Read \<in> rs then do_taint h (o_label ob) s3 else s3) in Some (RetCap cid, s4)
      | None \<Rightarrow> None)"
    using p(2) rs ob(1) orig k by (simp add: exec_raw_def e client_step_def Let_def)
  then show ?thesis using p(1) by (simp add: same Let_def issue_def split_def)
qed

lemma exec_grant_denied:
  assumes "core_inv st" "m_objects st x = Some ob" "o_kind ob \<in> {Buffer, Store}"
    "m_originals st x = Some orig" "m_pds st h = Some p" "h \<noteq> monitor_pd"
    and "Write \<in> rs" "Call \<notin> rs" "\<not> admits ob (p_taint p)"
  shows "exec_action (OpGrant monitor_pd h x rs) st = Some (RetDenied, leave_servers st (client_step x h rs ob st))"
  using raw_grant[OF assms(1-6) _ assms(8)] assms(7,9) by (auto simp: exec_action_def)

lemma exec_grant:
  assumes core: "core_inv st" and inv: "cut_inv st" and named: "caps_named st" "badge_owner st"
    and ob: "m_objects st x = Some ob" "o_kind ob \<in> {Buffer, Store}"
    and orig: "m_originals st x = Some orig" and p: "m_pds st h = Some p" "h \<noteq> monitor_pd"
    and rs: "rs \<noteq> {}" "Call \<notin> rs" and adm: "Write \<in> rs \<Longrightarrow> admits ob (p_taint p)"
    and mon: "monitor_pd \<notin> o_mapped ob"
    and s2: "s2 = issue h x rs None orig (leave_servers st (client_step x h rs ob st))"
      "cut_inv s2" "inv_flow_admissible s2"
  shows "exec_action (OpGrant monitor_pd h x rs) st =
    Some (RetCap (m_next_id st), if Read \<in> rs then tainted h (o_label ob) s2 else s2)"
proof -
  let ?s1 = "client_step x h rs ob st" and ?l = "o_label ob"
  let ?moves = "o_kind ob = Buffer \<and> (Read \<in> rs \<or> Write \<in> rs) \<and> h \<notin> server_set ob"
  define E where "E = (if ?moves then {q. q \<notin> insert monitor_pd (insert h (server_set ob))} else {})"
  have e: "ensure_pd h st = st" using p by (simp add: ensure_pd_def)
  have form: "?s1 = wiped x (take_from E x st) \<or> ?s1 = st \<and> E = {}"
  proof (cases ?moves)
    case True
    have "change_client x h st = wiped x (take_from E x st)"
      by (rule change_client_take_from[OF core ob(1)]) (use True mon in \<open>auto simp: E_def\<close>)
    then show ?thesis using True by (simp add: client_step_def)
  next
    case False
    show ?thesis unfolding client_step_def E_def if_not_P[OF False] by simp
  qed
  have core1: "core_inv ?s1" using change_client_core[OF core] core by (simp add: client_step_def)
  have coreN: "core_inv (issue h x rs None orig ?s1)"
    by (rule grant_issue_core[OF core p(2) ob(1) orig rs(2) _ _ impI[OF adm]])
      (simp_all add: e client_step_def[symmetric] client_step_same[OF core ob(1)] p(1))
  interpret g: given st ?s1 x ob E h p rs orig
    by unfold_locales (use named ob p orig form inv coreN leave_core[OF core1] s2 in \<open>auto simp: E_def\<close>)
  have "exec_action (OpGrant monitor_pd h x rs) st = Some (RetCap (m_next_id st), leave_servers st (g.M ?l))"
    using raw_grant[OF core ob orig p rs] adm by (auto simp: exec_action_def Let_def)
  also have "leave_servers st (g.M ?l) = leave_servers s2 (if Read \<in> rs then do_taint h ?l s2 else s2)"
    using g.leave_once[of ?l] unfolding s2(1)[symmetric] by simp
  also have "\<dots> = (if Read \<in> rs then tainted h ?l s2 else s2)"
    by (simp add: tainted_def leave_same_caps)
  finally show ?thesis .
qed

end
