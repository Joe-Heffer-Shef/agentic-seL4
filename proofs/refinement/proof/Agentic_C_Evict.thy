(*
 * Taking a buffer away from every client but the new one: change_client in the C code does what the
 * abstract model's change_client and leave_servers do together, when every platform call succeeds.
 *)

theory Agentic_C_Evict
  imports Agentic_C_Mint
begin

section \<open>Taking a buffer away from several domains\<close>

text \<open>
  \<open>take_from E x st\<close> is \<open>st\<close> after every domain in \<open>E\<close> has lost its rights to the object \<open>x\<close> and its
  mapping of it. The endpoints of a lost server are not cut off yet.
\<close>

definition take_from :: "pd_id set \<Rightarrow> obj_id \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "take_from E x st = st\<lparr>
    m_caps := \<lambda>cid. map_option (\<lambda>c. if c_obj c = x \<and> c_holder c \<in> E then c\<lparr>c_rights := {}\<rparr> else c) (m_caps st cid),
    m_objects := \<lambda>y. map_option (\<lambda>ob. if y = x then ob\<lparr>o_mapped := o_mapped ob - E\<rparr> else ob) (m_objects st y)\<rparr>"

lemma take_from_fields [simp]:
  "m_pds (take_from E x st) = m_pds st" "m_originals (take_from E x st) = m_originals st"
  "m_next_id (take_from E x st) = m_next_id st"
  "m_caps (take_from E x st) cid =
    map_option (\<lambda>c. if c_obj c = x \<and> c_holder c \<in> E then c\<lparr>c_rights := {}\<rparr> else c) (m_caps st cid)"
  "m_objects (take_from E x st) y =
    map_option (\<lambda>ob. if y = x then ob\<lparr>o_mapped := o_mapped ob - E\<rparr> else ob) (m_objects st y)"
  by (simp_all add: take_from_def)

lemma monitor_state_eqI:
  assumes "\<And>y. m_objects s y = m_objects t y" "\<And>q. m_pds s q = m_pds t q" "\<And>c. m_caps s c = m_caps t c"
    "\<And>y. m_originals s y = m_originals t y" "m_next_id s = m_next_id t"
  shows "s = (t :: monitor_state)"
  using assms by (intro monitor_state.equality) (auto simp: fun_eq_iff)

lemma same_fields: "c_rights c = {} \<Longrightarrow> c\<lparr>c_rights := {}\<rparr> = c" "ob\<lparr>o_mapped := o_mapped ob\<rparr> = ob"
  by (cases c, simp) (cases ob, simp)

lemma take_from_none [simp]: "take_from {} x st = st"
proof (rule monitor_state_eqI)
  fix y show "m_objects (take_from {} x st) y = m_objects st y"
    by (cases "m_objects st y") (simp_all add: same_fields)
next
  fix cid show "m_caps (take_from {} x st) cid = m_caps st cid" by (cases "m_caps st cid") simp_all
qed simp_all

lemma take_from_both: "take_from {p} x (take_from E x st) = take_from (insert p E) x st"
proof (rule monitor_state_eqI)
  fix cid show "m_caps (take_from {p} x (take_from E x st)) cid = m_caps (take_from (insert p E) x st) cid"
  proof (cases "m_caps st cid")
    case (Some c)
    then show ?thesis by (cases "c_obj c = x"; cases "c_holder c \<in> E"; cases "c_holder c = p") simp_all
  qed simp
next
  fix y show "m_objects (take_from {p} x (take_from E x st)) y = m_objects (take_from (insert p E) x st) y"
  proof (cases "m_objects st y")
    case (Some a)
    have "o_mapped a - E - {p} = o_mapped a - insert p E" by blast
    then show ?thesis using Some by (cases "y = x") simp_all
  qed simp
qed simp_all

text \<open>Only the holders of the object and the domains that map it matter.\<close>

lemma take_from_cong:
  assumes "\<And>cid c. m_caps st cid = Some c \<Longrightarrow> c_obj c = x \<Longrightarrow> c_rights c \<noteq> {} \<Longrightarrow> c_holder c \<in> E \<longleftrightarrow> c_holder c \<in> E'"
    and "\<And>ob. m_objects st x = Some ob \<Longrightarrow> o_mapped ob \<inter> E = o_mapped ob \<inter> E'"
  shows "take_from E x st = take_from E' x st"
proof (rule monitor_state_eqI)
  fix cid show "m_caps (take_from E x st) cid = m_caps (take_from E' x st) cid"
  proof (cases "m_caps st cid")
    case (Some c)
    show ?thesis using assms(1)[OF Some] Some same_fields(1)[of c] by (cases "c_rights c = {}") auto
  qed simp
next
  fix y show "m_objects (take_from E x st) y = m_objects (take_from E' x st) y"
  proof (cases "m_objects st y")
    case (Some ob)
    show ?thesis using assms(2)[of ob] Some by (cases "y = x") (auto intro!: arg_cong[where f = "\<lambda>s. ob\<lparr>o_mapped := s\<rparr>"])
  qed simp
qed simp_all

lemma take_from_capD:
  assumes "m_caps (take_from E x st) cid = Some c'"
  obtains c where "m_caps st cid = Some c" "names_eq c c'" "c_issued c' = c_issued c"
    "c_rights c' = (if c_obj c = x \<and> c_holder c \<in> E then {} else c_rights c)"
proof -
  obtain c where c: "m_caps st cid = Some c" "c' = (if c_obj c = x \<and> c_holder c \<in> E then c\<lparr>c_rights := {}\<rparr> else c)"
    using assms by auto
  show thesis by (rule that[OF c(1)]) (simp_all add: c(2) names_eq_def)
qed

lemma take_from_names:
  "caps_named st \<Longrightarrow> caps_named (take_from E x st)"
  "badge_owner st \<Longrightarrow> badge_owner (take_from E x st)"
  "slot_order st \<Longrightarrow> slot_order (take_from E x st)"
proof -
  have kept: "\<exists>c. m_caps st cid = Some c \<and> names_eq c c'" if "m_caps (take_from E x st) cid = Some c'" for cid c'
    by (rule take_from_capD[OF that]) blast
  note k = names_kept[where st=st and st'="take_from E x st", OF kept take_from_fields(3)]
  show "caps_named st \<Longrightarrow> caps_named (take_from E x st)" by (rule k(1))
  show "badge_owner st \<Longrightarrow> badge_owner (take_from E x st)" by (rule k(2))
  show "slot_order st \<Longrightarrow> slot_order (take_from E x st)" by (rule k(3))
qed

lemma take_from_bounded: "bounded st \<Longrightarrow> bounded (take_from E x st)"
  unfolding bounded_def by auto

lemma take_from_rw:
  assumes "bounded st"
  shows "has_rw_cap (take_from E x st) q y \<longleftrightarrow> has_rw_cap st q y \<and> \<not> (y = x \<and> q \<in> E)"
proof -
  have "(\<exists>c. m_caps (take_from E x st) cid = Some c \<and> c_holder c = q \<and> c_obj c = y \<and> (Read \<in> c_rights c \<or> Write \<in> c_rights c)) \<longleftrightarrow>
      (\<exists>c. m_caps st cid = Some c \<and> c_holder c = q \<and> c_obj c = y \<and> (Read \<in> c_rights c \<or> Write \<in> c_rights c)) \<and> \<not> (y = x \<and> q \<in> E)" for cid
    by (cases "m_caps st cid") auto
  then show ?thesis unfolding has_rw_cap_iff[OF assms] has_rw_cap_iff[OF take_from_bounded[OF assms]] by blast
qed

text \<open>A buffer has no badges, so its queue-less clean-up leaves every message with a sender.\<close>

lemma take_from_queue:
  assumes b: "bounded st" and q: "queue_has_write st"
    and plain: "\<And>cid c. m_caps st cid = Some c \<Longrightarrow> c_obj c = x \<Longrightarrow> c_holder c \<in> E \<Longrightarrow> c_badge c = None"
  shows "queue_has_write (take_from E x st)"
  unfolding queue_has_write_def
proof (intro allI impI, elim conjE)
  fix oid ob b' sender dat
  assume ob: "m_objects (take_from E x st) oid = Some ob" and msg: "(b', sender, dat) \<in> set (o_queue ob)"
  obtain ob0 where "m_objects st oid = Some ob0" "o_queue ob0 = o_queue ob"
    using ob by (cases "m_objects st oid") (auto split: if_splits)
  then have "has_badge_right st oid b' Write" using q msg unfolding queue_has_write_def by metis
  then obtain cid c where c: "m_caps st cid = Some c" "c_obj c = oid" "c_badge c = Some b'" "Write \<in> c_rights c"
    unfolding has_badge_right_iff[OF b] by blast
  have "\<not> (c_obj c = x \<and> c_holder c \<in> E)" using plain[OF c(1)] c(3) by auto
  then have "m_caps (take_from E x st) cid = Some c" unfolding take_from_fields c(1) option.map(2) by (simp only: if_False)
  then show "has_badge_right (take_from E x st) oid b' Write"
    unfolding has_badge_right_iff[OF take_from_bounded[OF b]] using c(2-4) by blast
qed

section \<open>Several cuts in a row\<close>

lemma cut_set_object: "m_objects (cut_set H st) y = map_option (\<lambda>ob. ob\<lparr>
    o_queue := filter (\<lambda>p. \<not> cut_hits H st y Write (fst p)) (o_queue ob),
    o_inflight := filter (\<lambda>p. \<not> cut_hits H st y Call (fst p)) (o_inflight ob)\<rparr>) (m_objects st y)"
  by (simp add: cut_set_def case_prod_unfold)

lemma cut_set_cut_set: "cut_set A (cut_set L st) = cut_set (A \<union> L) st"
proof -
  have hits: "cut_hits A (cut_set L st) y r b \<or> cut_hits L st y r b \<longleftrightarrow> cut_hits (A \<union> L) st y r b"
    if "r = Write \<or> r = Call" for y r b
  proof
    assume "cut_hits A (cut_set L st) y r b \<or> cut_hits L st y r b"
    then show "cut_hits (A \<union> L) st y r b"
      unfolding cut_hits_def using that by (auto split: if_splits)
  next
    assume "cut_hits (A \<union> L) st y r b"
    then obtain cid c where c: "cid \<in> A \<union> L" "m_caps st cid = Some c" "c_obj c = y" "c_badge c = Some b" "r \<in> c_rights c"
      unfolding cut_hits_def by blast
    show "cut_hits A (cut_set L st) y r b \<or> cut_hits L st y r b"
    proof (cases "cid \<in> L")
      case True
      then show ?thesis using c unfolding cut_hits_def by blast
    next
      case False
      then have "cid \<in> A" "m_caps (cut_set L st) cid = Some c" using c by simp_all
      then show ?thesis using c unfolding cut_hits_def by blast
    qed
  qed
  have twice: "cut_one (cut_one c) = cut_one c" for c by (simp add: cut_one_def)
  show ?thesis
  proof (rule monitor_state_eqI)
    fix y show "m_objects (cut_set A (cut_set L st)) y = m_objects (cut_set (A \<union> L) st) y"
    proof (cases "m_objects st y")
      case (Some a)
      have w: "\<not> cut_hits L st y Write b \<and> \<not> cut_hits A (cut_set L st) y Write b \<longleftrightarrow> \<not> cut_hits (A \<union> L) st y Write b"
        "\<not> cut_hits L st y Call b \<and> \<not> cut_hits A (cut_set L st) y Call b \<longleftrightarrow> \<not> cut_hits (A \<union> L) st y Call b" for b
        using hits[of Write y b] hits[of Call y b] by (simp; blast)+
      show ?thesis
        unfolding cut_set_object Some option.map(2) by (simp add: filter_filter w)
    qed (simp add: cut_set_object)
  next
    fix cid show "m_caps (cut_set A (cut_set L st)) cid = m_caps (cut_set (A \<union> L) st) cid"
      by (cases "m_caps st cid") (simp_all add: twice)
  qed simp_all
qed

text \<open>A cut at tool servers does not interfere with a change to a buffer.\<close>

lemma take_from_cut_set:
  assumes "\<And>cid c. cid \<in> H \<Longrightarrow> m_caps st cid = Some c \<Longrightarrow> c_obj c \<noteq> x"
  shows "take_from E x (cut_set H st) = cut_set H (take_from E x st)"
proof -
  have hits: "cut_hits H (take_from E x st) = cut_hits H st"
  proof (intro ext)
    fix y r b
    have "(\<exists>c. m_caps (take_from E x st) cid = Some c \<and> c_obj c = y \<and> c_badge c = Some b \<and> r \<in> c_rights c) \<longleftrightarrow>
        (\<exists>c. m_caps st cid = Some c \<and> c_obj c = y \<and> c_badge c = Some b \<and> r \<in> c_rights c)" if "cid \<in> H" for cid
      using assms[OF that] by (cases "m_caps st cid") auto
    then show "cut_hits H (take_from E x st) y r b = cut_hits H st y r b" unfolding cut_hits_def by blast
  qed
  show ?thesis
  proof (rule monitor_state_eqI)
    fix y show "m_objects (take_from E x (cut_set H st)) y = m_objects (cut_set H (take_from E x st)) y"
      by (cases "m_objects st y") (simp_all add: cut_set_def hits)
  next
    fix cid show "m_caps (take_from E x (cut_set H st)) cid = m_caps (cut_set H (take_from E x st)) cid"
      using assms[of cid] by (cases "m_caps st cid") auto
  qed simp_all
qed

section \<open>Which servers the domains lose\<close>

lemma take_from_lost:
  assumes b: "bounded st"
  shows "lost_buffer st (take_from E x st) q srv \<longleftrightarrow> q \<noteq> monitor_pd \<and> q \<noteq> srv \<and> q \<in> E \<and> has_rw_cap st q x \<and>
    (\<exists>ob. m_objects st x = Some ob \<and> o_kind ob = Buffer \<and> o_server ob = Some srv)"
proof -
  have own: "has_rw_cap st q (c_obj c)"
    if "m_caps st cid = Some c" "c_holder c = q" "Read \<in> c_rights c \<or> Write \<in> c_rights c" for cid c
    unfolding has_rw_cap_iff[OF b] using that by blast
  have loss: "\<not> has_rw_cap (take_from E x st) q (c_obj c) \<longleftrightarrow> c_obj c = x \<and> q \<in> E"
    if "m_caps st cid = Some c" "c_holder c = q" "Read \<in> c_rights c \<or> Write \<in> c_rights c" for cid c
    unfolding take_from_rw[OF b] using own[OF that] by blast
  have bufs: "(case m_objects st y of None \<Rightarrow> False | Some obj \<Rightarrow> o_kind obj = Buffer \<and> o_server obj = Some srv) \<longleftrightarrow>
      (\<exists>ob. m_objects st y = Some ob \<and> o_kind ob = Buffer \<and> o_server ob = Some srv)" for y
    by (cases "m_objects st y") simp_all
  show ?thesis
  proof
    assume "lost_buffer st (take_from E x st) q srv"
    then obtain cid c where "q \<noteq> monitor_pd" "q \<noteq> srv" "m_caps st cid = Some c" "c_holder c = q"
      "Read \<in> c_rights c \<or> Write \<in> c_rights c" "\<not> has_rw_cap (take_from E x st) q (c_obj c)"
      "\<exists>ob. m_objects st (c_obj c) = Some ob \<and> o_kind ob = Buffer \<and> o_server ob = Some srv"
      unfolding lost_buffer_def set_live_caps[OF b] Bex_def bufs by blast
    then show "q \<noteq> monitor_pd \<and> q \<noteq> srv \<and> q \<in> E \<and> has_rw_cap st q x \<and>
        (\<exists>ob. m_objects st x = Some ob \<and> o_kind ob = Buffer \<and> o_server ob = Some srv)"
      using loss own by metis
  next
    assume a: "q \<noteq> monitor_pd \<and> q \<noteq> srv \<and> q \<in> E \<and> has_rw_cap st q x \<and>
        (\<exists>ob. m_objects st x = Some ob \<and> o_kind ob = Buffer \<and> o_server ob = Some srv)"
    then obtain cid c where "m_caps st cid = Some c" "c_holder c = q" "c_obj c = x" "Read \<in> c_rights c \<or> Write \<in> c_rights c"
      unfolding has_rw_cap_iff[OF b] by blast
    then show "lost_buffer st (take_from E x st) q srv"
      unfolding lost_buffer_def set_live_caps[OF b] Bex_def bufs using loss a by blast
  qed
qed

lemma cut_offD:
  "cut_off s t c \<longleftrightarrow> (\<exists>ob srv. m_objects t (c_obj c) = Some ob \<and> o_kind ob \<notin> {Buffer, Store} \<and>
    o_server ob = Some srv \<and> lost_buffer s t (c_holder c) srv)"
proof -
  show ?thesis
  proof (cases "m_objects t (c_obj c)")
    case (Some o1)
    show ?thesis by (cases "o_kind o1"; cases "o_server o1") (simp_all add: cut_off_def Some)
  qed (simp add: cut_off_def)
qed

text \<open>Taking the buffer from one more domain adds the endpoints of its server that this domain holds.\<close>

lemma leave_take_from_insert:
  assumes named: "caps_named st" "badge_owner st" and p: "p \<noteq> monitor_pd" "p \<notin> E"
    and ob: "m_objects st x = Some ob" "o_kind ob = Buffer"
  defines "V \<equiv> take_from {p} x (leave_servers st (take_from E x st))"
  shows "leave_servers st (take_from (insert p E) x st) =
      (case o_server ob of None \<Rightarrow> V | Some srv \<Rightarrow>
        if p \<noteq> srv \<and> has_rw_cap st p x then cut_set (endpoints_of V p srv) V else V)"
    and "V = cut_set {cid. \<exists>c. m_caps (take_from E x st) cid = Some c \<and> cut_off st (take_from E x st) c}
      (take_from (insert p E) x st)"
proof -
  let ?T = "take_from E x st" and ?T' = "take_from (insert p E) x st"
  let ?H = "{cid. \<exists>c. m_caps ?T cid = Some c \<and> cut_off st ?T c}"
  let ?H' = "{cid. \<exists>c. m_caps ?T' cid = Some c \<and> cut_off st ?T' c}"
  note b = caps_namedD(2)[OF named(1)]
  have off: "c_obj c \<noteq> x" if "cid \<in> ?H" "m_caps ?T cid = Some c" for cid c
    using that ob by (auto simp: cut_offD split: if_splits)
  have U: "leave_servers st ?T = cut_set ?H ?T"
    by (rule leave_servers_cut_set[OF take_from_names(1)[OF named(1)] take_from_names(2)[OF named(2)]])
  have U': "leave_servers st ?T' = cut_set ?H' ?T'"
    by (rule leave_servers_cut_set[OF take_from_names(1)[OF named(1)] take_from_names(2)[OF named(2)]])
  show V: "V = cut_set ?H ?T'"
    unfolding V_def U proof -
    have "take_from {p} x (cut_set ?H ?T) = cut_set ?H (take_from {p} x ?T)" by (rule take_from_cut_set) (rule off)
    then show "take_from {p} x (cut_set ?H ?T) = cut_set ?H ?T'" unfolding take_from_both .
  qed
  have mem: "cid \<in> {cid. \<exists>c. m_caps (take_from F x st) cid = Some c \<and> cut_off st (take_from F x st) c} \<longleftrightarrow>
      (\<exists>c. m_caps st cid = Some c \<and> (\<exists>o1 srv. m_objects st (c_obj c) = Some o1 \<and> o_kind o1 \<notin> {Buffer, Store} \<and>
        o_server o1 = Some srv \<and> lost_buffer st (take_from F x st) (c_holder c) srv))" for F cid
  proof (cases "m_caps st cid")
    case (Some c)
    let ?c' = "if c_obj c = x \<and> c_holder c \<in> F then c\<lparr>c_rights := {}\<rparr> else c"
    have c': "m_caps (take_from F x st) cid = Some ?c'" "c_obj ?c' = c_obj c" "c_holder ?c' = c_holder c" using Some by simp_all
    have o: "(\<exists>o1 srv. m_objects (take_from F x st) (c_obj c) = Some o1 \<and> o_kind o1 \<notin> {Buffer, Store} \<and>
        o_server o1 = Some srv \<and> lost_buffer st (take_from F x st) (c_holder c) srv) \<longleftrightarrow>
        (\<exists>o1 srv. m_objects st (c_obj c) = Some o1 \<and> o_kind o1 \<notin> {Buffer, Store} \<and>
        o_server o1 = Some srv \<and> lost_buffer st (take_from F x st) (c_holder c) srv)"
      by (cases "m_objects st (c_obj c)"; cases "c_obj c = x") simp_all
    have "cid \<in> {cid. \<exists>c. m_caps (take_from F x st) cid = Some c \<and> cut_off st (take_from F x st) c} \<longleftrightarrow>
        cut_off st (take_from F x st) ?c'" unfolding mem_Collect_eq c'(1) by blast
    also have "\<dots> \<longleftrightarrow> (\<exists>o1 srv. m_objects st (c_obj c) = Some o1 \<and> o_kind o1 \<notin> {Buffer, Store} \<and>
        o_server o1 = Some srv \<and> lost_buffer st (take_from F x st) (c_holder c) srv)" unfolding cut_offD c'(2,3) by (rule o)
    finally show ?thesis unfolding Some by blast
  qed simp
  have lost: "lost_buffer st ?T' q srv \<longleftrightarrow> lost_buffer st ?T q srv \<or>
      q = p \<and> o_server ob = Some srv \<and> p \<noteq> srv \<and> has_rw_cap st p x" for q srv
    unfolding take_from_lost[OF b] ob(1) option.inject using ob(2) p by blast
  have ep: "cid \<in> endpoints_of V p srv \<longleftrightarrow> (\<exists>c. m_caps st cid = Some c \<and> c_holder c = p \<and>
      (\<exists>o1. m_objects st (c_obj c) = Some o1 \<and> o_kind o1 \<notin> {Buffer, Store} \<and> o_server o1 = Some srv))" for cid srv
  proof (cases "m_caps st cid")
    case (Some c)
    show ?thesis
    proof (cases "c_obj c = x")
      case True
      then show ?thesis using ob Some by (auto simp: endpoints_of_def V endpoint_of_cut_set endpoint_of_def)
    next
      case False
      then have "m_caps ?T' cid = Some c" "m_objects ?T' (c_obj c) = m_objects st (c_obj c)"
        using Some by (simp_all add: option.map_ident)
      then show ?thesis using Some
        by (cases "cid \<in> ?H") (simp_all add: endpoints_of_def V endpoint_of_cut_set endpoint_of_def del: take_from_fields)
    qed
  qed (simp add: endpoints_of_def V)
  have new: "cid \<in> ?H' \<longleftrightarrow> cid \<in> ?H \<or> (\<exists>srv. o_server ob = Some srv \<and> p \<noteq> srv \<and> has_rw_cap st p x \<and>
      cid \<in> endpoints_of V p srv)" for cid
    unfolding mem lost ep by blast
  show "leave_servers st ?T' = (case o_server ob of None \<Rightarrow> V | Some srv \<Rightarrow>
        if p \<noteq> srv \<and> has_rw_cap st p x then cut_set (endpoints_of V p srv) V else V)"
  proof (cases "\<exists>srv. o_server ob = Some srv \<and> p \<noteq> srv \<and> has_rw_cap st p x")
    case True
    then obtain srv where srv: "o_server ob = Some srv" "p \<noteq> srv" "has_rw_cap st p x" by blast
    have "?H' = endpoints_of V p srv \<union> ?H"
    proof (rule set_eqI)
      fix cid show "cid \<in> ?H' \<longleftrightarrow> cid \<in> endpoints_of V p srv \<union> ?H"
        unfolding new Un_iff srv(1) option.inject using srv(2,3) by blast
    qed
    from arg_cong[OF this, of "\<lambda>A. cut_set A ?T'"]
    have "leave_servers st ?T' = cut_set (endpoints_of V p srv \<union> ?H) ?T'" unfolding U' .
    also have "\<dots> = cut_set (endpoints_of V p srv) (cut_set ?H ?T')" by (rule cut_set_cut_set[symmetric])
    finally have "leave_servers st ?T' = cut_set (endpoints_of V p srv) V" unfolding V .
    then show ?thesis unfolding srv(1) option.case using srv(2,3) by (simp only: simp_thms if_True)
  next
    case False
    have "?H' = ?H"
    proof (rule set_eqI)
      fix cid show "cid \<in> ?H' \<longleftrightarrow> cid \<in> ?H" unfolding new using False by blast
    qed
    from arg_cong[OF this, of "\<lambda>A. cut_set A ?T'"]
    have "leave_servers st ?T' = V" unfolding U' V .
    moreover have "(case o_server ob of None \<Rightarrow> V | Some srv \<Rightarrow>
        if p \<noteq> srv \<and> has_rw_cap st p x then cut_set (endpoints_of V p srv) V else V) = V"
    proof (cases "o_server ob")
      case (Some srv)
      then have "\<not> (p \<noteq> srv \<and> has_rw_cap st p x)" using False by blast
      then show ?thesis unfolding Some option.case by (rule if_not_P)
    qed (simp only: option.case)
    ultimately show ?thesis by simp
  qed
qed

section \<open>Settling one mapping\<close>

definition c_set_mapping ::
  "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 8 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_set_mapping m pd ob v acc s =
    heap_agentic_object_C_update
      (\<lambda>h. h(obj_ptr m ob := mapped_C_update (\<lambda>a. Arrays.update a (unat pd) v) (h (obj_ptr m ob))))
      (s\<lparr>phantom_machine_state_'' := plat_do_map pd ob acc (phantom_machine_state_'' s)\<rparr>)"

lemma c_clear_mapping_set: "c_clear_mapping m pd ob s = c_set_mapping m pd ob 0 0 s"
  by (simp add: c_clear_mapping_def c_set_mapping_def plat_do_map_def plat_do_unmap_def)

lemma set_mapping_refines:
  assumes rel: "op_state_rel cfg m D P s st" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and acc: "acc = c_memory_rights s m pd ob" "v = 0 \<Longrightarrow> acc = 0"
    and ao: "m_objects st (c_obj_name cfg ob) = Some ao"
  shows "op_state_rel cfg m D (P - {(pd, ob)}) (c_set_mapping m pd ob v acc s)
    (st\<lparr>m_objects := (m_objects st)(c_obj_name cfg ob \<mapsto>
      ao\<lparr>o_mapped := (if v = 0 then o_mapped ao - {c_pd_name cfg pd} else insert (c_pd_name cfg pd) (o_mapped ao))\<rparr>)\<rparr>)"
proof -
  let ?obc = "get_c_obj s m ob" and ?ps = "phantom_machine_state_'' s" and ?t = "c_set_mapping m pd ob v acc s"
  let ?pn = "c_pd_name cfg pd"
  let ?mp = "if v = 0 then o_mapped ao - {?pn} else insert ?pn (o_mapped ao)"
  note r = op_state_relD[OF rel]
  have b: "pd < 16" "ob < 32" using pd ob r(7,8) by simp_all
  have o: "obj_rel cfg ?ps (pd_cnt s m) ob ?obc ao"
    using op_state_rel_obj[OF rel ob] ao by (metis option.inject)
  have obj: "get_c_obj ?t m x = (if x = ob then mapped_C_update (\<lambda>a. Arrays.update a (unat pd) v) ?obc
      else get_c_obj s m x)" if "x < 32" for x
    using obj_ptr_eq_iff[OF that b(2), of m] by (simp add: c_set_mapping_def)
  have access: "plat_access (phantom_machine_state_'' ?t) x q = (if x = ob \<and> q = pd then acc else plat_access ?ps x q)" for x q
    by (simp add: c_set_mapping_def plat_do_map_def)
  have same: "plat_running (phantom_machine_state_'' ?t) = plat_running ?ps"
    "plat_contents (phantom_machine_state_'' ?t) = plat_contents ?ps" "plat_queue (phantom_machine_state_'' ?t) = plat_queue ?ps"
    "plat_inflight (phantom_machine_state_'' ?t) = plat_inflight ?ps" "plat_caps (phantom_machine_state_'' ?t) = plat_caps ?ps"
    by (simp_all add: c_set_mapping_def plat_do_map_def)
  have heaps: "heap_agentic_cap_C ?t = heap_agentic_cap_C s"
    "mon_valid ?t m = mon_valid s m" "pd_cnt ?t m = pd_cnt s m" "obj_cnt ?t m = obj_cnt s m"
    "\<And>q. slots_C (get_c_pd ?t m q) = slots_C (get_c_pd s m q)" "\<And>q. taint_C (get_c_pd ?t m q) = taint_C (get_c_pd s m q)"
    "\<And>q. suspensions_C (get_c_pd ?t m q) = suspensions_C (get_c_pd s m q)"
    "\<And>q. failed_C (get_c_pd ?t m q) = failed_C (get_c_pd s m q)"
    by (simp_all add: c_set_mapping_def)
  have mapped: "mapped_C (get_c_obj ?t m x).[unat q] = (if x = ob \<and> q = pd then v else mapped_C (get_c_obj s m x).[unat q])"
    if "q < 16" "x < 32" for q x
  proof -
    have "unat q < 16" "unat pd < 16" using that b(1) by unat_arith+
    then show ?thesis unfolding obj[OF that(2)] using unat_inj[of q pd] by auto
  qed
  have fields: "kind_C (get_c_obj ?t m x) = kind_C (get_c_obj s m x)" "label_C (get_c_obj ?t m x) = label_C (get_c_obj s m x)"
    "clearance_C (get_c_obj ?t m x) = clearance_C (get_c_obj s m x)" "server_C (get_c_obj ?t m x) = server_C (get_c_obj s m x)"
    "badge_used_C (get_c_obj ?t m x) = badge_used_C (get_c_obj s m x)"
    "badge_first_C (get_c_obj ?t m x) = badge_first_C (get_c_obj s m x)"
    "badge_last_C (get_c_obj ?t m x) = badge_last_C (get_c_obj s m x)" if "x < 32" for x
    unfolding obj[OF that] by simp_all
  have small: "q < 16" if "q < pd_cnt s m" for q using that r(7) by simp
  have o2: "obj_rel cfg (phantom_machine_state_'' ?t) (pd_cnt s m) ob (get_c_obj ?t m ob) (ao\<lparr>o_mapped := ?mp\<rparr>)"
  proof -
    have members: "\<forall>q < pd_cnt s m. c_pd_name cfg q \<in> ?mp \<longleftrightarrow> mapped_C (get_c_obj ?t m ob).[unat q] \<noteq> 0"
    proof (intro allI impI)
      fix q assume q: "q < pd_cnt s m"
      have "c_pd_name cfg q \<in> o_mapped ao \<longleftrightarrow> mapped_C ?obc.[unat q] \<noteq> 0" using o q unfolding obj_rel_def by blast
      then show "c_pd_name cfg q \<in> ?mp \<longleftrightarrow> mapped_C (get_c_obj ?t m ob).[unat q] \<noteq> 0"
        unfolding mapped[OF small[OF q] b(2)] using pd_name_eq[OF rel q pd] by auto
    qed
    have unused: "\<forall>q. pd_cnt s m \<le> q \<and> q < 16 \<longrightarrow> mapped_C (get_c_obj ?t m ob).[unat q] = 0"
    proof (intro allI impI, elim conjE)
      fix q assume q: "pd_cnt s m \<le> q" "q < 16"
      have "q \<noteq> pd" using q(1) pd by auto
      moreover have "mapped_C ?obc.[unat q] = 0" using o q unfolding obj_rel_def by blast
      ultimately show "mapped_C (get_c_obj ?t m ob).[unat q] = 0" unfolding mapped[OF q(2) b(2)] by simp
    qed
    have "?mp \<subseteq> c_pd_name cfg ` {pd. pd < pd_cnt s m}" 
    proof -
      have "o_mapped ao \<subseteq> c_pd_name cfg ` {pd. pd < pd_cnt s m}" using o unfolding obj_rel_def by blast
      moreover have "?pn \<in> c_pd_name cfg ` {pd. pd < pd_cnt s m}" using pd by simp
      ultimately show ?thesis by (cases "v = 0") (simp_all, blast)
    qed
    then show ?thesis using o members unused unfolding obj_rel_def fields[OF b(2)] same by simp
  qed
  have kernel: "kernel_rel (P - {(pd, ob)}) m ?t"
    unfolding kernel_rel_def Let_def heaps same access c_memory_rights_cong[OF heaps(1,5)]
  proof (intro conjI allI impI, goal_cases)
    case (1 q k)
    then show ?case using r(2) unfolding kernel_rel_def Let_def by blast
  next
    case (2 x q)
    then have x: "x < 32" "q < 16" using r(7,8) by simp_all
    have "mapped_C (get_c_obj s m x).[unat q] = 0 \<longrightarrow> plat_access ?ps x q = 0"
      using r(2) 2(1-3) unfolding kernel_rel_def Let_def fields[OF x(1)] by blast
    then show ?case using 2(4) acc(2) unfolding mapped[OF x(2,1)] by (auto split: if_splits)
  next
    case (3 x q)
    then have x: "x < 32" using r(8) by simp
    have "(q, x) \<notin> P \<longrightarrow> plat_access ?ps x q = c_memory_rights s m q x"
      using r(2) 3(1-3) unfolding kernel_rel_def Let_def fields[OF x] by blast
    moreover have "(q, x) \<notin> P" if "\<not> (x = ob \<and> q = pd)" using 3(4) that by blast
    ultimately show ?case using acc(1) by (cases "x = ob \<and> q = pd") simp_all
  qed
  show ?thesis
    by (rule op_state_rel_object[OF rel ob _ _ _ _ _ _ _ _ _ _ _ _ _ _ kernel o2])
      (use r(1) obj fields b(2) in \<open>simp_all add: heaps same\<close>)
qed

lemma op_state_rel_pending:
  assumes "op_state_rel cfg m D P s st" "P \<subseteq> P'"
  shows "op_state_rel cfg m D P' s st"
proof -
  have "kernel_rel P' m s" using op_state_relD(2)[OF assms(1)] assms(2) unfolding kernel_rel_def Let_def by blast
  then show ?thesis using assms(1) unfolding op_state_rel_def by blast
qed

text \<open>A domain without a mapping and without grants has nothing left to settle.\<close>

lemma op_state_rel_unmapped:
  assumes rel: "op_state_rel cfg m D P s st"
    and none: "mapped_C (get_c_obj s m ob).[unat pd] = 0" "c_memory_rights s m pd ob = 0"
  shows "op_state_rel cfg m D (P - {(pd, ob)}) s st"
proof -
  have "kernel_rel (P - {(pd, ob)}) m s"
    using op_state_relD(2)[OF rel] none unfolding kernel_rel_def Let_def by auto
  then show ?thesis using rel unfolding op_state_rel_def by blast
qed

section \<open>Emptying the slots of one domain\<close>

text \<open>\<open>drop_upto p x n st\<close>: the capabilities to \<open>x\<close> in the slots of \<open>p\<close> below \<open>n\<close> have no rights.\<close>

definition drop_upto :: "pd_id \<Rightarrow> obj_id \<Rightarrow> nat \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "drop_upto p x n st = st\<lparr>m_caps := \<lambda>cid. map_option
    (\<lambda>c. if c_obj c = x \<and> c_holder c = p \<and> c_slot c < n then c\<lparr>c_rights := {}\<rparr> else c) (m_caps st cid)\<rparr>"

lemma drop_upto_fields [simp]:
  "m_pds (drop_upto p x n st) = m_pds st" "m_originals (drop_upto p x n st) = m_originals st"
  "m_next_id (drop_upto p x n st) = m_next_id st" "m_objects (drop_upto p x n st) = m_objects st"
  "m_caps (drop_upto p x n st) cid = map_option
    (\<lambda>c. if c_obj c = x \<and> c_holder c = p \<and> c_slot c < n then c\<lparr>c_rights := {}\<rparr> else c) (m_caps st cid)"
  by (simp_all add: drop_upto_def)

lemma no_rights: "c_rights c = {} \<Longrightarrow> c\<lparr>c_rights := {}\<rparr> = (c :: cap)" by (cases c) simp

lemma drop_upto_none:
  assumes "\<And>cid c. m_caps st cid = Some c \<Longrightarrow> c_holder c = p \<Longrightarrow> n \<le> c_slot c"
  shows "drop_upto p x n st = st"
proof (rule monitor_state_eqI)
  fix cid show "m_caps (drop_upto p x n st) cid = m_caps st cid"
    using assms[of cid] by (cases "m_caps st cid") auto
qed simp_all

lemma drop_upto_all:
  assumes "\<And>cid c. m_caps st cid = Some c \<Longrightarrow> c_holder c = p \<Longrightarrow> c_slot c < n"
    and ob: "m_objects st x = Some ob"
  shows "(drop_upto p x n st)\<lparr>m_objects := (m_objects st)(x \<mapsto> ob\<lparr>o_mapped := o_mapped ob - {p}\<rparr>)\<rparr> = take_from {p} x st"
proof (rule monitor_state_eqI)
  fix cid
  show "m_caps ((drop_upto p x n st)\<lparr>m_objects := (m_objects st)(x \<mapsto> ob\<lparr>o_mapped := o_mapped ob - {p}\<rparr>)\<rparr>) cid =
      m_caps (take_from {p} x st) cid"
    using assms(1)[of cid] by (cases "m_caps st cid") auto
next
  fix y
  show "m_objects ((drop_upto p x n st)\<lparr>m_objects := (m_objects st)(x \<mapsto> ob\<lparr>o_mapped := o_mapped ob - {p}\<rparr>)\<rparr>) y =
      m_objects (take_from {p} x st) y"
    using ob by (cases "m_objects st y") auto
qed simp_all

text \<open>One more slot: the capability in it, if it is one to \<open>x\<close>, loses its rights.\<close>

lemma drop_upto_skip:
  assumes "\<And>cid c. m_caps st cid = Some c \<Longrightarrow> c_holder c = p \<Longrightarrow> c_slot c = n \<Longrightarrow> c_obj c = x \<Longrightarrow> c_rights c = {}"
  shows "drop_upto p x (Suc n) st = drop_upto p x n st"
proof (rule monitor_state_eqI)
  fix cid show "m_caps (drop_upto p x (Suc n) st) cid = m_caps (drop_upto p x n st) cid"
    using assms[of cid] by (cases "m_caps st cid") (auto simp: less_Suc_eq no_rights)
qed simp_all

lemma drop_upto_step:
  assumes order: "slot_order st" and p: "p \<noteq> monitor_pd"
    and c: "m_caps st cid = Some c" "c_holder c = p" "c_slot c = n" "c_obj c = x"
  shows "drop_upto p x (Suc n) st =
    (drop_upto p x n st)\<lparr>m_caps := (m_caps (drop_upto p x n st))(cid \<mapsto> c\<lparr>c_rights := {}\<rparr>)\<rparr>"
proof (rule monitor_state_eqI)
  fix i
  show "m_caps (drop_upto p x (Suc n) st) i =
      m_caps ((drop_upto p x n st)\<lparr>m_caps := (m_caps (drop_upto p x n st))(cid \<mapsto> c\<lparr>c_rights := {}\<rparr>)\<rparr>) i"
  proof (cases "i = cid")
    case True
    then show ?thesis using c by simp
  next
    case False
    have "c_slot d \<noteq> n" if d: "m_caps st i = Some d" "c_holder d = p" for d
    proof
      assume n: "c_slot d = n"
      have "i < cid \<longleftrightarrow> c_slot d < c_slot c" "cid < i \<longleftrightarrow> c_slot c < c_slot d"
        using order d c(1,2) p unfolding slot_order_def by metis+
      then show False using False n c(3) by simp
    qed
    then show ?thesis using False by (cases "m_caps st i") (auto simp: less_Suc_eq)
  qed
qed simp_all

lemma bits_none: "bits_to_rights 0 = {}" by (simp add: bits_to_rights_empty_iff)

text \<open>The body of the loop in \<open>evict\<close>.\<close>

lemma drop_slot_refines:
  assumes op: "op_state_rel cfg m {} {} s st"
    and t: "op_state_rel cfg m {} {(pd, ob)} t (drop_upto (c_pd_name cfg pd) (c_obj_name cfg ob) (unat sl) st)"
    and pd: "pd < pd_cnt t m" "pd < pd_cnt s m" and ob: "ob < obj_cnt t m" and sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd t m pd)"
    and kind: "to_kind (kind_C (get_c_obj t m ob)) = Buffer"
  shows "live_C (get_c_cap t m pd sl) \<noteq> 0 \<Longrightarrow> object_C (get_c_cap t m pd sl) = ob \<Longrightarrow> rights_C (get_c_cap t m pd sl) \<noteq> 0 \<Longrightarrow>
      op_state_rel cfg m {} {(pd, ob)}
        (heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := rights_C_update (\<lambda>_. 0) (h (cap_ptr m pd sl))))
          (t\<lparr>phantom_machine_state_'' := plat_do_set_rights pd sl 0 (phantom_machine_state_'' t)\<rparr>))
        (drop_upto (c_pd_name cfg pd) (c_obj_name cfg ob) (Suc (unat sl)) st)"
    and "\<not> (live_C (get_c_cap t m pd sl) \<noteq> 0 \<and> object_C (get_c_cap t m pd sl) = ob \<and> rights_C (get_c_cap t m pd sl) \<noteq> 0) \<Longrightarrow>
      op_state_rel cfg m {} {(pd, ob)} t (drop_upto (c_pd_name cfg pd) (c_obj_name cfg ob) (Suc (unat sl)) st)"
proof -
  let ?p = "c_pd_name cfg pd" and ?x = "c_obj_name cfg ob" and ?cc = "get_c_cap t m pd sl" and ?n = "unat sl"
  let ?cur = "drop_upto ?p ?x ?n st"
  have mon: "?p \<noteq> monitor_pd" by (rule pd_name_monitor[OF op pd(2)])
  note C = op_state_rel_capD[OF t pd(1) sl]
  have old: "m_caps ?cur cid = Some c" if "m_caps st cid = Some c" "c_slot c = ?n" for cid c using that by simp
  {
    assume live: "live_C ?cc \<noteq> 0" and o: "object_C ?cc = ob" and r: "rights_C ?cc \<noteq> 0"
    obtain cid ac where ac: "m_caps ?cur cid = Some ac" "cap_matches cfg ?cur pd sl ?cc ac" using C(5) live by blast
    have m: "c_holder ac = ?p" "c_slot ac = ?n" "c_obj ac = ?x" using ac(2) o unfolding cap_matches_def by simp_all
    obtain c where c: "m_caps st cid = Some c" using ac(1) by auto
    then have eq: "c = ac" using ac(1) m by (auto split: if_splits)
    have step: "drop_upto ?p ?x (Suc ?n) st = ?cur\<lparr>m_caps := (m_caps ?cur)(cid \<mapsto> ac\<lparr>c_rights := {}\<rparr>)\<rparr>"
      by (rule drop_upto_step[OF op_state_relD(6)[OF op] mon c[unfolded eq] m])
    have issued: "c_issued ac = bits_to_rights (issued_C ?cc)" using ac(2) unfolding cap_matches_def by simp
    let ?cc' = "rights_C_update (\<lambda>_. 0) ?cc"
    have "op_state_rel cfg m {} {(pd, ob)}
        (heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := ?cc'))
          (t\<lparr>phantom_machine_state_'' := plat_do_set_rights pd sl (rights_C ?cc') (phantom_machine_state_'' t)\<rparr>))
        (?cur\<lparr>m_caps := (m_caps ?cur)(cid \<mapsto> ac\<lparr>c_rights := {}\<rparr>)\<rparr>)"
      by (rule set_rights_refines[OF t pd(1) sl live ac])
        (use C(3) o issued in \<open>simp_all add: names_eq_def valid_rights_word_def bits_none\<close>)
    then show "op_state_rel cfg m {} {(pd, ob)}
        (heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := rights_C_update (\<lambda>_. 0) (h (cap_ptr m pd sl))))
          (t\<lparr>phantom_machine_state_'' := plat_do_set_rights pd sl 0 (phantom_machine_state_'' t)\<rparr>))
        (drop_upto ?p ?x (Suc ?n) st)"
      unfolding step cap_heap_upd_const by simp
  }
  {
    assume no: "\<not> (live_C ?cc \<noteq> 0 \<and> object_C ?cc = ob \<and> rights_C ?cc \<noteq> 0)"
    have "c_rights c = {}" if c: "m_caps st cid = Some c" "c_holder c = ?p" "c_slot c = ?n" "c_obj c = ?x" for cid c
    proof -
      note a = cap_at_slot[OF t pd(1) old[OF c(1,3)] c(2,3)]
      have "object_C ?cc = ob"
        using a(4) c(4) obj_name_eq[OF t C(1) ob] unfolding cap_matches_def by simp
      then have "rights_C ?cc = 0" using no a(3) by blast
      then show ?thesis using a(4) unfolding cap_matches_def by (simp add: bits_none)
    qed
    then have "drop_upto ?p ?x (Suc ?n) st = ?cur" by (rule drop_upto_skip)
    then show "op_state_rel cfg m {} {(pd, ob)} t (drop_upto ?p ?x (Suc ?n) st)" using t by simp
  }
qed

section \<open>\<open>evict\<close>\<close>

text \<open>What the eviction of one domain leaves alone.\<close>

definition same_tables :: "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "same_tables m ob s t \<longleftrightarrow> pd_cnt t m = pd_cnt s m \<and> obj_cnt t m = obj_cnt s m \<and>
    kind_C (get_c_obj t m ob) = kind_C (get_c_obj s m ob) \<and> server_C (get_c_obj t m ob) = server_C (get_c_obj s m ob) \<and>
    label_C (get_c_obj t m ob) = label_C (get_c_obj s m ob) \<and>
    (\<forall>q. slots_C (get_c_pd t m q) = slots_C (get_c_pd s m q)) \<and>
    (\<forall>q. taint_C (get_c_pd t m q) = taint_C (get_c_pd s m q))"

lemma same_tables_refl [simp]: "same_tables m ob s s" by (simp add: same_tables_def)

lemma same_tables_trans: "same_tables m ob s t \<Longrightarrow> same_tables m ob t t' \<Longrightarrow> same_tables m ob s t'"
  by (simp add: same_tables_def)

lemma c_leave_server_obj_cnt [simp]: "obj_cnt (c_leave_server m pd srv s) m = obj_cnt s m"
proof -
  have one: "obj_cnt (c_cut_endpoint m pd sl t) m = obj_cnt t m" for sl t
    by (simp add: c_cut_endpoint_def c_clean_up_endpoint_def Let_def)
  have "obj_cnt (c_cut_endpoints m pd srv n t) m = obj_cnt t m" for n t
    by (induction n arbitrary: t) (simp_all add: one Let_def)
  then show ?thesis by (simp add: c_leave_server_def Let_def)
qed

lemma same_tables_unmap: "ob < 32 \<Longrightarrow> same_tables m ob s (c_unmap m pd ob s)"
  by (simp add: same_tables_def c_unmap_def c_clear_mapping_def)

text \<open>The state after one domain has been evicted: it also leaves the server of the buffer.\<close>

definition evicted :: "pd_id \<Rightarrow> obj_id \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "evicted p x st = (let V = take_from {p} x st in
    case m_objects st x of None \<Rightarrow> V | Some ob \<Rightarrow>
      (case o_server ob of None \<Rightarrow> V | Some srv \<Rightarrow>
        if p \<noteq> srv \<and> has_rw_cap st p x then cut_set (endpoints_of V p srv) V else V))"

lemma evict'_refines:
  assumes op: "op_state_rel cfg m {} {} s st" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and kind: "to_kind (kind_C (get_c_obj s m ob)) = Buffer" and srv: "pd \<noteq> server_C (get_c_obj s m ob)"
    and queue: "queue_has_write st" and pok: "plat_ok (phantom_machine_state_'' s)"
    and plain: "\<And>cid c. m_caps st cid = Some c \<Longrightarrow> c_holder c = c_pd_name cfg pd \<Longrightarrow> c_obj c = c_obj_name cfg ob \<Longrightarrow>
      c_badge c = None"
    and maps: "mapped_C (get_c_obj s m ob).[unat pd] \<noteq> 0 \<longleftrightarrow> has_rw_cap st (c_pd_name cfg pd) (c_obj_name cfg ob)"
  shows "evict' m pd ob \<bullet> s \<lbrace> \<lambda>Res r t. r = 1 \<and> plat_ok (phantom_machine_state_'' t) \<and> same_tables m ob s t \<and>
    op_state_rel cfg m {} {} t (evicted (c_pd_name cfg pd) (c_obj_name cfg ob) st) \<rbrace>"
proof -
  let ?p = "c_pd_name cfg pd" and ?x = "c_obj_name cfg ob" and ?n = "slots_C (get_c_pd s m pd)"
  let ?obc = "get_c_obj s m ob"
  note r = op_state_relD[OF op]
  have p16: "pd < 16" and o32: "ob < 32" and n64: "?n \<le> 64"
    using pd ob r(7,8) op_state_rel_slots[OF op pd] by simp_all
  have mon: "?p \<noteq> monitor_pd" by (rule pd_name_monitor[OF op pd])
  note b = caps_namedD(2)[OF r(4)]
  obtain ao where ao: "m_objects st ?x = Some ao"
    "obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) ob ?obc ao" by (rule op_state_rel_obj[OF op ob])
  have bound: "1 \<le> c_slot c \<and> c_slot c \<le> unat ?n" if c: "m_caps st cid = Some c" "c_holder c = ?p" for cid c
  proof -
    obtain q k where "cap_matches cfg st q k (get_c_cap s m q k) c"
      using op_state_rel_cap_slot[OF op c(1)] c(2) mon by metis
    then have k: "c_slot c = unat k" unfolding cap_matches_def by simp
    show ?thesis using cap_at_slot(1,2)[OF op pd c k] unfolding k by (simp add: word_le_nat_alt)
  qed
  define J where "J = (\<lambda>(ok :: 8 word, sl) t. ok = 1 \<and> 1 \<le> sl \<and> sl \<le> ?n + 1 \<and> plat_ok (phantom_machine_state_'' t) \<and>
    same_tables m ob s t \<and> mapped_C (get_c_obj t m ob) = mapped_C ?obc \<and>
    op_state_rel cfg m {} {(pd, ob)} t (drop_upto ?p ?x (unat sl) st))"
  have init: "J (1, 1) s"
  proof -
    have "drop_upto ?p ?x (unat (1 :: 32 word)) st = st" by (rule drop_upto_none) (use bound in force)
    then show ?thesis unfolding J_def using op_state_rel_pending[OF op, of "{(pd, ob)}"] pok loop_start[OF n64] by simp
  qed
  have same: "pd < pd_cnt t m" "ob < obj_cnt t m" "slots_C (get_c_pd t m pd) = ?n"
    "kind_C (get_c_obj t m ob) = kind_C ?obc" "server_C (get_c_obj t m ob) = server_C ?obc" if "J a t" for a t
    using that pd ob unfolding J_def same_tables_def by (auto split: prod.splits)
  have body: "sl < 65 \<and> IS_VALID(agentic_cap_C) t (cap_ptr m pd sl) \<and>
      (live_C (get_c_cap t m pd sl) \<noteq> 0 \<and> object_C (get_c_cap t m pd sl) = ob \<and> rights_C (get_c_cap t m pd sl) \<noteq> 0 \<longrightarrow>
        plat_ok (phantom_machine_state_'' t) \<and>
        J (1, sl + 1) (heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := rights_C_update (\<lambda>_. 0) (h (cap_ptr m pd sl))))
          (t\<lparr>phantom_machine_state_'' := plat_do_set_rights pd sl 0 (phantom_machine_state_'' t)\<rparr>))) \<and>
      (\<not> (live_C (get_c_cap t m pd sl) \<noteq> 0 \<and> object_C (get_c_cap t m pd sl) = ob \<and> rights_C (get_c_cap t m pd sl) \<noteq> 0) \<longrightarrow>
        J (1, sl + 1) t)" (is "_ \<and> _ \<and> (?hit \<longrightarrow> _ \<and> J _ ?set) \<and> _")
    if J: "J (ok, sl) t" and le: "sl \<le> ?n" for ok sl t
  proof -
    note a = same[OF J]
    have ge: "1 \<le> sl" and pokt: "plat_ok (phantom_machine_state_'' t)" and set: "same_tables m ob s t"
      and mp: "mapped_C (get_c_obj t m ob) = mapped_C ?obc"
      and rel: "op_state_rel cfg m {} {(pd, ob)} t (drop_upto ?p ?x (unat sl) st)" using J unfolding J_def by simp_all
    note next_sl = loop_step(1-3)[OF le n64]
    have suc: "Suc (unat sl) = unat (sl + 1)" by (rule unat_Suc_32[symmetric, OF order_trans[OF le n64]])
    have le': "sl \<le> slots_C (get_c_pd t m pd)" using le a(3) by simp
    note st = drop_slot_refines[OF op rel a(1) pd a(2) ge le' kind[folded a(4)], unfolded suc]
    have "J (1, sl + 1) ?set" if ?hit
    proof -
      have "same_tables m ob t ?set" by (simp add: same_tables_def)
      from same_tables_trans[OF set this] show ?thesis
        unfolding J_def using st(1) that next_sl pokt mp by simp
    qed
    moreover have "J (1, sl + 1) t" if "\<not> ?hit" unfolding J_def using st(2)[OF that] next_sl pokt mp set by simp
    ultimately show ?thesis using next_sl(1) mon_validD(3)[OF op_state_relD(1)[OF rel] p16 next_sl(1)] pokt by blast
  qed
  let ?V = "take_from {?p} ?x st"
  let ?Q = "\<lambda>t. plat_ok (phantom_machine_state_'' t) \<and> same_tables m ob s t \<and> op_state_rel cfg m {} {} t (evicted ?p ?x st)"
  have last: "IS_VALID(agentic_monitor_C) t m \<and>
      (mapped_C ?obc.[unat pd] = 0 \<longrightarrow> ?Q t) \<and>
      (mapped_C ?obc.[unat pd] \<noteq> 0 \<longrightarrow> unmap' m pd ob \<bullet> t \<lbrace> \<lambda>Res r t'. r = 1 \<and> ?Q t' \<rbrace>)"
    if J: "J (ok, sl) t" and gt: "\<not> sl \<le> ?n" for ok sl t
  proof -
    note a = same[OF J]
    have pokt: "plat_ok (phantom_machine_state_'' t)" and set: "same_tables m ob s t"
      and mp: "mapped_C (get_c_obj t m ob) = mapped_C ?obc"
      and rel: "op_state_rel cfg m {} {(pd, ob)} t (drop_upto ?p ?x (unat sl) st)" using J unfolding J_def by simp_all
    let ?cur = "drop_upto ?p ?x (unat sl) st"
    have all: "c_slot c < unat sl" if "m_caps st cid = Some c" "c_holder c = ?p" for cid c
      using bound[OF that] gt by (simp add: word_le_nat_alt)
    have "bounded ?cur" using caps_namedD(2)[OF op_state_relD(4)[OF rel]] .
    note cur_rw = has_rw_cap_iff[OF this, of ?p ?x]
    have "\<not> has_rw_cap ?cur ?p ?x"
    proof
      assume "has_rw_cap ?cur ?p ?x"
      then obtain cid c' where c': "m_caps ?cur cid = Some c'" "c_holder c' = ?p" "c_obj c' = ?x"
        "Read \<in> c_rights c' \<or> Write \<in> c_rights c'" unfolding cur_rw by blast
      obtain c where c: "m_caps st cid = Some c" using c'(1) by (cases "m_caps st cid") simp_all
      have h: "c_holder c = ?p" "c_obj c = ?x" using c' c by (simp_all split: if_splits)
      have "c' = c\<lparr>c_rights := {}\<rparr>" using c'(1) c h all[OF c h(1)] by simp
      then have "c_rights c' = {}" by simp
      then show False using c'(4) by simp
    qed
    then have acc: "c_memory_rights t m pd ob = 0" using memory_rights_has_rw[OF rel a(1,2)] by blast
    have cur: "m_objects ?cur ?x = Some ao" using ao(1) by simp
    have V: "?cur\<lparr>m_objects := (m_objects ?cur)(?x \<mapsto> ao\<lparr>o_mapped := o_mapped ao - {?p}\<rparr>)\<rparr> = ?V"
      using drop_upto_all[OF all ao(1)] by simp
    have mt: "mon_valid t m" by (rule op_state_relD(1)[OF rel])
    have V_rel: "op_state_rel cfg m {} {} (c_clear_mapping m pd ob t) ?V"
      using set_mapping_refines[OF rel a(1,2) acc[symmetric] _ cur, of 0] unfolding c_clear_mapping_set by (simp add: V[simplified])
    have unmapped: "?Q t" if none: "mapped_C ?obc.[unat pd] = 0"
    proof -
      have "?p \<notin> o_mapped ao" using ao(2) pd none unfolding obj_rel_def by blast
      then have "ao\<lparr>o_mapped := o_mapped ao - {?p}\<rparr> = ao" by simp
      then have eq: "?V = ?cur" using V cur by (metis fun_upd_triv monitor_state.surjective monitor_state.update_convs(1))
      have "evicted ?p ?x st = ?V"
        using none maps ao(1) unfolding evicted_def Let_def by (simp split: option.split)
      then show ?thesis
        using op_state_rel_unmapped[OF rel _ acc] none pokt set unfolding mp eq by simp
    qed
    have unmap: "unmap' m pd ob \<bullet> t \<lbrace> \<lambda>Res r t'. r = 1 \<and> ?Q t' \<rbrace>" if had: "mapped_C ?obc.[unat pd] \<noteq> 0"
    proof -
      let ?c = "c_clear_mapping m pd ob t" and ?srv = "server_C ?obc"
      have queue_V: "queue_has_write ?V" by (rule take_from_queue[OF b queue]) (use plain in blast)
      have srv_ao: "o_server ao = to_server (c_pd_name cfg) ?srv" "?srv = 0xFFFFFFFF \<or> ?srv < pd_cnt s m"
        using ao(2) unfolding obj_rel_def by simp_all
      have fin: "op_state_rel cfg m {} {} (c_leave_server m pd ?srv ?c) (evicted ?p ?x st)"
      proof (cases "?srv = 0xFFFFFFFF")
        case True
        then have "evicted ?p ?x st = ?V" using srv_ao ao(1) by (simp add: evicted_def Let_def to_server_def)
        moreover have "c_leave_server m pd ?srv ?c = ?c" using True by (simp add: c_leave_server_def Let_def)
        ultimately show ?thesis using V_rel by simp
      next
        case False
        then have s: "?srv < pd_cnt s m" using srv_ao(2) by blast
        have ne: "?p \<noteq> c_pd_name cfg ?srv" using pd_name_eq[OF op pd s] srv by simp
        have "evicted ?p ?x st = cut_set (endpoints_of ?V ?p (c_pd_name cfg ?srv)) ?V"
          using srv_ao(1) ao(1) False ne had maps by (simp add: evicted_def Let_def to_server_def)
        moreover have "pd < pd_cnt ?c m" "?srv < pd_cnt ?c m" using a(1) s set unfolding same_tables_def by simp_all
        ultimately show ?thesis using leave_server_refines[OF V_rel _ _ srv queue_V] by simp
      qed
      have "c_unmap m pd ob t = c_leave_server m pd ?srv ?c" using a(5) by (simp add: c_unmap_def)
      then have "?Q (c_unmap m pd ob t)"
        using fin same_tables_trans[OF set same_tables_unmap[OF o32, of m t pd]] pokt by (simp add: c_clear_mapping_frames)
      then show ?thesis
        by (intro runs_to_weaken[OF unmap'_ok[OF mt p16 o32 caps_in_bounds_rel[OF rel a(1)] pokt]])
          (simp split: exception_or_result_splits)
    qed
    show ?thesis using mon_validD(1)[OF mt] unmapped unmap by blast
  qed
  show ?thesis
    unfolding evict'_def
    apply runs_to_vcg
    subgoal by (rule p16)
    subgoal by (rule mon_validD(1)[OF r(1)])
    subgoal by (rule mon_validD(2)[OF r(1) p16])
    apply (rule runs_to_whileLoop_res[where
        R="measure (\<lambda>((_, sl), _). Suc (unat ?n) - unat sl)" and I=J])
    subgoal for a t
      apply (cases a)
      subgoal for ok sl
        apply clarsimp
        subgoal premises p
        proof -
          have I: "J (ok, sl) t" using p by simp
          then have le: "sl \<le> ?n" using p same(3)[OF I] by simp
          have ok: "ok = 1" using I unfolding J_def by simp
          note b = body[OF I le]
          have sl65: "sl < 65" using b by blast
          have less: "Suc (unat ?n) - unat (sl + 1) < Suc (unat ?n) - unat sl" by (rule loop_step(5)[OF le n64])
          show ?thesis
            unfolding field_lvalue_caps_nest[OF p16 sl65] ok
            supply agentic_plat_cut_off'_ok[runs_to_vcg]
            apply runs_to_vcg
            using b less by (auto split: if_splits)
        qed
        done
      done
    subgoal for a t
      apply (cases a)
      subgoal for ok sl
        apply clarsimp
        subgoal premises p
        proof -
          have I: "J (ok, sl) t" using p by simp
          then have gt: "\<not> sl \<le> ?n" using p same(3)[OF I] by simp
          have ok: "ok = 1" and mp: "mapped_C (get_c_obj t m ob) = mapped_C ?obc" using I unfolding J_def by simp_all
          note l = last[OF I gt]
          show ?thesis
            supply objects_C_heap_monitor_eq[OF o32, simp]
            apply runs_to_vcg
            using l o32 p16 ok mp by (auto split: if_splits elim!: runs_to_weaken split: exception_or_result_splits)
        qed
        done
      done
    subgoal by (rule wf_measure)
    subgoal using init by simp
    done
qed

section \<open>The state after several domains have been evicted\<close>

definition gone :: "pd_id set \<Rightarrow> obj_id \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "gone E x st = leave_servers st (take_from E x st)"

context
  fixes st :: monitor_state and x :: obj_id and ob
  assumes named: "caps_named st" "badge_owner st" and ob: "m_objects st x = Some ob" "o_kind ob = Buffer"
begin

private abbreviation "H E \<equiv> {cid. \<exists>c. m_caps (take_from E x st) cid = Some c \<and> cut_off st (take_from E x st) c}"

lemma gone_cut_set: "gone E x st = cut_set (H E) (take_from E x st)"
  unfolding gone_def
  by (rule leave_servers_cut_set[OF take_from_names(1)[OF named(1)] take_from_names(2)[OF named(2)]])

lemma cut_not_buffer:
  assumes "cid \<in> H E" "m_caps st cid = Some c"
  shows "c_obj c \<noteq> x"
proof
  assume x: "c_obj c = x"
  let ?c' = "if c_obj c = x \<and> c_holder c \<in> E then c\<lparr>c_rights := {}\<rparr> else c"
  have c': "m_caps (take_from E x st) cid = Some ?c'" "c_obj ?c' = x" using assms(2) x by simp_all
  then have "cut_off st (take_from E x st) ?c'" using assms(1) by auto
  then show False unfolding cut_offD c'(2) using ob by simp
qed

lemma gone_names: "caps_named (gone E x st)" "badge_owner (gone E x st)" "bounded (gone E x st)"
proof -
  show "caps_named (gone E x st)" unfolding gone_cut_set by (rule cut_set_names(1)[OF take_from_names(1)[OF named(1)]])
  show "badge_owner (gone E x st)" unfolding gone_cut_set by (rule cut_set_names(2)[OF take_from_names(2)[OF named(2)]])
  show "bounded (gone E x st)" 
    unfolding gone_cut_set by (rule caps_namedD(2)[OF cut_set_names(1)[OF take_from_names(1)[OF named(1)]]])
qed

lemma gone_object: "m_objects (gone E x st) x = Some (ob\<lparr>o_mapped := o_mapped ob - E\<rparr>)"
proof -
  have none: "cut_hits (H E) (take_from E x st) x r b = False" for r b
  proof (intro iffI)
    assume "cut_hits (H E) (take_from E x st) x r b"
    then obtain cid c where c: "cid \<in> H E" "m_caps (take_from E x st) cid = Some c" "c_obj c = x"
      unfolding cut_hits_def by blast
    then obtain c0 where "m_caps st cid = Some c0" "c_obj c0 = x" by (auto split: if_splits)
    then show False using cut_not_buffer[OF c(1)] by blast
  qed simp
  show ?thesis unfolding gone_cut_set cut_set_object none using ob(1) by simp
qed

lemma gone_cap:
  assumes "m_caps st cid = Some c" "c_obj c = x"
  shows "m_caps (gone E x st) cid = Some (if c_holder c \<in> E then c\<lparr>c_rights := {}\<rparr> else c)"
proof -
  have "cid \<notin> H E" using cut_not_buffer[OF _ assms(1)] assms(2) by blast
  then show ?thesis unfolding gone_cut_set using assms by simp
qed

lemma gone_capD:
  assumes "m_caps (gone E x st) cid = Some c'"
  obtains c where "m_caps st cid = Some c" "names_eq c c'"
    "c_obj c = x \<longrightarrow> c' = (if c_holder c \<in> E then c\<lparr>c_rights := {}\<rparr> else c)"
proof -
  obtain c where c: "m_caps st cid = Some c" "names_eq c c'"
    using assms unfolding gone_cut_set by (cases "m_caps st cid") (auto simp: names_eq_def split: if_splits)
  show thesis by (rule that[OF c]) (use gone_cap[OF c(1), of E] assms in simp)
qed

lemma gone_rw: "has_rw_cap (gone E x st) q x \<longleftrightarrow> has_rw_cap st q x \<and> q \<notin> E"
  unfolding has_rw_cap_iff[OF gone_names(3)] has_rw_cap_iff[OF caps_namedD(2)[OF named(1)]]
proof
  assume "\<exists>cid c. m_caps (gone E x st) cid = Some c \<and> c_holder c = q \<and> c_obj c = x \<and> (Read \<in> c_rights c \<or> Write \<in> c_rights c)"
  then obtain cid c' where c': "m_caps (gone E x st) cid = Some c'" "c_holder c' = q" "c_obj c' = x"
    "Read \<in> c_rights c' \<or> Write \<in> c_rights c'" by blast
  obtain c where c: "m_caps st cid = Some c" "names_eq c c'"
    "c_obj c = x \<longrightarrow> c' = (if c_holder c \<in> E then c\<lparr>c_rights := {}\<rparr> else c)" by (rule gone_capD[OF c'(1)])
  have o: "c_obj c = x" using names_eqD(4)[OF c(2)] c'(3) by simp
  show "(\<exists>cid c. m_caps st cid = Some c \<and> c_holder c = q \<and> c_obj c = x \<and> (Read \<in> c_rights c \<or> Write \<in> c_rights c)) \<and> q \<notin> E"
    using c(1) c(3)[rule_format, OF o] c' by (auto split: if_splits)
next
  assume "(\<exists>cid c. m_caps st cid = Some c \<and> c_holder c = q \<and> c_obj c = x \<and> (Read \<in> c_rights c \<or> Write \<in> c_rights c)) \<and> q \<notin> E"
  then obtain cid c where c: "m_caps st cid = Some c" "c_holder c = q" "c_obj c = x"
    "Read \<in> c_rights c \<or> Write \<in> c_rights c" "q \<notin> E" by blast
  then have "m_caps (gone E x st) cid = Some c" using gone_cap[OF c(1,3), of E] by simp
  then show "\<exists>cid c. m_caps (gone E x st) cid = Some c \<and> c_holder c = q \<and> c_obj c = x \<and> (Read \<in> c_rights c \<or> Write \<in> c_rights c)"
    using c by blast
qed

lemma gone_queue:
  assumes q: "queue_has_write st"
    and plain: "\<And>cid c. m_caps st cid = Some c \<Longrightarrow> c_obj c = x \<Longrightarrow> c_holder c \<in> E \<Longrightarrow> c_badge c = None"
  shows "queue_has_write (gone E x st)"
  unfolding gone_cut_set
  by (rule cut_set_queue_has_write[OF take_from_names(1)[OF named(1)] take_from_queue[OF caps_namedD(2)[OF named(1)] q plain]])

lemma gone_none [simp]: "gone {} x st = st"
  unfolding gone_def take_from_none by (rule leave_same_caps) simp_all

text \<open>One more domain.\<close>

lemma gone_insert:
  assumes p: "p \<noteq> monitor_pd" "p \<notin> E"
  shows "gone (insert p E) x st = evicted p x (gone E x st)"
  unfolding leave_take_from_insert(1)[OF named p ob, folded gone_def] evicted_def Let_def gone_object option.case gone_rw
  using p(2) by (cases "o_server ob") simp_all

lemma gone_skip:
  assumes "\<And>cid c. m_caps st cid = Some c \<Longrightarrow> c_obj c = x \<Longrightarrow> c_holder c = p \<Longrightarrow> c_rights c = {}" "p \<notin> o_mapped ob"
  shows "gone (insert p E) x st = gone E x st"
proof -
  have "take_from (insert p E) x st = take_from E x st"
    by (rule take_from_cong) (use assms ob in auto)
  then show ?thesis unfolding gone_def by simp
qed

end

section \<open>Wiping the buffer\<close>

definition wiped :: "obj_id \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "wiped x st = st\<lparr>m_objects := (m_objects st)(x := map_option (\<lambda>ob. ob\<lparr>o_contents := ''''\<rparr>) (m_objects st x))\<rparr>"

lemma wiped_fields [simp]:
  "m_pds (wiped x st) = m_pds st" "m_originals (wiped x st) = m_originals st" "m_next_id (wiped x st) = m_next_id st"
  "m_caps (wiped x st) = m_caps st"
  "m_objects (wiped x st) y = (if y = x then map_option (\<lambda>ob. ob\<lparr>o_contents := ''''\<rparr>) (m_objects st x) else m_objects st y)"
  by (simp_all add: wiped_def)

lemma wipe_refines:
  assumes rel: "op_state_rel cfg m D P s st" and ob: "ob < obj_cnt s m"
  shows "op_state_rel cfg m D P (s\<lparr>phantom_machine_state_'' := plat_do_wipe ob (phantom_machine_state_'' s)\<rparr>)
    (wiped (c_obj_name cfg ob) st)"
proof -
  let ?t = "s\<lparr>phantom_machine_state_'' := plat_do_wipe ob (phantom_machine_state_'' s)\<rparr>"
  obtain ao where ao: "m_objects st (c_obj_name cfg ob) = Some ao"
    "obj_rel cfg (phantom_machine_state_'' s) (pd_cnt s m) ob (get_c_obj s m ob) ao" by (rule op_state_rel_obj[OF rel ob])
  have eq: "wiped (c_obj_name cfg ob) st = st\<lparr>m_objects := (m_objects st)(c_obj_name cfg ob \<mapsto> ao\<lparr>o_contents := ''''\<rparr>)\<rparr>"
    using ao(1) by (simp add: wiped_def)
  have kernel: "kernel_rel P m ?t"
    using op_state_relD(2)[OF rel] c_memory_rights_cong[of ?t s m]
    by (simp add: kernel_rel_def Let_def plat_do_wipe_def)
  have obj: "obj_rel cfg (phantom_machine_state_'' ?t) (pd_cnt s m) ob (get_c_obj ?t m ob) (ao\<lparr>o_contents := ''''\<rparr>)"
    using ao(2) unfolding obj_rel_def by (simp add: plat_do_wipe_def)
  show ?thesis
    unfolding eq
    by (rule op_state_rel_object[OF rel ob _ _ _ _ _ _ _ _ _ _ _ _ _ _ kernel obj])
      (use op_state_relD(1)[OF rel] in \<open>simp_all add: plat_do_wipe_def\<close>)
qed

lemma wiped_queue: "queue_has_write st \<Longrightarrow> queue_has_write (wiped x st)"
proof -
  assume q: "queue_has_write st"
  have right: "has_badge_right (wiped x st) = has_badge_right st" by (rule has_badge_cong) simp_all
  have "\<exists>ob'. m_objects st y = Some ob' \<and> o_queue ob' = o_queue ob" if "m_objects (wiped x st) y = Some ob" for y ob
    using that by (cases "m_objects st y") (auto split: if_splits)
  then show ?thesis using q unfolding queue_has_write_def right by metis
qed

lemma cut_set_wiped: "cut_set A (wiped x st) = wiped x (cut_set A st)"
proof (rule monitor_state_eqI)
  have hits: "cut_hits A (wiped x st) = cut_hits A st" by (intro ext) (simp add: cut_hits_def)
  fix y show "m_objects (cut_set A (wiped x st)) y = m_objects (wiped x (cut_set A st)) y"
    by (cases "m_objects st y") (auto simp: cut_set_def hits)
qed simp_all

lemma leave_wiped:
  assumes named: "caps_named t" "badge_owner t"
  shows "leave_servers s (wiped x t) = wiped x (leave_servers s t)"
proof -
  have names: "caps_named (wiped x t)" "badge_owner (wiped x t)" using names_cong[of "wiped x t" t] named by simp_all
  have "lost_buffer s (wiped x t) = lost_buffer s t"
    unfolding lost_buffer_def[abs_def] has_rw_cong[of "wiped x t" t, simplified] ..
  then have "cut_off s (wiped x t) c = cut_off s t c" for c
    unfolding cut_offD by (cases "m_objects t (c_obj c)") auto
  then show ?thesis unfolding leave_servers_cut_set[OF names] leave_servers_cut_set[OF named] cut_set_wiped by simp
qed

text \<open>The model's change of client takes the buffer from every domain but the monitor, the server and the holder.\<close>

lemma change_client_take_from:
  assumes core: "core_inv st" and ob: "m_objects st x = Some ob"
    and caps: "\<And>cid c. m_caps st cid = Some c \<Longrightarrow> c_obj c = x \<Longrightarrow>
      c_holder c \<in> E \<longleftrightarrow> c_holder c \<notin> insert monitor_pd (insert h (server_set ob))"
    and maps: "o_mapped ob - E = o_mapped ob \<inter> insert h (server_set ob)"
  shows "change_client x h st = wiped x (take_from E x st)"
proof (rule monitor_state_eqI)
  fix cid show "m_caps (change_client x h st) cid = m_caps (wiped x (take_from E x st)) cid"
    unfolding change_caps[OF core ob refl] using caps[of cid] by (cases "m_caps st cid") auto
next
  fix y show "m_objects (change_client x h st) y = m_objects (wiped x (take_from E x st)) y"
    unfolding change_objects[OF core ob refl] using ob maps by (cases "m_objects st y") auto
qed (simp_all add: change_same[OF core ob refl])

section \<open>\<open>change_client\<close>\<close>

lemma no_right_bits:
  assumes "w AND 15 = 0"
  shows "bits_to_rights w = {}"
proof -
  have "w AND b = (w AND 15) AND b" if "15 AND b = b" for b using that by (simp add: and.assoc)
  from this[of 1] this[of 2] this[of 4] this[of 8] show ?thesis unfolding assms bits_to_rights_def by simp
qed

text \<open>The domains before \<open>n\<close> that a grant to \<open>holder\<close> evicts.\<close>

definition others :: "c_cfg \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> pd_id set" where
  "others cfg srv holder n = c_pd_name cfg ` {q. q < n \<and> q \<noteq> srv \<and> q \<noteq> holder}"

lemma others_0 [simp]: "others cfg srv holder 0 = {}" by (simp add: others_def)

lemma others_step:
  assumes "n < c" "c \<le> 16"
  shows "others cfg srv holder (n + 1) =
    (if n = srv \<or> n = holder then others cfg srv holder n else insert (c_pd_name cfg n) (others cfg srv holder n))"
proof -
  have "{q. q < n + 1 \<and> q \<noteq> srv \<and> q \<noteq> holder} =
      (if n = srv \<or> n = holder then {} else {n}) \<union> {q. q < n \<and> q \<noteq> srv \<and> q \<noteq> holder}"
    using count_step(3)[OF assms] by auto
  then show ?thesis unfolding others_def by auto
qed

text \<open>The state that the C loop and the model both reach.\<close>

definition moved :: "obj_id \<Rightarrow> pd_id \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "moved x h st = leave_servers st (change_client x h st)"

lemma change_client'_refines:
  assumes rel: "state_rel cfg m s st" and holder: "holder < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and kind: "to_kind (kind_C (get_c_obj s m ob)) = Buffer" and srv: "holder \<noteq> server_C (get_c_obj s m ob)"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "change_client' m ob holder \<bullet> s \<lbrace> \<lambda>Res r t. r = 1 \<and> plat_ok (phantom_machine_state_'' t) \<and> same_tables m ob s t \<and>
    state_rel cfg m t (moved (c_obj_name cfg ob) (c_pd_name cfg holder) st) \<rbrace>"
proof -
  let ?x = "c_obj_name cfg ob" and ?h = "c_pd_name cfg holder" and ?obc = "get_c_obj s m ob" and ?c = "pd_cnt s m"
  let ?srv = "server_C ?obc"
  let ?E = "others cfg ?srv holder"
  note base = state_rel_base[OF rel]
  note op = base_state_rel_op[OF base]
  note r = op_state_relD[OF op]
  note ci = cut_invD[OF base_state_rel_cut_inv[OF base]]
  note core = state_rel_core_inv[OF rel]
  have o32: "ob < 32" and c16: "?c \<le> 16" using ob r(7,8) by simp_all
  note b = caps_namedD(2)[OF r(4)]
  obtain ao where ao: "m_objects st ?x = Some ao"
    "obj_rel cfg (phantom_machine_state_'' s) ?c ob ?obc ao" by (rule op_state_rel_obj[OF op ob])
  have buf: "o_kind ao = Buffer" and srv_ao: "o_server ao = to_server (c_pd_name cfg) ?srv" "?srv = 0xFFFFFFFF \<or> ?srv < ?c"
    using ao(2) kind unfolding obj_rel_def by simp_all
  note G = r(4,5) ao(1) buf
  have own: "c_pd_name cfg q \<in> server_set ao \<longleftrightarrow> q = ?srv" if "q < ?c" for q
    using server_name_eq[OF op that srv_ao(2)] unfolding server_set_def srv_ao(1) by (auto split: option.splits)
  have plain: "c_badge c = None" if "m_caps st cid = Some c" "c_obj c = ?x" "c_holder c \<noteq> monitor_pd" for cid c
    using ci(3)[unfolded no_memory_badges_def, rule_format, of cid c ao] that ao(1) buf by simp
  have E_mon: "monitor_pd \<notin> ?E n" if "n \<le> ?c" for n
    using that pd_name_monitor[OF op] unfolding others_def by (fastforce dest: order.strict_trans2)
  have mem_E: "c_pd_name cfg q \<in> ?E n \<longleftrightarrow> q < n \<and> q \<noteq> ?srv \<and> q \<noteq> holder" if "q < ?c" "n \<le> ?c" for q n
    unfolding others_def using pd_name_eq[OF op that(1)] that(2) by (auto dest: order.strict_trans2)
  have rw_map: "c_pd_name cfg q \<in> o_mapped ao \<longleftrightarrow> has_rw_cap st (c_pd_name cfg q) ?x" if q: "q < ?c" "q \<noteq> ?srv" for q
    using base_invD(5,6)[OF ci(1)] ao(1) buf own[OF q(1)] q(2) pd_name_monitor[OF op q(1)]
    unfolding inv_buffer_mapped_def inv_holder_mapped_def by blast
  define J where "J = (\<lambda>(ok :: 8 word, pd) t. ok = 1 \<and> pd \<le> ?c \<and> plat_ok (phantom_machine_state_'' t) \<and>
    same_tables m ob s t \<and> op_state_rel cfg m {} {} t (gone (?E pd) ?x st))"
  have init: "J (1, 0) s" unfolding J_def using pok op gone_none[OF G] by simp
  have body: "pd < 16 \<and> IS_VALID(agentic_monitor_C) t m \<and> IS_VALID(agentic_object_C) t (obj_ptr m ob) \<and>
      mon_valid t m \<and> slots_C (get_c_pd t m pd) \<le> 64 \<and> server_C (get_c_obj t m ob) = ?srv \<and>
      ((pd = ?srv \<or> pd = holder) \<longrightarrow> J (1, pd + 1) t) \<and>
      (pd \<noteq> ?srv \<longrightarrow> pd \<noteq> holder \<longrightarrow>
        (mapped_C (get_c_obj t m ob).[unat pd] = 0 \<longrightarrow>
          \<not> (\<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd t m pd) \<and> live_C (get_c_cap t m pd sl) \<noteq> 0 \<and>
            object_C (get_c_cap t m pd sl) = ob \<and> rights_C (get_c_cap t m pd sl) AND 15 \<noteq> 0) \<longrightarrow> J (1, pd + 1) t) \<and>
        (evict' m pd ob \<bullet> t \<lbrace> \<lambda>Res r t1. r = 1 \<and> (end' m pd 0 1 \<bullet> t1 \<lbrace> \<lambda>Res r t2. r = 1 \<and> J (1, pd + 1) t2 \<rbrace>) \<rbrace>))"
    if J: "J (ok, pd) t" and lt: "pd < ?c" for ok pd t
  proof -
    let ?p = "c_pd_name cfg pd" and ?st = "gone (?E pd) ?x st"
    have pokt: "plat_ok (phantom_machine_state_'' t)" and set: "same_tables m ob s t"
      and t: "op_state_rel cfg m {} {} t ?st" using J unfolding J_def by simp_all
    have same: "pd_cnt t m = ?c" "obj_cnt t m = obj_cnt s m" "kind_C (get_c_obj t m ob) = kind_C ?obc"
      "server_C (get_c_obj t m ob) = ?srv" using set unfolding same_tables_def by simp_all
    note next_pd = count_step(1,2)[OF lt c16]
    note step = others_step[OF lt c16, of cfg ?srv holder]
    have pt: "pd < pd_cnt t m" "ob < obj_cnt t m" using lt ob same by simp_all
    have p_new: "?p \<notin> ?E pd" using mem_E[OF lt] lt by simp
    have mon: "?p \<noteq> monitor_pd" by (rule pd_name_monitor[OF op lt])
    have obj: "m_objects ?st ?x = Some (ao\<lparr>o_mapped := o_mapped ao - ?E pd\<rparr>)" by (rule gone_object[OF G])
    have mapped: "mapped_C (get_c_obj t m ob).[unat pd] \<noteq> 0 \<longleftrightarrow> ?p \<in> o_mapped ao"
    proof -
      obtain a where "m_objects ?st ?x = Some a"
        "obj_rel cfg (phantom_machine_state_'' t) (pd_cnt t m) ob (get_c_obj t m ob) a" by (rule op_state_rel_obj[OF t pt(2)])
      then have "?p \<in> o_mapped ao - ?E pd \<longleftrightarrow> mapped_C (get_c_obj t m ob).[unat pd] \<noteq> 0"
        using obj pt(1) unfolding obj_rel_def by auto
      then show ?thesis using p_new by blast
    qed
    have mt: "mon_valid t m" by (rule op_state_relD(1)[OF t])
    have keep: "J (1, pd + 1) t" if "pd = ?srv \<or> pd = holder"
    proof -
      have E: "?E (pd + 1) = ?E pd" unfolding step using that by simp
      show ?thesis using J next_pd unfolding J_def by (simp add: E)
    qed
    have skip: "J (1, pd + 1) t" if other: "pd \<noteq> ?srv" "pd \<noteq> holder" and unm: "mapped_C (get_c_obj t m ob).[unat pd] = 0"
      and none: "\<not> (\<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd t m pd) \<and> live_C (get_c_cap t m pd sl) \<noteq> 0 \<and>
            object_C (get_c_cap t m pd sl) = ob \<and> rights_C (get_c_cap t m pd sl) AND 15 \<noteq> 0)"
    proof -
      have "c_rights c = {}" if c: "m_caps st cid = Some c" "c_obj c = ?x" "c_holder c = ?p" for cid c
      proof -
        have c': "m_caps ?st cid = Some c" using gone_cap[OF G c(1,2)] c(3) p_new by simp
        obtain q k where "cap_matches cfg ?st q k (get_c_cap t m q k) c"
          using op_state_rel_cap_slot[OF t c'] c(3) mon by metis
        then have k: "c_slot c = unat k" unfolding cap_matches_def by simp
        note a = cap_at_slot[OF t pt(1) c' c(3) k]
        have "object_C (get_c_cap t m pd k) = ob"
          using a(4) c(2) obj_name_eq[OF t op_state_rel_capD(1)[OF t pt(1) a(1,2)] pt(2)] unfolding cap_matches_def by simp
        then have "rights_C (get_c_cap t m pd k) AND 15 = 0" using none a(1-3) by blast
        then have "bits_to_rights (rights_C (get_c_cap t m pd k)) = {}" by (rule no_right_bits)
        then show ?thesis using a(4) unfolding cap_matches_def by simp
      qed
      then have "gone (insert ?p (?E pd)) ?x st = ?st"
        by (rule gone_skip[OF G]) (use unm mapped in blast)+
      moreover have E: "?E (pd + 1) = insert ?p (?E pd)" unfolding step using other by simp
      ultimately show ?thesis using J next_pd unfolding J_def by (simp add: E)
    qed
    have evict: "evict' m pd ob \<bullet> t \<lbrace> \<lambda>Res r t1. r = 1 \<and> (end' m pd 0 1 \<bullet> t1 \<lbrace> \<lambda>Res r t2. r = 1 \<and> J (1, pd + 1) t2 \<rbrace>) \<rbrace>"
      if other: "pd \<noteq> ?srv" "pd \<noteq> holder"
    proof -
      have queue: "queue_has_write ?st"
        by (rule gone_queue[OF G base_state_rel_parts(4)[OF base] plain]) (use E_mon[of pd] lt in auto)
      have badges: "c_badge c = None" if c: "m_caps ?st cid = Some c" "c_holder c = ?p" "c_obj c = ?x" for cid c
      proof -
        obtain c0 where c0: "m_caps st cid = Some c0" "names_eq c0 c" using gone_capD[OF G c(1)] by blast
        then show ?thesis using plain[OF c0(1)] names_eqD[OF c0(2)] c(2,3) mon by simp
      qed
      have maps: "mapped_C (get_c_obj t m ob).[unat pd] \<noteq> 0 \<longleftrightarrow> has_rw_cap ?st ?p ?x"
        unfolding mapped gone_rw[OF G] using rw_map[OF lt other(1)] p_new by simp
      have next_st: "evicted ?p ?x ?st = gone (?E (pd + 1)) ?x st"
        unfolding step using gone_insert[OF G mon p_new] other by simp
      have fin: "end' m pd 0 1 \<bullet> t1 \<lbrace> \<lambda>Res r t2. r = 1 \<and> J (1, pd + 1) t2 \<rbrace>"
        if t1: "plat_ok (phantom_machine_state_'' t1)" "same_tables m ob t t1"
          "op_state_rel cfg m {} {} t1 (evicted ?p ?x ?st)" for t1
      proof -
        have cnt: "pd < pd_cnt t1 m" using t1(2) pt(1) unfolding same_tables_def by simp
        obtain a where "pd_rel cfg (phantom_machine_state_'' t1) (pd \<in> {}) pd (get_c_pd t1 m pd) a"
          by (rule op_state_rel_pd[OF t1(3) cnt])
        then have d: "suspensions_C (get_c_pd t1 m pd) = 0" "failed_C (get_c_pd t1 m pd) = 0" unfolding pd_rel_def by simp_all
        have J1: "J (1, pd + 1) t1"
          unfolding J_def using t1 next_st next_pd same_tables_trans[OF set t1(2)] by simp
        show ?thesis
          by (rule runs_to_weaken[OF end'_ok[OF op_state_relD(1)[OF t1(3)] next_pd(1) _ d(2) t1(1)]])
            (use d(1) J1 in \<open>auto split: exception_or_result_splits\<close>)
      qed
      show ?thesis
        by (rule runs_to_weaken[OF evict'_refines[OF t pt _ _ queue pokt badges maps]])
          (use fin kind same other in \<open>auto split: exception_or_result_splits\<close>)
    qed
    show ?thesis
      using next_pd(1) mon_validD(1)[OF mt] mon_validD(4)[OF mt o32] mt op_state_rel_slots[OF t pt(1)] same(4) keep skip evict
      by blast
  qed
  have last: "state_rel cfg m (t\<lparr>phantom_machine_state_'' := plat_do_wipe ob (phantom_machine_state_'' t)\<rparr>) (moved ?x ?h st)"
    if J: "J (ok, pd) t" and ge: "\<not> pd < ?c" for ok pd t
  proof -
    have pd: "pd = ?c" using J ge unfolding J_def by auto
    have set: "same_tables m ob s t" and t: "op_state_rel cfg m {} {} t (gone (?E ?c) ?x st)" using J unfolding J_def pd by simp_all
    have known: "\<exists>q < ?c. p = c_pd_name cfg q" if "p \<in> dom (m_pds st)" "p \<noteq> monitor_pd" for p
      using that r(9) by auto
    have cl: "change_client ?x ?h st = wiped ?x (take_from (?E ?c) ?x st)"
    proof (rule change_client_take_from[OF core ao(1)])
      have names: "p \<in> ?E ?c \<longleftrightarrow> p \<notin> insert ?h (server_set ao)" if q: "q < ?c" "p = c_pd_name cfg q" for p q
        unfolding q(2) mem_E[OF q(1) order_refl] using own[OF q(1)] pd_name_eq[OF op q(1) holder] q(1) by blast
      fix cid c assume c: "m_caps st cid = Some c"
      have "m_pds st (c_holder c) \<noteq> None" using wf_capD[OF ci(5) c] unfolding wf_cap_def by blast
      then show "c_holder c \<in> ?E ?c \<longleftrightarrow> c_holder c \<notin> insert monitor_pd (insert ?h (server_set ao))"
      proof (cases "c_holder c = monitor_pd")
        case False
        then obtain q where "q < ?c" "c_holder c = c_pd_name cfg q" using known[of "c_holder c"] \<open>m_pds st (c_holder c) \<noteq> None\<close> by blast
        from names[OF this] False show ?thesis by simp
      qed (use E_mon[OF order_refl] in simp)
    next
      have names: "p \<in> ?E ?c \<longleftrightarrow> p \<notin> insert ?h (server_set ao)" if q: "q < ?c" "p = c_pd_name cfg q" for p q
        unfolding q(2) mem_E[OF q(1) order_refl] using own[OF q(1)] pd_name_eq[OF op q(1) holder] q(1) by blast
      have "o_mapped ao \<subseteq> c_pd_name cfg ` {q. q < ?c}" using ao(2) unfolding obj_rel_def by blast
      then show "o_mapped ao - ?E ?c = o_mapped ao \<inter> insert ?h (server_set ao)" using names by blast
    qed
    have eq: "moved ?x ?h st = wiped ?x (gone (?E ?c) ?x st)"
      unfolding moved_def cl gone_def
      by (rule leave_wiped[OF take_from_names(1)[OF r(4)] take_from_names(2)[OF r(5)]])
    have "ob < obj_cnt t m" using set ob unfolding same_tables_def by simp
    from wipe_refines[OF t this] have w: "op_state_rel cfg m {} {}
        (t\<lparr>phantom_machine_state_'' := plat_do_wipe ob (phantom_machine_state_'' t)\<rparr>) (moved ?x ?h st)" unfolding eq .
    have "queue_has_write (gone (?E ?c) ?x st)"
      by (rule gone_queue[OF G base_state_rel_parts(4)[OF base] plain]) (use E_mon[of ?c] in auto)
    then have queue: "queue_has_write (moved ?x ?h st)"
      unfolding eq by (rule wiped_queue)
    have "core_inv (moved ?x ?h st)" unfolding moved_def by (intro leave_core change_client_core core)
    then show ?thesis using w queue unfolding state_rel_def core_inv_def by (blast intro: base_state_relI)
  qed
  have cnt: "pd_cnt t m = ?c" if "J a t" for a t using that unfolding J_def same_tables_def by (auto split: prod.splits)
  show ?thesis
    unfolding change_client'_def
    apply runs_to_vcg
    subgoal by (rule o32)
    subgoal by (rule mon_validD(1)[OF r(1)])
    apply (rule runs_to_whileLoop_res[where
        R="measure (\<lambda>((_, pd), _). unat ?c - unat pd)" and I=J])
    subgoal for a t
      apply (cases a)
      subgoal for ok pd
        apply clarsimp
        subgoal premises p
        proof -
          have I: "J (ok, pd) t" using p by simp
          have lt: "pd < ?c" using p cnt[OF I] by simp
          have ok: "ok = 1" using I unfolding J_def by simp
          note b = body[OF I lt]
          have p16: "pd < 16" using b by blast
          have hh: "holder_has' m pd ob rs \<bullet> t \<lbrace> \<lambda>Res r s'. s' = t \<and> (r \<noteq> 0 \<longleftrightarrow>
              (\<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd t m pd) \<and> live_C (get_c_cap t m pd sl) \<noteq> 0 \<and>
                object_C (get_c_cap t m pd sl) = ob \<and> rights_C (get_c_cap t m pd sl) AND rs \<noteq> 0)) \<rbrace>" for rs
            by (rule holder_has'_spec) (use b in blast)+
          have ev: "evict' m pd ob \<bullet> t \<lbrace> \<lambda>Res r t1. r = 1 \<and> (end' m pd 0 1 \<bullet> t1 \<lbrace> \<lambda>Res r t2. r = 1 \<and> J (1, pd + 1) t2 \<rbrace>) \<rbrace>"
            if "pd \<noteq> ?srv" "pd \<noteq> holder" using b that by blast
          have less: "unat ?c - unat (pd + 1) < unat ?c - unat pd" by (rule count_step(4)[OF lt c16])
          show ?thesis
            unfolding ok
            supply hh[runs_to_vcg]
            supply ev[runs_to_vcg]
            apply runs_to_vcg
            using b less by (auto simp: mask_consts_eq elim!: runs_to_weaken split: exception_or_result_splits)
        qed
        done
      done
    subgoal for a t
      apply (cases a)
      subgoal for ok pd
        apply clarsimp
        subgoal premises p
        proof -
          have I: "J (ok, pd) t" using p by simp
          have ge: "\<not> pd < ?c" using p cnt[OF I] by simp
          have ok: "ok = 1" and pokt: "plat_ok (phantom_machine_state_'' t)" and set: "same_tables m ob s t"
            using I unfolding J_def by simp_all
          have w: "same_tables m ob t (t\<lparr>phantom_machine_state_'' := plat_do_wipe ob (phantom_machine_state_'' t)\<rparr>)"
            by (simp add: same_tables_def)
          show ?thesis
            supply agentic_plat_wipe'_ok[OF pokt, runs_to_vcg]
            apply runs_to_vcg
            using last[OF I ge] ok pokt same_tables_trans[OF set w] by simp_all
        qed
        done
      done
    subgoal by (rule wf_measure)
    subgoal using init by simp
    done
qed

end
