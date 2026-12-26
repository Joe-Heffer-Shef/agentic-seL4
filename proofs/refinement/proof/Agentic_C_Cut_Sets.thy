(*
 * What removing write and call from several capabilities does to the abstract state,
 * when no two capabilities share a badge.
 *)

theory Agentic_C_Cut_Sets
  imports Agentic_seL4_C_Base.Agentic_C_Base
begin

section \<open>Properties of states without copied capabilities\<close>

definition queue_has_write :: "monitor_state \<Rightarrow> bool" where
  "queue_has_write st \<equiv>
    \<forall>oid ob b sender dat.
      m_objects st oid = Some ob \<and> (b, sender, dat) \<in> set (o_queue ob) \<longrightarrow>
        has_badge_right st oid b Write"

definition slot_order :: "monitor_state \<Rightarrow> bool" where
  "slot_order st \<equiv>
    \<forall>cid1 c1 cid2 c2.
      m_caps st cid1 = Some c1 \<and> m_caps st cid2 = Some c2 \<and>
      c_holder c1 = c_holder c2 \<and> c_holder c1 \<noteq> monitor_pd \<longrightarrow>
      (cid1 < cid2 \<longleftrightarrow> c_slot c1 < c_slot c2)"

text \<open>No domain can copy a capability on seL4, so a badge belongs to one capability.\<close>

definition badge_owner :: "monitor_state \<Rightarrow> bool" where
  "badge_owner st \<equiv>
    \<forall>cid1 c1 cid2 c2 b.
      m_caps st cid1 = Some c1 \<and> m_caps st cid2 = Some c2 \<and> c_obj c1 = c_obj c2 \<and>
      c_badge c1 = Some b \<and> c_badge c2 = Some b \<longrightarrow> cid1 = cid2"

definition caps_named :: "monitor_state \<Rightarrow> bool" where
  "caps_named st \<equiv> \<forall>cid c. m_caps st cid = Some c \<longrightarrow> c_id c = cid \<and> cid < m_next_id st"

text \<open>
  @{const inv_badge_unique} allows a badge on several capabilities if they descend from the same
  child of the original. Every capability in the C monitor is itself such a child.
\<close>

lemma badge_owner_flat:
  assumes wf: "wf_state st" and uniq: "inv_badge_unique st"
    and flat: "\<And>cid c. m_caps st cid = Some c \<Longrightarrow> c_holder c \<noteq> monitor_pd \<Longrightarrow>
      c_parent c = m_originals st (c_obj c)"
  shows "badge_owner st"
  unfolding badge_owner_def
proof (intro allI impI, elim conjE)
  fix cid1 c1 cid2 c2 b
  assume c: "m_caps st cid1 = Some c1" "m_caps st cid2 = Some c2" "c_obj c1 = c_obj c2"
    "c_badge c1 = Some b" "c_badge c2 = Some b"
  have root: "a = root"
    if d: "descends st a root" and r: "m_caps st root = Some r" "c_parent r = Some orig"
      and orig: "m_originals st x = Some orig" for a root r orig x
    using d
  proof cases
    case (descends_step c' pid)
    have mon: "c_parent q = None" if "m_originals st y = Some p" "m_caps st p = Some q" for y p q
    proof -
      have "m_objects st y \<noteq> None" using wf that(1) unfolding wf_state_parts by blast
      then obtain ob where "m_objects st y = Some ob" by blast
      from wf_objD[OF wf this] show ?thesis using that by (auto simp: wf_obj_def is_original_def)
    qed
    have "c_holder c' \<noteq> monitor_pd" using cap_monitor[OF wf descends_step(1)] descends_step(2) by simp
    then have p: "m_originals st (c_obj c') = Some pid" using flat[OF descends_step(1)] descends_step(2) by simp
    from descends_step(3) have False
    proof cases
      case (descends_refl q)
      then show ?thesis using mon[OF p, of q] r by simp
    next
      case (descends_step q pid')
      then show ?thesis using mon[OF p, of q] by simp
    qed
    then show ?thesis ..
  qed simp
  from uniq c have "cid1 = cid2 \<or> same_subtree st (c_obj c1) cid1 cid2"
    unfolding inv_badge_unique_def by blast
  then show "cid1 = cid2" unfolding same_subtree_def using root by metis
qed

lemma badge_ownerD:
  "badge_owner st \<Longrightarrow> m_caps st cid1 = Some c1 \<Longrightarrow> m_caps st cid2 = Some c2 \<Longrightarrow> c_obj c1 = c_obj c2 \<Longrightarrow>
   c_badge c1 = Some b \<Longrightarrow> c_badge c2 = Some b \<Longrightarrow> cid1 = cid2"
  unfolding badge_owner_def by blast

lemma caps_namedD:
  assumes "caps_named st"
  shows "m_caps st cid = Some c \<Longrightarrow> c_id c = cid"
    and "bounded st"
  using assms unfolding caps_named_def bounded_def by blast+

lemma slot_order_unique:
  assumes "slot_order st" "m_caps st cid1 = Some c1" "m_caps st cid2 = Some c2"
    "c_holder c1 = c_holder c2" "c_holder c1 \<noteq> monitor_pd" "c_slot c1 = c_slot c2"
  shows "cid1 = cid2"
proof (rule ccontr)
  assume "cid1 \<noteq> cid2"
  then have "cid1 < cid2 \<or> cid2 < cid1" by linarith
  then show False using assms unfolding slot_order_def by (metis less_irrefl)
qed

lemma names_cong:
  assumes "m_caps t = m_caps s" "m_next_id t = m_next_id s"
  shows "caps_named t = caps_named s" "badge_owner t = badge_owner s" "slot_order t = slot_order s"
  by (simp_all only: caps_named_def badge_owner_def slot_order_def assms)

text \<open>These properties depend only on what each capability names.\<close>

definition names_eq :: "cap \<Rightarrow> cap \<Rightarrow> bool" where
  "names_eq c c' \<equiv> c_id c' = c_id c \<and> c_slot c' = c_slot c \<and> c_holder c' = c_holder c \<and>
    c_obj c' = c_obj c \<and> c_badge c' = c_badge c \<and> c_parent c' = c_parent c"

lemma names_eqD:
  assumes "names_eq c c'"
  shows "c_id c = c_id c'" "c_slot c = c_slot c'" "c_holder c = c_holder c'" "c_obj c = c_obj c'"
    "c_badge c = c_badge c'" "c_parent c = c_parent c'"
  using assms by (simp_all add: names_eq_def)

lemma names_kept:
  assumes caps: "\<And>cid c'. m_caps st' cid = Some c' \<Longrightarrow> \<exists>c. m_caps st cid = Some c \<and> names_eq c c'"
    and next_id: "m_next_id st' = m_next_id st"
  shows "caps_named st \<Longrightarrow> caps_named st'"
    and "badge_owner st \<Longrightarrow> badge_owner st'"
    and "slot_order st \<Longrightarrow> slot_order st'"
proof -
  show "caps_named st'" if "caps_named st"
    unfolding caps_named_def
  proof (intro allI impI)
    fix cid c' assume "m_caps st' cid = Some c'"
    from caps[OF this] show "c_id c' = cid \<and> cid < m_next_id st'"
      using that next_id by (auto simp: caps_named_def names_eq_def)
  qed
  show "badge_owner st'" if "badge_owner st"
    unfolding badge_owner_def
  proof (intro allI impI, elim conjE)
    fix i1 c1 i2 c2 b
    assume c: "m_caps st' i1 = Some c1" "m_caps st' i2 = Some c2" "c_obj c1 = c_obj c2"
      "c_badge c1 = Some b" "c_badge c2 = Some b"
    obtain d1 d2 where d: "m_caps st i1 = Some d1" "names_eq d1 c1" "m_caps st i2 = Some d2" "names_eq d2 c2"
      using caps[OF c(1)] caps[OF c(2)] by blast
    show "i1 = i2"
      by (rule badge_ownerD[OF that d(1,3)]) (simp_all only: names_eqD[OF d(2)] names_eqD[OF d(4)] c(3-5))
  qed
  show "slot_order st'" if so: "slot_order st"
    unfolding slot_order_def
  proof (intro allI impI, elim conjE)
    fix i1 c1 i2 c2
    assume c: "m_caps st' i1 = Some c1" "m_caps st' i2 = Some c2" "c_holder c1 = c_holder c2"
      "c_holder c1 \<noteq> monitor_pd"
    obtain d1 d2 where d: "m_caps st i1 = Some d1" "names_eq d1 c1" "m_caps st i2 = Some d2" "names_eq d2 c2"
      using caps[OF c(1)] caps[OF c(2)] by blast
    note e = names_eqD[OF d(2)] names_eqD[OF d(4)]
    have "c_holder d1 = c_holder d2" "c_holder d1 \<noteq> monitor_pd"
      using c(4) by (simp_all only: e c(3) not_False_eq_True)
    then have "i1 < i2 \<longleftrightarrow> c_slot d1 < c_slot d2"
      using so d(1,3) unfolding slot_order_def by blast
    then show "i1 < i2 \<longleftrightarrow> c_slot c1 < c_slot c2" by (simp only: e)
  qed
qed

section \<open>Cutting a set of capabilities\<close>

definition cut_hits :: "cap_id set \<Rightarrow> monitor_state \<Rightarrow> obj_id \<Rightarrow> right \<Rightarrow> badge \<Rightarrow> bool" where
  "cut_hits H st oid r b \<equiv>
    \<exists>cid \<in> H. \<exists>c. m_caps st cid = Some c \<and> c_obj c = oid \<and> c_badge c = Some b \<and> r \<in> c_rights c"

definition cut_one :: "cap \<Rightarrow> cap" where
  "cut_one c = c\<lparr>c_rights := c_rights c - {Write, Call}\<rparr>"

lemma cut_one_fields [simp]:
  "c_id (cut_one c) = c_id c" "c_slot (cut_one c) = c_slot c" "c_holder (cut_one c) = c_holder c"
  "c_obj (cut_one c) = c_obj c" "c_issued (cut_one c) = c_issued c" "c_badge (cut_one c) = c_badge c"
  "c_parent (cut_one c) = c_parent c" "c_rights (cut_one c) = c_rights c - {Write, Call}"
  by (simp_all add: cut_one_def)

lemma cut_one_none: "Write \<notin> c_rights c \<Longrightarrow> Call \<notin> c_rights c \<Longrightarrow> cut_one c = c"
  by (cases c) (simp add: cut_one_def)

text \<open>
  Every capability in \<open>H\<close> loses \<open>write\<close> and \<open>call\<close>, and its messages are dropped. The order in
  which the capabilities are taken does not matter, so the C loop over one domain's slots and the
  abstract fold over all identifiers can both be compared with this.
\<close>

definition cut_set :: "cap_id set \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "cut_set H st = st\<lparr>
    m_caps := \<lambda>cid. map_option (\<lambda>c. if cid \<in> H then cut_one c else c) (m_caps st cid),
    m_objects := \<lambda>oid. map_option (\<lambda>ob. ob\<lparr>
        o_queue := filter (\<lambda>(b, _, _). \<not> cut_hits H st oid Write b) (o_queue ob),
        o_inflight := filter (\<lambda>(b, _, _). \<not> cut_hits H st oid Call b) (o_inflight ob)\<rparr>)
      (m_objects st oid)\<rparr>"

lemma cut_set_fields [simp]:
  "m_pds (cut_set H st) = m_pds st" "m_originals (cut_set H st) = m_originals st"
  "m_next_id (cut_set H st) = m_next_id st"
  "m_caps (cut_set H st) cid = map_option (\<lambda>c. if cid \<in> H then cut_one c else c) (m_caps st cid)"
  by (simp_all add: cut_set_def)

lemma cut_set_empty [simp]: "cut_set {} st = st"
  by (simp add: cut_set_def cut_hits_def case_prod_unfold option.map_ident)

lemma cut_set_names:
  "caps_named st \<Longrightarrow> caps_named (cut_set H st)"
  "badge_owner st \<Longrightarrow> badge_owner (cut_set H st)"
  "slot_order st \<Longrightarrow> slot_order (cut_set H st)"
proof -
  have kept: "\<exists>c. m_caps st cid = Some c \<and> names_eq c c'" if "m_caps (cut_set H st) cid = Some c'" for cid c'
    using that by (cases "m_caps st cid") (auto simp: names_eq_def)
  note k = names_kept[where st=st and st'="cut_set H st", OF kept cut_set_fields(3)]
  show "caps_named st \<Longrightarrow> caps_named (cut_set H st)" by (rule k(1))
  show "badge_owner st \<Longrightarrow> badge_owner (cut_set H st)" by (rule k(2))
  show "slot_order st \<Longrightarrow> slot_order (cut_set H st)" by (rule k(3))
qed

lemma cut_set_cong:
  assumes "\<And>cid c. m_caps st cid = Some c \<Longrightarrow> Write \<in> c_rights c \<or> Call \<in> c_rights c \<Longrightarrow> cid \<in> H \<longleftrightarrow> cid \<in> H'"
  shows "cut_set H st = cut_set H' st"
proof -
  have hits: "cut_hits H st oid r b = cut_hits H' st oid r b" if "r = Write \<or> r = Call" for oid r b
    using assms that unfolding cut_hits_def by blast
  have caps: "map_option (\<lambda>c. if cid \<in> H then cut_one c else c) (m_caps st cid) =
      map_option (\<lambda>c. if cid \<in> H' then cut_one c else c) (m_caps st cid)" for cid
  proof (cases "m_caps st cid")
    case (Some c)
    then show ?thesis using assms[OF Some] cut_one_none[of c]
      by (cases "Write \<in> c_rights c \<or> Call \<in> c_rights c") simp_all
  qed simp
  show ?thesis unfolding cut_set_def by (simp add: hits caps)
qed

lemma cut_set_queue_has_write:
  assumes named: "caps_named st" and queue: "queue_has_write st"
  shows "queue_has_write (cut_set H st)"
  unfolding queue_has_write_def
proof (intro allI impI, elim conjE)
  fix oid ob b sender dat
  assume ob: "m_objects (cut_set H st) oid = Some ob" and msg: "(b, sender, dat) \<in> set (o_queue ob)"
  then obtain ob0 where ob0: "m_objects st oid = Some ob0" "(b, sender, dat) \<in> set (o_queue ob0)"
    and miss: "\<not> cut_hits H st oid Write b"
    by (auto simp: cut_set_def)
  then have "has_badge_right st oid b Write" using queue unfolding queue_has_write_def by blast
  then obtain cid c where c: "m_caps st cid = Some c" "c_obj c = oid" "c_badge c = Some b" "Write \<in> c_rights c"
    unfolding has_badge_right_iff[OF caps_namedD(2)[OF named]] by blast
  moreover have "cid \<notin> H" using miss c unfolding cut_hits_def by blast
  ultimately show "has_badge_right (cut_set H st) oid b Write"
    unfolding has_badge_right_iff[OF caps_namedD(2)[OF cut_set_names(1)[OF named]]]
    by (intro exI[of _ cid] exI[of _ c]) simp
qed

text \<open>One step of clean-up at a tool server, once no capability with the badge has the right.\<close>

lemma cleanup_one_endpoint:
  assumes ob: "m_objects st (c_obj v) = Some ob" "o_kind ob \<notin> {Buffer, Store}" and b: "c_badge v = Some b"
    and gone: "\<And>r. r \<in> removed \<Longrightarrow> r = Write \<or> r = Call \<Longrightarrow> \<not> has_badge_right st (c_obj v) b r"
  shows "cleanup_one v removed st = st\<lparr>m_objects := (m_objects st)(c_obj v \<mapsto> ob\<lparr>
      o_queue := if Write \<in> removed then filter (\<lambda>(b', _, _). b' \<noteq> b) (o_queue ob) else o_queue ob,
      o_inflight := if Call \<in> removed then filter (\<lambda>(b', _, _). b' \<noteq> b) (o_inflight ob) else o_inflight ob\<rparr>)\<rparr>"
proof -
  have "o_kind ob = Tool \<or> o_kind ob = Sanitiser" using ob(2) by (cases "o_kind ob") simp_all
  moreover have "st\<lparr>m_objects := (m_objects st)(c_obj v \<mapsto> ob)\<rparr> = st" using ob(1) by (simp add: fun_upd_idem)
  ultimately show ?thesis using ob b gone unfolding cleanup_one_def Let_def by auto
qed

lemma cut_cap_step:
  assumes named: "caps_named st" and owner: "badge_owner st"
    and c: "m_caps st cid = Some c" "cid \<notin> H"
    and ob: "m_objects st (c_obj c) = Some ob" "o_kind ob \<notin> {Buffer, Store}" and b: "c_badge c = Some b"
  shows "cut_cap c (cut_set H st) = cut_set (insert cid H) st"
proof -
  let ?v = "cut_set H st"
  let ?w = "?v\<lparr>m_caps := (m_caps ?v)(cid \<mapsto> cut_one c)\<rparr>"
  have id: "c_id c = cid" using caps_namedD(1)[OF named c(1)] .
  have caps: "m_caps ?w = m_caps (cut_set (insert cid H) st)" using c by (auto simp: fun_eq_iff)
  have w: "caps_named ?w" "badge_owner ?w"
    using cut_set_names(1)[OF named] cut_set_names(2)[OF owner] names_cong(1,2)[OF caps] by simp_all
  have gone: "\<not> has_badge_right ?w (c_obj c) b r" if "r = Write \<or> r = Call" for r
  proof
    assume "has_badge_right ?w (c_obj c) b r"
    then obtain i d where d: "m_caps ?w i = Some d" "c_obj d = c_obj c" "c_badge d = Some b" "r \<in> c_rights d"
      unfolding has_badge_right_iff[OF caps_namedD(2)[OF w(1)]] by blast
    have e: "m_caps ?w cid = Some (cut_one c)" by simp
    have "i = cid"
      by (rule badge_ownerD[OF w(2) d(1) e]) (simp_all only: cut_one_fields d(2,3) b)
    then have "d = cut_one c" using d(1) e by (simp only: option.inject)
    then show False using d(4) that by auto
  qed
  obtain ob' where ob': "m_objects ?w (c_obj c) = Some ob'"
      "ob' = ob\<lparr>o_queue := filter (\<lambda>(b, _, _). \<not> cut_hits H st (c_obj c) Write b) (o_queue ob),
        o_inflight := filter (\<lambda>(b, _, _). \<not> cut_hits H st (c_obj c) Call b) (o_inflight ob)\<rparr>"
    using ob(1) by (simp add: cut_set_def)
  have hits: "cut_hits (insert cid H) st oid r x \<longleftrightarrow>
      cut_hits H st oid r x \<or> (oid = c_obj c \<and> x = b \<and> r \<in> c_rights c)" for oid r x
    using c(1) b unfolding cut_hits_def by auto
  have "cut_cap c ?v = cleanup_one (cut_one c) (c_rights c \<inter> {Write, Call}) ?w"
    unfolding cut_cap_def Let_def id cut_one_def ..
  also have "\<dots> = ?w\<lparr>m_objects := (m_objects ?w)(c_obj c \<mapsto> ob'\<lparr>
      o_queue := if Write \<in> c_rights c then filter (\<lambda>(b', _, _). b' \<noteq> b) (o_queue ob') else o_queue ob',
      o_inflight := if Call \<in> c_rights c then filter (\<lambda>(b', _, _). b' \<noteq> b) (o_inflight ob') else o_inflight ob'\<rparr>)\<rparr>"
    using cleanup_one_endpoint[of ?w "cut_one c" ob' b "c_rights c \<inter> {Write, Call}"] ob' ob(2) b gone by simp
  also have "\<dots> = cut_set (insert cid H) st"
  proof -
    have objs: "(m_objects ?w)(c_obj c \<mapsto> ob'\<lparr>
        o_queue := if Write \<in> c_rights c then filter (\<lambda>(b', _, _). b' \<noteq> b) (o_queue ob') else o_queue ob',
        o_inflight := if Call \<in> c_rights c then filter (\<lambda>(b', _, _). b' \<noteq> b) (o_inflight ob') else o_inflight ob'\<rparr>) =
      m_objects (cut_set (insert cid H) st)"
    proof (rule ext)
      fix x
      show "((m_objects ?w)(c_obj c \<mapsto> ob'\<lparr>
        o_queue := if Write \<in> c_rights c then filter (\<lambda>(b', _, _). b' \<noteq> b) (o_queue ob') else o_queue ob',
        o_inflight := if Call \<in> c_rights c then filter (\<lambda>(b', _, _). b' \<noteq> b) (o_inflight ob') else o_inflight ob'\<rparr>)) x =
        m_objects (cut_set (insert cid H) st) x"
        using ob(1) unfolding ob'(2)
        by (cases "x = c_obj c") (auto simp: cut_set_def hits case_prod_unfold intro!: filter_cong)
    qed
    show ?thesis unfolding objs using caps by (simp add: cut_set_def)
  qed
  finally show ?thesis .
qed

section \<open>Leaving a server is such a cut\<close>

lemma cleanup_fold:
  assumes named: "caps_named t1" and L: "\<And>c. c \<in> set L \<Longrightarrow>
      \<exists>ob. m_objects u (c_obj c) = Some ob \<and> o_kind ob \<notin> {Buffer, Store}"
    and gone: "\<And>c b r. c \<in> set L \<Longrightarrow> c_badge c = Some b \<Longrightarrow> r = Write \<or> r = Call \<Longrightarrow> \<not> has_badge_right t1 (c_obj c) b r"
    and same: "m_caps u = m_caps t1" "m_next_id u = m_next_id t1"
  shows "fold (\<lambda>c st. cleanup_one c (c_rights c \<inter> {Write, Call}) st) L u =
    u\<lparr>m_objects := \<lambda>oid. map_option (\<lambda>ob. ob\<lparr>
        o_queue := filter (\<lambda>(b, _, _). \<not> (\<exists>c \<in> set L. c_obj c = oid \<and> c_badge c = Some b \<and> Write \<in> c_rights c)) (o_queue ob),
        o_inflight := filter (\<lambda>(b, _, _). \<not> (\<exists>c \<in> set L. c_obj c = oid \<and> c_badge c = Some b \<and> Call \<in> c_rights c)) (o_inflight ob)\<rparr>)
      (m_objects u oid)\<rparr>"
  using L gone same
proof (induction L arbitrary: u)
  case Nil
  show ?case by (simp add: case_prod_unfold option.map_ident)
next
  case (Cons c L)
  let ?R = "c_rights c \<inter> {Write, Call}"
  let ?u = "cleanup_one c ?R u"
  obtain ob where ob: "m_objects u (c_obj c) = Some ob" "o_kind ob \<notin> {Buffer, Store}"
    using Cons.prems(1)[of c] by auto
  have u: "?u = u\<lparr>m_objects := (m_objects u)(c_obj c \<mapsto> ob\<lparr>
      o_queue := filter (\<lambda>(b, _, _). \<not> (c_badge c = Some b \<and> Write \<in> c_rights c)) (o_queue ob),
      o_inflight := filter (\<lambda>(b, _, _). \<not> (c_badge c = Some b \<and> Call \<in> c_rights c)) (o_inflight ob)\<rparr>)\<rparr>"
  proof (cases "c_badge c")
    case None
    then have "?u = u" using ob by (auto simp: cleanup_one_def Let_def)
    then show ?thesis using None ob(1) by (simp add: case_prod_unfold fun_upd_idem)
  next
    case (Some b)
    have "\<not> has_badge_right u (c_obj c) b r" if "r = Write \<or> r = Call" for r
      using Cons.prems(2)[of c b r] Some that has_badge_cong[OF Cons.prems(3,4)] by simp
    then have eq: "?u = u\<lparr>m_objects := (m_objects u)(c_obj c \<mapsto> ob\<lparr>
        o_queue := if Write \<in> ?R then filter (\<lambda>(b', _, _). b' \<noteq> b) (o_queue ob) else o_queue ob,
        o_inflight := if Call \<in> ?R then filter (\<lambda>(b', _, _). b' \<noteq> b) (o_inflight ob) else o_inflight ob\<rparr>)\<rparr>"
      by (intro cleanup_one_endpoint[OF ob Some]) auto
    show ?thesis unfolding eq
      by (cases "Write \<in> c_rights c"; cases "Call \<in> c_rights c")
        (simp_all add: Some eq_commute[of b] case_prod_unfold)
  qed
  have objs: "\<exists>ob'. m_objects ?u (c_obj d) = Some ob' \<and> o_kind ob' \<notin> {Buffer, Store}" if "d \<in> set L" for d
    using Cons.prems(1)[of d] that ob unfolding u by auto
  have IH: "fold (\<lambda>c st. cleanup_one c (c_rights c \<inter> {Write, Call}) st) L ?u =
    ?u\<lparr>m_objects := \<lambda>oid. map_option (\<lambda>ob. ob\<lparr>
        o_queue := filter (\<lambda>(b, _, _). \<not> (\<exists>c \<in> set L. c_obj c = oid \<and> c_badge c = Some b \<and> Write \<in> c_rights c)) (o_queue ob),
        o_inflight := filter (\<lambda>(b, _, _). \<not> (\<exists>c \<in> set L. c_obj c = oid \<and> c_badge c = Some b \<and> Call \<in> c_rights c)) (o_inflight ob)\<rparr>)
      (m_objects ?u oid)\<rparr>"
    by (rule Cons.IH) (use objs Cons.prems in auto)
  show ?case
    unfolding fold_Cons comp_apply IH unfolding u
    using ob(1)
    by (auto simp: fun_eq_iff case_prod_unfold option.map_comp comp_def intro!: arg_cong[where f="\<lambda>f. u\<lparr>m_objects := f\<rparr>"] map_option_cong filter_cong)
qed

lemma leave_servers_cut_set:
  assumes named: "caps_named t" and owner: "badge_owner t"
  shows "leave_servers s t = cut_set {cid. \<exists>c. m_caps t cid = Some c \<and> cut_off s t c} t"
    (is "_ = cut_set ?H t")
proof -
  let ?L = "filter (cut_off s t) (live_caps t)"
  let ?f = "\<lambda>c. if cut_off s t c then c\<lparr>c_rights := c_rights c - {Write, Call}\<rparr> else c"
  let ?t1 = "map_caps ?f t"
  have L: "c \<in> set ?L \<longleftrightarrow> (\<exists>cid \<in> ?H. m_caps t cid = Some c)" for c
    using set_live_caps[OF caps_namedD(2)[OF named]] by auto
  have caps: "m_caps ?t1 = m_caps (cut_set ?H t)"
  proof (rule ext)
    fix cid show "m_caps ?t1 cid = m_caps (cut_set ?H t) cid"
      by (cases "m_caps t cid") (simp_all add: map_caps_def cut_one_def)
  qed
  have t1: "m_objects ?t1 = m_objects t" "m_next_id ?t1 = m_next_id t" by (simp_all add: map_caps_def)
  have named1: "caps_named ?t1" and owner1: "badge_owner ?t1"
    using cut_set_names(1)[OF named] cut_set_names(2)[OF owner] names_cong(1,2)[OF caps] t1 by simp_all
  have kind: "\<exists>ob. m_objects ?t1 (c_obj c) = Some ob \<and> o_kind ob \<notin> {Buffer, Store}" if "c \<in> set ?L" for c
    using that unfolding t1 by (auto simp: cut_off_def split: option.splits)
  have gone: "\<not> has_badge_right ?t1 (c_obj c) b r"
    if c: "c \<in> set ?L" "c_badge c = Some b" and r: "r = Write \<or> r = Call" for c b r
  proof
    assume "has_badge_right ?t1 (c_obj c) b r"
    then obtain i d where d: "m_caps ?t1 i = Some d" "c_obj d = c_obj c" "c_badge d = Some b" "r \<in> c_rights d"
      unfolding has_badge_right_iff[OF caps_namedD(2)[OF named1]] by blast
    obtain cid where cid: "cid \<in> ?H" "m_caps t cid = Some c" using L c(1) by blast
    then have e: "m_caps ?t1 cid = Some (cut_one c)" unfolding caps by simp
    have "i = cid"
      by (rule badge_ownerD[OF owner1 d(1) e]) (simp_all only: cut_one_fields d(2,3) c(2))
    then have "d = cut_one c" using d(1) e by (simp only: option.inject)
    then show False using d(4) r by auto
  qed
  have hits: "(\<exists>c \<in> set ?L. c_obj c = oid \<and> c_badge c = Some b \<and> r \<in> c_rights c) \<longleftrightarrow> cut_hits ?H t oid r b" for oid b r
    unfolding cut_hits_def using L by blast
  have "leave_servers s t = fold (\<lambda>c st. cleanup_one c (c_rights c \<inter> {Write, Call}) st) ?L ?t1"
    by (simp add: leave_servers_def Let_def)
  also have "\<dots> = ?t1\<lparr>m_objects := \<lambda>oid. map_option (\<lambda>ob. ob\<lparr>
        o_queue := filter (\<lambda>(b, _, _). \<not> cut_hits ?H t oid Write b) (o_queue ob),
        o_inflight := filter (\<lambda>(b, _, _). \<not> cut_hits ?H t oid Call b) (o_inflight ob)\<rparr>) (m_objects t oid)\<rparr>"
    using cleanup_fold[OF named1 kind gone refl refl, of ?L] unfolding hits t1 by blast
  also have "\<dots> = cut_set ?H t"
    using caps by (simp add: cut_set_def map_caps_def)
  finally show ?thesis .
qed

text \<open>The endpoints of one server that a domain holds in its first \<open>n\<close> slots, or in any slot.\<close>

definition endpoint_of :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> pd_id \<Rightarrow> cap \<Rightarrow> bool" where
  "endpoint_of st pd srv c \<equiv> c_holder c = pd \<and>
    (\<exists>ob. m_objects st (c_obj c) = Some ob \<and> o_kind ob \<notin> {Buffer, Store} \<and> o_server ob = Some srv)"

definition endpoints_upto :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> pd_id \<Rightarrow> nat \<Rightarrow> cap_id set" where
  "endpoints_upto st pd srv n = {cid. \<exists>c. m_caps st cid = Some c \<and> endpoint_of st pd srv c \<and> c_slot c \<le> n}"

definition endpoints_of :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> pd_id \<Rightarrow> cap_id set" where
  "endpoints_of st pd srv = {cid. \<exists>c. m_caps st cid = Some c \<and> endpoint_of st pd srv c}"

lemma leave_servers_one:
  assumes "caps_named t" "badge_owner t"
    and one: "\<And>p q. lost_buffer s t p q \<longleftrightarrow> p = pd \<and> q = srv"
  shows "leave_servers s t = cut_set (endpoints_of t pd srv) t"
proof -
  have mem: "k = Tool \<or> k = Sanitiser \<longleftrightarrow> k \<notin> {Buffer, Store}" for k by (cases k) simp_all
  have "cut_off s t c \<longleftrightarrow> endpoint_of t pd srv c" for c
    unfolding cut_off_def endpoint_of_def one mem by (auto split: option.splits)
  then show ?thesis
    unfolding leave_servers_cut_set[OF assms(1,2)] endpoints_of_def by simp
qed

section \<open>Clean-up keeps the names and restores the rule on queued messages\<close>

lemma cleanup_one_names:
  "caps_named st \<Longrightarrow> caps_named (cleanup_one v r st)"
  "badge_owner st \<Longrightarrow> badge_owner (cleanup_one v r st)"
  "slot_order st \<Longrightarrow> slot_order (cleanup_one v r st)"
  using names_cong[where t="cleanup_one v r st" and s=st] by simp_all

lemma cleanup_one_queue_has_write:
  assumes queue: "\<And>oid ob b sender dat. m_objects st oid = Some ob \<Longrightarrow> (b, sender, dat) \<in> set (o_queue ob) \<Longrightarrow>
      has_badge_right st oid b Write \<or>
      (oid = c_obj v \<and> c_badge v = Some b \<and> Write \<in> removed \<and> o_kind ob \<notin> {Buffer, Store})"
  shows "queue_has_write (cleanup_one v removed st)"
  unfolding queue_has_write_def
proof (intro allI impI, elim conjE)
  fix oid ob b sender dat
  assume ob: "m_objects (cleanup_one v removed st) oid = Some ob" and msg: "(b, sender, dat) \<in> set (o_queue ob)"
  have right: "has_badge_right (cleanup_one v removed st) = has_badge_right st" by (rule has_badge_cong) simp_all
  obtain ob0 where ob0: "m_objects st oid = Some ob0" "(b, sender, dat) \<in> set (o_queue ob0)"
    and dropped: "\<not> (oid = c_obj v \<and> c_badge v = Some b \<and> Write \<in> removed \<and> o_kind ob0 \<notin> {Buffer, Store} \<and>
      \<not> has_badge_right st oid b Write)"
  proof (cases "m_objects st (c_obj v)")
    case None
    then have "cleanup_one v removed st = st" by (simp add: cleanup_one_def)
    then show ?thesis using that ob msg None by fastforce
  next
    case (Some o1)
    show ?thesis
    proof (cases "oid = c_obj v")
      case False
      then have "m_objects st oid = Some ob"
        using ob Some by (auto simp: cleanup_one_def Let_def split: option.splits if_split_asm)
      then show ?thesis using that msg False by blast
    next
      case True
      have "(b, sender, dat) \<in> set (o_queue o1) \<and> \<not> (c_badge v = Some b \<and> Write \<in> removed \<and>
          o_kind o1 \<notin> {Buffer, Store} \<and> \<not> has_badge_right st oid b Write)"
        using ob msg Some unfolding True
        by (cases "o_kind o1"; cases "c_badge v")
          (auto simp: cleanup_one_def Let_def split: if_split_asm)
      then show ?thesis using that[of o1] Some True by blast
    qed
  qed
  show "has_badge_right (cleanup_one v removed st) oid b Write"
    unfolding right using queue[OF ob0] dropped by blast
qed

section \<open>What the loss of one capability's rights leads to\<close>

text \<open>
  A state \<open>st\<close> that differs from \<open>s0\<close> in one capability, which has lost the rights \<open>R\<close> or is gone.
\<close>

definition one_loss :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> cap_id \<Rightarrow> cap \<Rightarrow> right set \<Rightarrow> bool" where
  "one_loss s0 st cid c R \<equiv>
    m_caps s0 cid = Some c \<and> c_holder c \<noteq> monitor_pd \<and> R \<subseteq> c_rights c \<and>
    (\<exists>new. st = s0\<lparr>m_caps := (m_caps s0)(cid := new)\<rparr> \<and>
      (case new of None \<Rightarrow> R = c_rights c
       | Some c' \<Rightarrow> names_eq c c' \<and> c_rights c' = c_rights c - R))"

lemma one_lossD:
  assumes "one_loss s0 st cid c R"
  shows "m_caps s0 cid = Some c" "c_holder c \<noteq> monitor_pd" "R \<subseteq> c_rights c"
    and "m_objects st = m_objects s0" "m_next_id st = m_next_id s0"
    and "i \<noteq> cid \<Longrightarrow> m_caps st i = m_caps s0 i"
    and "m_caps st cid = Some c' \<Longrightarrow> names_eq c c' \<and> c_rights c' = c_rights c - R"
    and "r \<in> c_rights c \<Longrightarrow> r \<notin> R \<Longrightarrow> \<exists>c'. m_caps st cid = Some c' \<and> names_eq c c' \<and> r \<in> c_rights c'"
  using assms unfolding one_loss_def by (auto split: option.splits)

lemma one_loss_names:
  assumes loss: "one_loss s0 st cid c R"
  shows "caps_named s0 \<Longrightarrow> caps_named st" and "badge_owner s0 \<Longrightarrow> badge_owner st"
proof -
  have kept: "\<exists>d. m_caps s0 i = Some d \<and> names_eq d c'" if "m_caps st i = Some c'" for i c'
  proof (cases "i = cid")
    case True
    then show ?thesis using one_lossD(1,7)[OF loss] that by blast
  next
    case False
    then have "m_caps s0 i = Some c'" using one_lossD(6)[OF loss] that by simp
    then show ?thesis by (auto simp: names_eq_def)
  qed
  note k = names_kept[where st=s0 and st'=st, OF kept one_lossD(5)[OF loss]]
  show "caps_named s0 \<Longrightarrow> caps_named st" by (rule k(1))
  show "badge_owner s0 \<Longrightarrow> badge_owner st" by (rule k(2))
qed

lemma one_loss_gone:
  assumes loss: "one_loss s0 st cid c R" and named: "caps_named s0" and owner: "badge_owner s0"
    and b: "c_badge c = Some b" and r: "r \<in> R"
  shows "\<not> has_badge_right st (c_obj c) b r"
proof
  assume "has_badge_right st (c_obj c) b r"
  then obtain i d where d: "m_caps st i = Some d" "c_obj d = c_obj c" "c_badge d = Some b" "r \<in> c_rights d"
    unfolding has_badge_right_iff[OF caps_namedD(2)[OF one_loss_names(1)[OF loss named]]] by blast
  show False
  proof (cases "i = cid")
    case True
    then show False using one_lossD(7)[OF loss, of d] d(1,4) r by simp
  next
    case False
    then have "m_caps s0 i = Some d" using one_lossD(6)[OF loss] d(1) by simp
    then have "i = cid" by (rule badge_ownerD[OF owner _ one_lossD(1)[OF loss]]) (simp_all only: d(2,3) b)
    then show False using False by blast
  qed
qed

lemma one_loss_right:
  assumes loss: "one_loss s0 st cid c R" and named: "caps_named s0"
    and right: "has_badge_right s0 oid b r"
  shows "has_badge_right st oid b r \<or> (oid = c_obj c \<and> c_badge c = Some b \<and> r \<in> R)"
proof -
  note st = has_badge_right_iff[OF caps_namedD(2)[OF one_loss_names(1)[OF loss named]]]
  obtain i d where d: "m_caps s0 i = Some d" "c_obj d = oid" "c_badge d = Some b" "r \<in> c_rights d"
    using right unfolding has_badge_right_iff[OF caps_namedD(2)[OF named]] by blast
  show ?thesis
  proof (cases "i = cid \<and> r \<in> R")
    case True
    then show ?thesis using d one_lossD(1)[OF loss] by simp
  next
    case False
    have "\<exists>d'. m_caps st i = Some d' \<and> names_eq d d' \<and> r \<in> c_rights d'"
    proof (cases "i = cid")
      case True
      then have "d = c" using d(1) one_lossD(1)[OF loss] by simp
      then show ?thesis using one_lossD(8)[OF loss, of r] True False d(4) by simp
    next
      case other: False
      then show ?thesis using one_lossD(6)[OF loss other] d(1,4) by (simp add: names_eq_def)
    qed
    then show ?thesis unfolding st using d(2,3) names_eqD by metis
  qed
qed

text \<open>No message is left behind with a badge that never had \<open>write\<close>.\<close>

lemma one_loss_no_messages:
  assumes loss: "one_loss s0 st cid c R" and named: "caps_named s0" and owner: "badge_owner s0"
    and queue: "queue_has_write s0" and b: "c_badge c = Some b" and w: "Write \<notin> c_rights c"
    and ob: "m_objects st (c_obj c) = Some ob"
  shows "b \<notin> fst ` set (o_queue ob)"
proof
  assume "b \<in> fst ` set (o_queue ob)"
  then obtain sender dat where "(b, sender, dat) \<in> set (o_queue ob)" by force
  then have "has_badge_right s0 (c_obj c) b Write"
    using queue ob one_lossD(4)[OF loss] unfolding queue_has_write_def by metis
  then obtain i d where d: "m_caps s0 i = Some d" "c_obj d = c_obj c" "c_badge d = Some b" "Write \<in> c_rights d"
    unfolding has_badge_right_iff[OF caps_namedD(2)[OF named]] by blast
  have "i = cid"
    by (rule badge_ownerD[OF owner d(1) one_lossD(1)[OF loss]]) (simp_all only: d(2,3) b)
  then show False using d(1,4) one_lossD(1)[OF loss] w by simp
qed

lemma one_loss_lost_buffer:
  assumes loss: "one_loss s0 st cid c R" and named: "caps_named s0"
    and ob: "m_objects st (c_obj c) = Some ob"
  shows "lost_buffer s0 st p q \<longleftrightarrow>
    o_kind ob = Buffer \<and> (Read \<in> R \<or> Write \<in> R) \<and> \<not> has_rw_cap st (c_holder c) (c_obj c) \<and>
    p = c_holder c \<and> o_server ob = Some q \<and> p \<noteq> q" (is "?L \<longleftrightarrow> ?R")
proof
  note rw = has_rw_cap_iff[OF caps_namedD(2)[OF one_loss_names(1)[OF loss named]]]
  have obs: "m_objects s0 (c_obj c) = Some ob" using ob one_lossD(4)[OF loss] by simp
  note live = set_live_caps[OF caps_namedD(2)[OF named]]
  show ?R if ?L
  proof -
    obtain d where d: "d \<in> set (live_caps s0)" "c_holder d = p" "Read \<in> c_rights d \<or> Write \<in> c_rights d"
      "\<not> has_rw_cap st p (c_obj d)" "p \<noteq> q"
      and srv: "case m_objects s0 (c_obj d) of None \<Rightarrow> False
        | Some obj \<Rightarrow> o_kind obj = Buffer \<and> o_server obj = Some q"
      using \<open>?L\<close> unfolding lost_buffer_def by blast
    obtain i where i: "m_caps s0 i = Some d" using d(1) live by blast
    have "i = cid"
    proof (rule ccontr)
      assume "i \<noteq> cid"
      then have "m_caps st i = Some d" using one_lossD(6)[OF loss] i by simp
      then show False using d(2-4) unfolding rw by blast
    qed
    then have dc: "d = c" using i one_lossD(1)[OF loss] by simp
    have "Read \<in> R \<or> Write \<in> R"
    proof (rule ccontr)
      assume none: "\<not> (Read \<in> R \<or> Write \<in> R)"
      obtain r where r: "r \<in> c_rights c" "r = Read \<or> r = Write" using d(3) dc by blast
      then obtain c' where "m_caps st cid = Some c'" "names_eq c c'" "r \<in> c_rights c'"
        using one_lossD(8)[OF loss, of r] none by blast
      then have "has_rw_cap st (c_holder c) (c_obj c)" unfolding rw using r(2) names_eqD by metis
      then show False using d(2,4) dc by simp
    qed
    then show ?R using d(2,4,5) srv obs unfolding dc by simp
  qed
  show ?L if ?R
    using that one_lossD(1-3)[OF loss] obs live unfolding lost_buffer_def by fastforce
qed

lemma one_loss_queue_buffer:
  assumes loss: "one_loss s0 st cid c R" and named: "caps_named s0" and queue: "queue_has_write s0"
    and b: "c_badge c = None"
  shows "queue_has_write st"
  using one_loss_right[OF loss named] queue b one_lossD(4)[OF loss]
  unfolding queue_has_write_def by (metis option.distinct(1))

lemma one_loss_queue_endpoint:
  assumes loss: "one_loss s0 st cid c R" and named: "caps_named s0" and queue: "queue_has_write s0"
    and v: "c_obj v = c_obj c" "c_badge v = c_badge c"
    and ob: "m_objects st (c_obj c) = Some ob" "o_kind ob \<notin> {Buffer, Store}"
  shows "queue_has_write (cleanup_one v R st)"
proof (rule cleanup_one_queue_has_write)
  fix oid ob' b sender dat
  assume o: "m_objects st oid = Some ob'" "(b, sender, dat) \<in> set (o_queue ob')"
  then have "has_badge_right s0 oid b Write"
    using queue one_lossD(4)[OF loss] unfolding queue_has_write_def by metis
  from one_loss_right[OF loss named this]
  show "has_badge_right st oid b Write \<or>
      (oid = c_obj v \<and> c_badge v = Some b \<and> Write \<in> R \<and> o_kind ob' \<notin> {Buffer, Store})"
    using o(1) ob v by auto
qed

end
