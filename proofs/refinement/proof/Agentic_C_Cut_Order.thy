(*
 * Cutting capabilities off one at a time, and leaving the servers of lost buffers at once,
 * gives the same abstract state as the model, which leaves them after the request.
 *)

theory Agentic_C_Cut_Order
  imports Agentic_C_Relation
begin

section \<open>Capabilities that nobody has copied\<close>

text \<open>
  No domain can copy a capability on seL4, so each one comes straight from the monitor's original.
  A badge then belongs to one capability.
\<close>

definition no_copies :: "monitor_state \<Rightarrow> bool" where
  "no_copies s \<equiv> \<forall>cid c. m_caps s cid = Some c \<and> c_holder c \<noteq> monitor_pd \<longrightarrow>
    c_parent c = m_originals s (c_obj c)"

lemma no_copies_root:
  assumes wf: "wf_state s" and flat: "no_copies s"
    and d: "descends s i root" and r: "m_caps s root = Some r" "c_parent r = Some orig"
  shows "i = root"
  using d
proof cases
  case (descends_step c pid)
  have "c_holder c \<noteq> monitor_pd" using cap_monitor[OF wf descends_step(1)] descends_step(2) by simp
  then have o: "m_originals s (c_obj c) = Some pid"
    using flat descends_step(1,2) unfolding no_copies_def by metis
  obtain ob where "m_objects s (c_obj c) = Some ob" using cap_object[OF wf descends_step(1)] .
  then obtain oc where oc: "m_caps s pid = Some oc" "c_parent oc = None"
    using wf_objD[OF wf] o unfolding wf_obj_def is_original_def by (metis option.inject)
  from descends_step(3) have "pid = root" using oc by cases auto
  then show ?thesis using oc r by simp
qed simp

lemma badge_alone:
  assumes base: "base_inv s" and flat: "no_copies s"
    and i: "m_caps s i = Some c" "c_badge c = Some b" and j: "m_caps s j = Some d" "c_badge d = Some b"
    and ob: "c_obj c = c_obj d"
  shows "i = j"
proof (rule ccontr)
  assume ne: "i \<noteq> j"
  have "same_subtree s (c_obj c) i j"
    using base_invD(3)[OF base] i j ob ne unfolding inv_badge_unique_def by blast
  then show False
    using no_copies_root[OF base_invD(1)[OF base] flat] ne unfolding same_subtree_def by metis
qed

section \<open>Cutting off a set of capabilities\<close>

text \<open>
  The state after \<open>pd\<close> has lost write and call on the capabilities in \<open>X\<close>, with everything cleaned
  up. It does not depend on the order in which they were cut.
\<close>

abbreviation (input) disarm :: "cap \<Rightarrow> cap" where
  "disarm c \<equiv> c\<lparr>c_rights := c_rights c - {Write, Call}\<rparr>"

definition holds :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> cap_id set" where
  "holds s pd = {cid. \<exists>c. m_caps s cid = Some c \<and> c_holder c = pd}"

definition rw_left :: "pd_id \<Rightarrow> cap_id set \<Rightarrow> monitor_state \<Rightarrow> obj_id \<Rightarrow> bool" where
  "rw_left pd X s oid \<longleftrightarrow> (\<exists>cid c. m_caps s cid = Some c \<and> c_holder c = pd \<and> c_obj c = oid \<and>
    (Read \<in> c_rights c \<or> Write \<in> c_rights c \<and> cid \<notin> X))"

definition cuts_write :: "cap_id set \<Rightarrow> monitor_state \<Rightarrow> obj_id \<Rightarrow> bool" where
  "cuts_write X s oid \<longleftrightarrow> (\<exists>cid \<in> X. \<exists>c. m_caps s cid = Some c \<and> c_obj c = oid \<and> Write \<in> c_rights c)"

definition cut_badges :: "cap_id set \<Rightarrow> monitor_state \<Rightarrow> obj_id \<Rightarrow> right \<Rightarrow> badge set" where
  "cut_badges X s oid r = {b. \<exists>cid \<in> X. \<exists>c. m_caps s cid = Some c \<and> c_obj c = oid \<and>
    c_badge c = Some b \<and> r \<in> c_rights c}"

definition cut_obj :: "pd_id \<Rightarrow> cap_id set \<Rightarrow> monitor_state \<Rightarrow> obj_id \<Rightarrow> obj_state \<Rightarrow> obj_state" where
  "cut_obj pd X s oid ob =
    (if o_kind ob = Buffer then
       if cuts_write X s oid \<and> \<not> rw_left pd X s oid
       then ob\<lparr>o_mapped := o_mapped ob - {pd},
               o_contents := (if pd \<notin> server_set ob \<and> o_mapped ob - {pd} - server_set ob = {} \<and>
                                 taint_of s pd \<subseteq> o_label ob then '''' else o_contents ob)\<rparr>
       else ob
     else if o_kind ob = Store then ob
     else ob\<lparr>o_queue := filter (\<lambda>(b, _, _). b \<notin> cut_badges X s oid Write) (o_queue ob),
             o_inflight := filter (\<lambda>(b, _, _). b \<notin> cut_badges X s oid Call) (o_inflight ob)\<rparr>)"

definition cut_caps :: "pd_id \<Rightarrow> cap_id set \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "cut_caps pd X s = s\<lparr>
    m_caps := (\<lambda>cid. if cid \<in> X then map_option disarm (m_caps s cid) else m_caps s cid),
    m_objects := (\<lambda>oid. map_option (cut_obj pd X s oid) (m_objects s oid))\<rparr>"

definition cut_by :: "cap_id \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "cut_by cid s = (case m_caps s cid of None \<Rightarrow> s | Some c \<Rightarrow> cut_cap c s)"

lemma cut_caps_fields [simp]:
  "m_pds (cut_caps pd X s) = m_pds s" "m_originals (cut_caps pd X s) = m_originals s"
  "m_next_id (cut_caps pd X s) = m_next_id s"
  by (simp_all add: cut_caps_def)

lemma cut_obj_fields [simp]:
  "o_name (cut_obj pd X s oid ob) = o_name ob" "o_kind (cut_obj pd X s oid ob) = o_kind ob"
  "o_label (cut_obj pd X s oid ob) = o_label ob" "o_clearance (cut_obj pd X s oid ob) = o_clearance ob"
  "o_server (cut_obj pd X s oid ob) = o_server ob" "o_badges (cut_obj pd X s oid ob) = o_badges ob"
  by (simp_all add: cut_obj_def)

lemma cut_obj_views [simp]:
  "server_set (cut_obj pd X s oid ob) = server_set ob" "admits (cut_obj pd X s oid ob) = admits ob"
  by (simp_all add: server_set_def admits_def eff_clearance_def fun_eq_iff cong: option.case_cong)

lemma cut_obj_memory:
  assumes "o_kind ob \<notin> {Tool, Sanitiser}" "o_kind ob = Buffer \<Longrightarrow> \<not> cuts_write X s oid"
  shows "cut_obj pd X s oid ob = ob"
proof (cases "o_kind ob = Buffer")
  case True
  have "\<not> cuts_write X s oid" by (rule assms(2)[OF True])
  then show ?thesis using True by (simp add: cut_obj_def)
next
  case False
  then have "o_kind ob = Store" using assms(1) by (cases "o_kind ob") blast+
  then show ?thesis by (simp add: cut_obj_def)
qed

lemma cut_caps_empty [simp]: "cut_caps pd {} s = s"
proof -
  have "cut_obj pd {} s oid ob = ob" for oid ob
    by (simp add: cut_obj_def cuts_write_def cut_badges_def)
  then have "cut_obj pd {} s oid = (\<lambda>ob. ob)" for oid by (rule ext)
  then have "map_option (cut_obj pd {} s oid) x = x" for oid x by (simp add: option.map_ident)
  then show ?thesis by (simp add: cut_caps_def)
qed

lemma cut_caps_cap: "m_caps (cut_caps pd X s) cid =
    (if cid \<in> X then map_option disarm (m_caps s cid) else m_caps s cid)"
  by (simp add: cut_caps_def)

lemma cut_caps_object: "m_objects (cut_caps pd X s) oid = map_option (cut_obj pd X s oid) (m_objects s oid)"
  by (simp add: cut_caps_def)

lemma cut_caps_capD:
  assumes "m_caps (cut_caps pd X s) cid = Some c'"
  obtains c where "m_caps s cid = Some c" "c' = (if cid \<in> X then disarm c else c)"
  using assms by (auto simp: cut_caps_cap split: if_splits)

lemma holds_cut_caps [simp]: "holds (cut_caps pd X s) q = holds s q"
  unfolding holds_def cut_caps_cap by (auto split: if_splits)

lemma bounded_cut_caps: "bounded s \<Longrightarrow> bounded (cut_caps pd X s)"
  unfolding bounded_def by (auto elim: cut_caps_capD)

lemma has_rw_cut_caps:
  assumes "bounded s" "X \<subseteq> holds s pd"
  shows "has_rw_cap (cut_caps pd X s) h oid \<longleftrightarrow> (if h = pd then rw_left pd X s oid else has_rw_cap s h oid)"
proof -
  have own: "c_holder c = pd" if "cid \<in> X" "m_caps s cid = Some c" for cid c
    using assms(2) that unfolding holds_def by auto
  show ?thesis
  proof (cases "h = pd")
    case True
    have "(\<exists>c. m_caps (cut_caps pd X s) cid = Some c \<and> c_holder c = pd \<and> c_obj c = oid \<and>
          (Read \<in> c_rights c \<or> Write \<in> c_rights c)) \<longleftrightarrow>
        (\<exists>c. m_caps s cid = Some c \<and> c_holder c = pd \<and> c_obj c = oid \<and>
          (Read \<in> c_rights c \<or> Write \<in> c_rights c \<and> cid \<notin> X))" for cid
      unfolding cut_caps_cap by (cases "m_caps s cid") auto
    then show ?thesis
      using True unfolding has_rw_cap_iff[OF bounded_cut_caps[OF assms(1)]] rw_left_def by simp
  next
    case False
    then have "m_caps (cut_caps pd X s) cid = Some c \<and> c_holder c = h \<longleftrightarrow>
        m_caps s cid = Some c \<and> c_holder c = h" for cid c
      using own unfolding cut_caps_cap by (cases "cid \<in> X") auto
    then show ?thesis
      unfolding has_rw_cap_iff[OF assms(1)] has_rw_cap_iff[OF bounded_cut_caps[OF assms(1)]]
      using False by (metis (no_types, lifting))
  qed
qed

lemma cleanup_one_other: "c_obj v \<noteq> oid \<Longrightarrow> m_objects (cleanup_one v r s) oid = m_objects s oid"
  by (simp add: cleanup_one_def Let_def split: option.split)

lemma cleanup_one_none [simp]: "cleanup_one v {} s = s"
  by (cases "m_objects s (c_obj v)"; cases "c_badge v") (simp_all add: cleanup_one_def Let_def fun_upd_idem)

lemma cleanup_one_tool:
  assumes "m_objects s (c_obj v) = Some ob" "o_kind ob \<noteq> Buffer" "o_kind ob \<noteq> Store"
  shows "m_objects (cleanup_one v r s) (c_obj v) = Some (case c_badge v of None \<Rightarrow> ob | Some b \<Rightarrow> ob\<lparr>
    o_queue := (if Write \<in> r \<and> \<not> has_badge_right s (c_obj v) b Write
      then filter (\<lambda>(b', _, _). b' \<noteq> b) (o_queue ob) else o_queue ob),
    o_inflight := (if Call \<in> r \<and> \<not> has_badge_right s (c_obj v) b Call
      then filter (\<lambda>(b', _, _). b' \<noteq> b) (o_inflight ob) else o_inflight ob)\<rparr>)"
proof -
  have "o_kind ob = Tool \<or> o_kind ob = Sanitiser" using assms(2,3) by (cases "o_kind ob") simp_all
  then show ?thesis using assms by (cases "c_badge v") (simp_all add: cleanup_one_def Let_def)
qed

lemma cut_by_cut_caps:
  assumes base: "base_inv s" and flat: "no_copies s" and X: "X \<subseteq> holds s pd"
    and cid: "cid \<in> holds s pd" and pd: "pd \<noteq> monitor_pd"
  shows "cut_by cid (cut_caps pd X s) = cut_caps pd (insert cid X) s"
proof -
  let ?t = "cut_caps pd X s" and ?u = "cut_caps pd (insert cid X) s"
  note wf = base_invD(1)[OF base] and bnd = wf_bounded[OF base_invD(1)[OF base]]
  obtain c where c: "m_caps s cid = Some c" "c_holder c = pd" using cid by (auto simp: holds_def)
  have id: "c_id c = cid" using cap_id[OF wf c(1)] .
  define c1 where "c1 = (if cid \<in> X then disarm c else c)"
  have c1: "m_caps ?t cid = Some c1" using c by (simp add: cut_caps_cap c1_def)
  have f1: "c_id c1 = cid" "c_obj c1 = c_obj c" "c_holder c1 = pd" "c_badge c1 = c_badge c"
    "disarm c1 = disarm c" using c id by (auto simp: c1_def)
  define v where "v = ?t\<lparr>m_caps := (m_caps ?t)(cid \<mapsto> disarm c)\<rparr>"
  have caps: "m_caps v = m_caps ?u"
    using c by (auto simp: v_def cut_caps_cap fun_eq_iff)
  have eq: "cut_by cid ?t = cleanup_one (disarm c) (c_rights c1 \<inter> {Write, Call}) v"
    using c1 f1 by (simp add: cut_by_def cut_cap_def Let_def v_def)
  have next_id: "m_next_id v = m_next_id ?u" by (simp add: v_def)
  have rw: "has_rw_cap v h oid = has_rw_cap ?u h oid" for h oid using has_rw_cong[OF caps next_id] by simp
  have rwpd: "has_rw_cap v pd oid = rw_left pd (insert cid X) s oid" for oid
    unfolding rw using has_rw_cut_caps[OF bnd, of "insert cid X" pd pd oid] X cid by simp
  have badge: "\<not> has_badge_right v (c_obj c) b r" if "c_badge c = Some b" "r \<in> {Write, Call}" for b r
  proof
    assume "has_badge_right v (c_obj c) b r"
    then have "has_badge_right ?u (c_obj c) b r" using has_badge_cong[OF caps next_id] by simp
    then obtain j d' where d': "m_caps ?u j = Some d'" "c_obj d' = c_obj c" "c_badge d' = Some b" "r \<in> c_rights d'"
      using has_badge_right_iff[OF bounded_cut_caps[OF bnd]] by blast
    then obtain d where d: "m_caps s j = Some d" "d' = (if j \<in> insert cid X then disarm d else d)"
      by (elim cut_caps_capD)
    then have "cid = j" using badge_alone[OF base flat c(1) that(1) d(1)] d'(2,3) by (simp split: if_splits)
    then show False using d d'(4) that(2) by auto
  qed
  have other: "cut_obj pd (insert cid X) s oid = cut_obj pd X s oid"
    if "oid \<noteq> c_obj c \<or> cid \<in> X \<or> c_rights c \<inter> {Write, Call} = {}" for oid
  proof -
    have "rw_left pd (insert cid X) s oid = rw_left pd X s oid"
    proof -
      have "j \<in> insert cid X \<longleftrightarrow> j \<in> X" if "m_caps s j = Some d" "c_obj d = oid" "Write \<in> c_rights d" for j d
        using that \<open>oid \<noteq> c_obj c \<or> cid \<in> X \<or> c_rights c \<inter> {Write, Call} = {}\<close> c(1) by (cases "j = cid") auto
      then show ?thesis unfolding rw_left_def by (intro ex_cong1) blast
    qed
    moreover have "cuts_write (insert cid X) s oid = cuts_write X s oid"
      "cut_badges (insert cid X) s oid Write = cut_badges X s oid Write"
      "cut_badges (insert cid X) s oid Call = cut_badges X s oid Call"
      using that c by (auto simp: cuts_write_def cut_badges_def)
    ultimately show ?thesis by (simp add: cut_obj_def fun_eq_iff)
  qed
  have objs: "m_objects (cut_by cid ?t) oid = m_objects ?u oid" for oid
  proof (cases "oid \<noteq> c_obj c \<or> cid \<in> X \<or> c_rights c \<inter> {Write, Call} = {}")
    case True
    have "m_objects (cut_by cid ?t) oid = m_objects ?t oid"
    proof (cases "oid = c_obj c")
      case o: True
      then have "c_rights c1 \<inter> {Write, Call} = {}" using True by (auto simp: c1_def)
      then show ?thesis unfolding eq by (simp add: v_def)
    next
      case False
      then show ?thesis unfolding eq by (subst cleanup_one_other) (simp_all add: v_def)
    qed
    then show ?thesis using other[OF True] by (simp add: cut_caps_object)
  next
    case False
    then have o: "oid = c_obj c" and nK: "cid \<notin> X" and c1c: "c1 = c" by (auto simp: c1_def)
    obtain ob where ob: "m_objects s oid = Some ob" using cap_object[OF wf c(1)] o by blast
    let ?o1 = "cut_obj pd X s oid ob" and ?o2 = "cut_obj pd (insert cid X) s oid ob"
    have vo: "m_objects v oid = Some ?o1" using ob by (simp add: v_def cut_caps_object)
    have uo: "m_objects ?u oid = Some ?o2" using ob by (simp add: cut_caps_object)
    have tnt: "taint_of v = taint_of s" by (rule taint_of_cong) (simp add: v_def)
    consider "o_kind ob = Buffer" | "o_kind ob = Store" | "o_kind ob = Tool \<or> o_kind ob = Sanitiser"
      by (cases "o_kind ob") auto
    then show ?thesis
    proof cases
      case 1
      show ?thesis
      proof (cases "Write \<in> c_rights c")
        case False
        have "cuts_write (insert cid X) s oid = cuts_write X s oid"
          "rw_left pd (insert cid X) s oid = rw_left pd X s oid"
        proof -
          show "cuts_write (insert cid X) s oid = cuts_write X s oid"
            using False c by (auto simp: cuts_write_def)
          have "j \<in> insert cid X \<longleftrightarrow> j \<in> X" if "m_caps s j = Some d" "Write \<in> c_rights d" for j d
            using that False c(1) by (cases "j = cid") auto
          then show "rw_left pd (insert cid X) s oid = rw_left pd X s oid"
            unfolding rw_left_def by (intro ex_cong1) blast
        qed
        then have "?o2 = ?o1" using 1 by (simp add: cut_obj_def)
        then show ?thesis unfolding eq uo using vo 1 False c1c o by (simp add: cleanup_one_def Let_def)
      next
        case True
        have left: "rw_left pd X s oid" using True c nK o unfolding rw_left_def by blast
        have cw: "cuts_write (insert cid X) s oid" using True c o unfolding cuts_write_def by blast
        have o1: "?o1 = ob" using left 1 by (simp add: cut_obj_def)
        have "has_rw_cap s pd oid" using True c o has_rw_cap_iff[OF bnd] by blast
        then have m: "pd \<in> o_mapped ob"
          using base_invD(6)[OF base] ob 1 pd unfolding inv_holder_mapped_def by blast
        show ?thesis unfolding eq uo using vo[unfolded o1] 1 True c1c o c m cw
          by (auto simp: cleanup_one_def Let_def rwpd tnt cut_obj_def)
      qed
    next
      case 2
      then have "?o1 = ob" "?o2 = ob" by (simp_all add: cut_obj_def)
      then show ?thesis unfolding eq uo using vo 2 o by (simp add: cleanup_one_def Let_def)
    next
      case 3
      then have k: "o_kind ob \<noteq> Buffer" "o_kind ob \<noteq> Store" by auto
      show ?thesis
      proof (cases "c_badge c")
        case None
        then have "cut_badges (insert cid X) s oid r = cut_badges X s oid r" for r
          using c by (auto simp: cut_badges_def)
        then have "?o2 = ?o1" by (simp add: cut_obj_def cuts_write_def k)
        moreover have "m_objects (cut_by cid ?t) oid = Some ?o1"
          using cleanup_one_tool[of v "disarm c" ?o1 "c_rights c1 \<inter> {Write, Call}"] vo k None
          unfolding eq o by simp
        ultimately show ?thesis unfolding uo by simp
      next
        case (Some b)
        have B: "cut_badges (insert cid X) s oid r =
            (if r \<in> c_rights c then insert b (cut_badges X s oid r) else cut_badges X s oid r)" for r
          using c Some o by (auto simp: cut_badges_def)
        have nb: "\<not> has_badge_right v oid b Write" "\<not> has_badge_right v oid b Call"
          using badge[OF Some] o by simp_all
        have flt: "filter (\<lambda>(b', _, _). b' \<noteq> b) (filter (\<lambda>(b, _, _). b \<notin> B) q) =
            filter (\<lambda>(b', _, _). b' \<notin> insert b B) q" for B and q :: "(badge \<times> pd_id \<times> string) list"
          unfolding filter_filter by (rule filter_cong) auto
        have "m_objects (cut_by cid ?t) oid = Some (?o1\<lparr>
            o_queue := (if Write \<in> c_rights c then filter (\<lambda>(b', _, _). b' \<noteq> b) (o_queue ?o1) else o_queue ?o1),
            o_inflight := (if Call \<in> c_rights c then filter (\<lambda>(b', _, _). b' \<noteq> b) (o_inflight ?o1) else o_inflight ?o1)\<rparr>)"
          using cleanup_one_tool[of v "disarm c" ?o1 "c_rights c1 \<inter> {Write, Call}"] vo k Some nb
          unfolding eq o c1c by simp
        also have "\<dots> = Some ?o2" using k by (simp add: cut_obj_def B flt del: filter_filter insert_iff)
        finally show ?thesis unfolding uo .
      qed
    qed
  qed
  show ?thesis
  proof (rule monitor_state.equality)
    show "m_objects (cut_by cid ?t) = m_objects ?u" using objs by (rule ext)
    show "m_caps (cut_by cid ?t) = m_caps ?u" unfolding eq using caps by simp
  qed (simp_all add: eq v_def)
qed

section \<open>What cutting off preserves\<close>

text \<open>
  What the state relation says about capabilities and queues, besides @{const base_inv}. A
  capability to memory has no badge, so its loss leaves every queue alone.
\<close>

definition no_memory_badges :: "monitor_state \<Rightarrow> bool" where
  "no_memory_badges s \<equiv> \<forall>cid c ob. m_caps s cid = Some c \<and> c_holder c \<noteq> monitor_pd \<and>
    m_objects s (c_obj c) = Some ob \<and> o_kind ob \<in> {Buffer, Store} \<longrightarrow> c_badge c = None"

definition cut_inv :: "monitor_state \<Rightarrow> bool" where
  "cut_inv s \<equiv> base_inv s \<and> no_copies s \<and> no_memory_badges s \<and> queue_has_write s"

lemma cut_invD:
  assumes "cut_inv s"
  shows "base_inv s" "no_copies s" "no_memory_badges s" "queue_has_write s" "wf_state s" "bounded s"
  using assms wf_bounded base_invD(1) by (auto simp: cut_inv_def)

lemma cut_by_base:
  assumes "base_inv s" "cid \<in> holds s pd" "pd \<noteq> monitor_pd"
  shows "base_inv (cut_by cid s)"
proof -
  obtain c where c: "m_caps s cid = Some c" "c_holder c = pd" using assms(2) by (auto simp: holds_def)
  have "c_id c = cid" using cap_id[OF base_invD(1)[OF assms(1)] c(1)] .
  then have "base_inv (cut_cap c s)"
    using loss_base[OF assms(1) cut_loss[OF assms(1)] cut_cap_eq] c assms(3) by simp
  then show ?thesis using c by (simp add: cut_by_def)
qed

lemma finite_holds: "bounded s \<Longrightarrow> finite (holds s pd)"
  by (rule finite_subset[of _ "{..<m_next_id s}"]) (auto simp: holds_def bounded_def)

lemma cut_caps_inv:
  assumes s: "cut_inv s" and X: "X \<subseteq> holds s pd" and pd: "pd \<noteq> monitor_pd"
  shows "cut_inv (cut_caps pd X s)"
proof -
  let ?t = "cut_caps pd X s"
  note S = cut_invD[OF s]
  have "finite X" using finite_subset[OF X finite_holds[OF S(6)]] .
  then have base: "base_inv ?t" using X
  proof (induction X)
    case (insert cid X)
    have "cut_by cid (cut_caps pd X s) = cut_caps pd (insert cid X) s"
      by (rule cut_by_cut_caps[OF S(1,2) _ _ pd]) (use insert.prems in auto)
    moreover have "base_inv (cut_by cid (cut_caps pd X s))"
      by (rule cut_by_base[OF insert.IH _ pd]) (use insert.prems in auto)
    ultimately show ?case by simp
  qed (simp add: S(1))
  have "no_copies ?t" using S(2) unfolding no_copies_def
    by (auto elim!: cut_caps_capD split: if_splits)
  moreover have "no_memory_badges ?t" using S(3) unfolding no_memory_badges_def
    by (fastforce elim!: cut_caps_capD simp: cut_caps_object split: if_splits)
  moreover have "queue_has_write ?t"
    unfolding queue_has_write_def
  proof (intro allI impI; elim conjE)
    fix oid ob' b sender dat
    assume ob': "m_objects ?t oid = Some ob'" and q: "(b, sender, dat) \<in> set (o_queue ob')"
    obtain ob where ob: "m_objects s oid = Some ob" "ob' = cut_obj pd X s oid ob"
      using ob' by (auto simp: cut_caps_object)
    have q0: "(b, sender, dat) \<in> set (o_queue ob)" using q ob(2) by (auto simp: cut_obj_def split: if_splits)
    then have "has_badge_right s oid b Write" using S(4) ob(1) unfolding queue_has_write_def by blast
    then obtain cid c where c: "m_caps s cid = Some c" "c_obj c = oid" "c_badge c = Some b" "Write \<in> c_rights c"
      using has_badge_right_iff[OF S(6)] by blast
    have "cid \<notin> X"
    proof
      assume cK: "cid \<in> X"
      then have "c_holder c \<noteq> monitor_pd" using X c(1) pd by (auto simp: holds_def)
      then have "o_kind ob \<notin> {Buffer, Store}" using S(3) c ob(1) unfolding no_memory_badges_def by fastforce
      moreover have "b \<in> cut_badges X s oid Write" using cK c unfolding cut_badges_def by blast
      ultimately show False using q ob(2) by (simp add: cut_obj_def)
    qed
    then have "m_caps ?t cid = Some c" using c by (simp add: cut_caps_cap)
    then show "has_badge_right ?t oid b Write"
      using c has_badge_right_iff[OF bounded_cut_caps[OF S(6)]] by blast
  qed
  ultimately show ?thesis using base by (simp add: cut_inv_def)
qed

lemma cut_caps_cut_caps:
  assumes s: "cut_inv s" and X: "X \<subseteq> holds s pd" and J: "J \<subseteq> holds s pd" and pd: "pd \<noteq> monitor_pd"
  shows "cut_caps pd J (cut_caps pd X s) = cut_caps pd (J \<union> X) s"
proof -
  note S = cut_invD[OF s] and T = cut_invD[OF cut_caps_inv[OF s X pd]]
  have "finite J" using finite_subset[OF J finite_holds[OF S(6)]] .
  then show ?thesis using J
  proof (induction J)
    case (insert j J)
    have "cut_caps pd (insert j J) (cut_caps pd X s) = cut_by j (cut_caps pd J (cut_caps pd X s))"
      by (rule cut_by_cut_caps[OF T(1,2) _ _ pd, symmetric]) (use insert.prems in auto)
    also have "\<dots> = cut_by j (cut_caps pd (J \<union> X) s)" using insert by simp
    also have "\<dots> = cut_caps pd (insert j (J \<union> X)) s"
      by (rule cut_by_cut_caps[OF S(1,2) _ _ pd]) (use insert.prems X in auto)
    finally show ?case by simp
  qed simp
qed

lemma cut_by_one:
  "cut_inv s \<Longrightarrow> cid \<in> holds s pd \<Longrightarrow> pd \<noteq> monitor_pd \<Longrightarrow> cut_by cid s = cut_caps pd {cid} s"
  using cut_by_cut_caps[of s "{}" pd cid] cut_invD by simp

section \<open>Leaving the servers of lost buffers\<close>

definition ends_at :: "monitor_state \<Rightarrow> pd_id \<Rightarrow> pd_id \<Rightarrow> cap_id set" where
  "ends_at s pd srv = {cid. \<exists>c ob. m_caps s cid = Some c \<and> c_holder c = pd \<and>
    m_objects s (c_obj c) = Some ob \<and> o_kind ob \<in> {Tool, Sanitiser} \<and> o_server ob = Some srv}"

text \<open>The servers of the buffers that \<open>pd\<close> loses when the capabilities in \<open>X\<close> are cut.\<close>

definition servers_left :: "pd_id \<Rightarrow> cap_id set \<Rightarrow> monitor_state \<Rightarrow> pd_id set" where
  "servers_left pd X s = {srv. srv \<noteq> pd \<and> (\<exists>cid c ob. m_caps s cid = Some c \<and> c_holder c = pd \<and>
    (Read \<in> c_rights c \<or> Write \<in> c_rights c) \<and> m_objects s (c_obj c) = Some ob \<and>
    o_kind ob = Buffer \<and> o_server ob = Some srv \<and> \<not> rw_left pd X s (c_obj c))}"

definition ends_left :: "pd_id \<Rightarrow> cap_id set \<Rightarrow> monitor_state \<Rightarrow> cap_id set" where
  "ends_left pd X s = (\<Union>srv \<in> servers_left pd X s. ends_at s pd srv)"

lemma ends_at_holds: "ends_at s pd srv \<subseteq> holds s pd"
  and ends_left_holds: "ends_left pd X s \<subseteq> holds s pd"
  by (auto simp: ends_left_def ends_at_def holds_def)

lemma ends_at_cut_caps [simp]: "ends_at (cut_caps pd X s) q srv = ends_at s q srv"
proof -
  have "cid \<in> ends_at (cut_caps pd X s) q srv \<longleftrightarrow> cid \<in> ends_at s q srv" for cid
    unfolding ends_at_def cut_caps_cap cut_caps_object by (cases "m_caps s cid") auto
  then show ?thesis by blast
qed

text \<open>What clean-up at endpoints does, if nobody else holds the badges of the lost capabilities.\<close>

definition dropped ::
  "(cap \<times> right set) list \<Rightarrow> obj_id \<Rightarrow> right \<Rightarrow> (badge \<times> pd_id \<times> string) list \<Rightarrow> (badge \<times> pd_id \<times> string) list"
where
  "dropped vs oid x = filter (\<lambda>m. \<not> (\<exists>(v, r) \<in> set vs. c_obj v = oid \<and> c_badge v = Some (fst m) \<and> x \<in> r))"

definition ends_cleaned :: "(cap \<times> right set) list \<Rightarrow> obj_id \<Rightarrow> obj_state \<Rightarrow> obj_state" where
  "ends_cleaned vs oid ob = (if o_kind ob \<in> {Tool, Sanitiser}
    then ob\<lparr>o_queue := dropped vs oid Write (o_queue ob), o_inflight := dropped vs oid Call (o_inflight ob)\<rparr>
    else ob)"

lemma dropped_Cons: "dropped vs oid x (dropped [a] oid x q) = dropped (a # vs) oid x q"
  unfolding dropped_def filter_filter by (rule filter_cong) auto

lemma ends_cleaned_Cons: "ends_cleaned vs oid (ends_cleaned [a] oid ob) = ends_cleaned (a # vs) oid ob"
  by (simp add: ends_cleaned_def dropped_Cons)

lemma ends_cleaned_Nil: "ends_cleaned [] oid ob = ob"
  by (simp add: ends_cleaned_def dropped_def)

lemma cleanup_one_end:
  assumes ov: "m_objects w (c_obj v) = Some ov" "o_kind ov \<in> {Tool, Sanitiser}"
    and nb: "\<And>b x. c_badge v = Some b \<Longrightarrow> x \<in> {Write, Call} \<Longrightarrow> \<not> has_badge_right w (c_obj v) b x"
  shows "m_objects (cleanup_one v r w) oid = map_option (ends_cleaned [(v, r)] oid) (m_objects w oid)"
proof (cases "oid = c_obj v")
  case False
  then have "ends_cleaned [(v, r)] oid ob = ob" for ob by (simp add: ends_cleaned_def dropped_def)
  then have "map_option (ends_cleaned [(v, r)] oid) (m_objects w oid) = m_objects w oid"
    by (cases "m_objects w oid") simp_all
  then show ?thesis using False by (simp add: cleanup_one_other)
next
  case True
  have k: "o_kind ov \<noteq> Buffer" "o_kind ov = Tool \<or> o_kind ov = Sanitiser" using ov(2) by auto
  show ?thesis
  proof (cases "c_badge v")
    case None
    then have "ends_cleaned [(v, r)] oid ov = ov" by (simp add: ends_cleaned_def dropped_def)
    then show ?thesis using ov(1) k None True by (simp add: cleanup_one_def Let_def)
  next
    case (Some b)
    have D: "dropped [(v, r)] (c_obj v) x q = (if x \<in> r then filter (\<lambda>(b', _, _). b' \<noteq> b) q else q)" for x q
      using True Some by (auto simp: dropped_def case_prod_unfold intro!: filter_cong)
    have nb': "\<not> has_badge_right w (c_obj v) b Write" "\<not> has_badge_right w (c_obj v) b Call"
      using nb[OF Some] by simp_all
    show ?thesis
      by (cases "Write \<in> r"; cases "Call \<in> r")
        (simp_all add: cleanup_one_def Let_def ends_cleaned_def D True Some ov(1) k nb')
  qed
qed

lemma cleanups_ends:
  assumes "\<And>v r. (v, r) \<in> set vs \<Longrightarrow> \<exists>ob. m_objects w (c_obj v) = Some ob \<and> o_kind ob \<in> {Tool, Sanitiser}"
    and "\<And>v r b x. (v, r) \<in> set vs \<Longrightarrow> c_badge v = Some b \<Longrightarrow> x \<in> {Write, Call} \<Longrightarrow> \<not> has_badge_right w (c_obj v) b x"
  shows "m_objects (cleanups vs w) oid = map_option (ends_cleaned vs oid) (m_objects w oid)"
  using assms
proof (induction vs arbitrary: w)
  case Nil
  then show ?case by (cases "m_objects w oid") (simp_all add: ends_cleaned_Nil)
next
  case (Cons a vs)
  obtain v r where a: "a = (v, r)" by (cases a)
  let ?w = "cleanup_one v r w"
  obtain ov where ov: "m_objects w (c_obj v) = Some ov" "o_kind ov \<in> {Tool, Sanitiser}"
    using Cons.prems(1)[of v r] a by auto
  have one: "m_objects ?w x = map_option (ends_cleaned [(v, r)] x) (m_objects w x)" for x
    by (rule cleanup_one_end[OF ov]) (rule Cons.prems(2)[of v r], auto simp: a)
  have same: "has_badge_right ?w = has_badge_right w" by (rule has_badge_cong) simp_all
  have IH: "m_objects (cleanups vs ?w) oid = map_option (ends_cleaned vs oid) (m_objects ?w oid)"
  proof (rule Cons.IH)
    fix v' r' assume v': "(v', r') \<in> set vs"
    then obtain ob where "m_objects w (c_obj v') = Some ob" "o_kind ob \<in> {Tool, Sanitiser}"
      using Cons.prems(1)[of v' r'] by auto
    then show "\<exists>ob. m_objects ?w (c_obj v') = Some ob \<and> o_kind ob \<in> {Tool, Sanitiser}"
      by (auto simp: one ends_cleaned_def)
    show "\<not> has_badge_right ?w (c_obj v') b x" if "c_badge v' = Some b" "x \<in> {Write, Call}" for b x
      using Cons.prems(2)[of v' r' b x] v' that by (simp add: same)
  qed
  show ?case using IH by (cases "m_objects w oid") (simp_all add: a one ends_cleaned_Cons)
qed

text \<open>
  Cutting off after the request, as \<open>leave_servers\<close> does. Here \<open>s\<close> is the state before the request,
  and \<open>t\<close> differs from it only in the domains' records.
\<close>

lemma leave_servers_cut_caps:
  assumes t: "cut_inv t" and same: "m_caps s = m_caps t" "m_objects s = m_objects t" "m_next_id s = m_next_id t"
    and X: "X \<subseteq> holds t pd" and pd: "pd \<noteq> monitor_pd"
  shows "leave_servers s (cut_caps pd X t) = cut_caps pd (ends_left pd X t \<union> X) t"
proof -
  let ?u = "cut_caps pd X t" and ?E = "ends_left pd X t"
  note T = cut_invD[OF t]
  note U = cut_invD[OF cut_caps_inv[OF t X pd]]
  have live: "live_caps s = live_caps t" using same by (simp add: live_caps_def)
  have lost: "lost_buffer s ?u q srv \<longleftrightarrow> q = pd \<and> srv \<in> servers_left pd X t" for q srv
  proof (cases "q = pd")
    case True
    show ?thesis
      unfolding lost_buffer_def servers_left_def live has_rw_cut_caps[OF T(6) X] same Bex_def set_live_caps[OF T(6)]
      using True pd by (fastforce split: option.splits)
  next
    case False
    have "has_rw_cap t q (c_obj c)" if "m_caps t cid = Some c" "c_holder c = q" "Read \<in> c_rights c \<or> Write \<in> c_rights c" for cid c
      using that has_rw_cap_iff[OF T(6)] by blast
    then show ?thesis
      unfolding lost_buffer_def live has_rw_cut_caps[OF T(6) X] same Bex_def set_live_caps[OF T(6)]
      using False by auto
  qed
  have cut: "cut_off s ?u c \<longleftrightarrow> cid \<in> ?E" if c: "m_caps ?u cid = Some c" for cid c
  proof -
    obtain c0 where c0: "m_caps t cid = Some c0" "c = (if cid \<in> X then disarm c0 else c0)"
      using c by (elim cut_caps_capD)
    then have f: "c_obj c = c_obj c0" "c_holder c = c_holder c0" by simp_all
    show ?thesis
      unfolding cut_off_def lost f ends_left_def ends_at_def cut_caps_object using c0(1)
      by (cases "m_objects t (c_obj c0)") (auto split: option.splits)
  qed
  define w where "w = ?u\<lparr>m_caps := \<lambda>cid. map_option (cut_client s ?u) (m_caps ?u cid)\<rparr>"
  have eq: "leave_servers s ?u = cleanups (cut_losses s ?u) w" by (simp add: leave_eq w_def)
  let ?v = "cut_caps pd ?E ?u"
  have caps: "m_caps w cid = m_caps ?v cid" for cid
    unfolding w_def cut_caps_cap[of pd ?E ?u]
    using cut[of cid] by (cases "m_caps ?u cid") (simp_all add: cut_client_def)
  have vs: "\<exists>cid. m_caps ?u cid = Some v \<and> cid \<in> ?E \<and> r = c_rights v \<inter> {Write, Call}"
    if "(v, r) \<in> set (cut_losses s ?u)" for v r
    using that cut set_live_caps[OF U(6)] by (auto simp: cut_losses_def)
  have vs': "(v, c_rights v \<inter> {Write, Call}) \<in> set (cut_losses s ?u)" if "m_caps ?u cid = Some v" "cid \<in> ?E" for v cid
    using that cut set_live_caps[OF U(6)] by (auto simp: cut_losses_def)
  have kind: "\<exists>ob. m_objects ?u (c_obj v) = Some ob \<and> o_kind ob \<in> {Tool, Sanitiser}"
    if "m_caps ?u cid = Some v" "cid \<in> ?E" for v cid
    using that by (elim cut_caps_capD) (auto simp: ends_left_def ends_at_def cut_caps_object split: if_splits)
  have objs: "m_objects (cleanups (cut_losses s ?u) w) oid = map_option (ends_cleaned (cut_losses s ?u) oid) (m_objects w oid)" for oid
  proof (rule cleanups_ends)
    fix v r assume v: "(v, r) \<in> set (cut_losses s ?u)"
    then obtain cid where cid: "m_caps ?u cid = Some v" "cid \<in> ?E" using vs by blast
    then show "\<exists>ob. m_objects w (c_obj v) = Some ob \<and> o_kind ob \<in> {Tool, Sanitiser}"
      using kind by (simp add: w_def)
    fix b x assume b: "c_badge v = Some b" and x: "x \<in> {Write, Call}"
    show "\<not> has_badge_right w (c_obj v) b x"
    proof
      assume "has_badge_right w (c_obj v) b x"
      moreover have "m_caps ?v = m_caps w" "m_next_id ?v = m_next_id w" using caps by (auto simp: w_def)
      ultimately have "has_badge_right ?v (c_obj v) b x" using has_badge_cong[of ?v w] by simp
      then obtain j d' where d': "m_caps ?v j = Some d'" "c_obj d' = c_obj v" "c_badge d' = Some b" "x \<in> c_rights d'"
        using has_badge_right_iff[OF bounded_cut_caps[OF U(6)]] by blast
      obtain d where d: "m_caps ?u j = Some d" "d' = (if j \<in> ?E then disarm d else d)"
        by (rule cut_caps_capD[OF d'(1)])
      then have "cid = j" using badge_alone[OF U(1,2) cid(1) b d(1)] d'(2,3) by (simp split: if_splits)
      then show False using d d'(4) x cid(2) by auto
    qed
  qed
  have obj: "ends_cleaned (cut_losses s ?u) oid ob = cut_obj pd ?E ?u oid ob" if ob: "m_objects ?u oid = Some ob" for oid ob
  proof (cases "o_kind ob \<in> {Tool, Sanitiser}")
    case True
    have "dropped (cut_losses s ?u) oid x q = filter (\<lambda>(b, _, _). b \<notin> cut_badges ?E ?u oid x) q" if x: "x \<in> {Write, Call}" for x q
      unfolding dropped_def case_prod_unfold
    proof (rule filter_cong[OF refl])
      fix m
      show "(\<not> (\<exists>p \<in> set (cut_losses s ?u). c_obj (fst p) = oid \<and> c_badge (fst p) = Some (fst m) \<and> x \<in> snd p)) =
          (\<not> fst m \<in> cut_badges ?E ?u oid x)"
      proof (intro arg_cong[where f = Not] iffI)
        assume "\<exists>p \<in> set (cut_losses s ?u). c_obj (fst p) = oid \<and> c_badge (fst p) = Some (fst m) \<and> x \<in> snd p"
        then obtain v r where p: "(v, r) \<in> set (cut_losses s ?u)" "c_obj v = oid" "c_badge v = Some (fst m)" "x \<in> r"
          by auto
        then show "fst m \<in> cut_badges ?E ?u oid x" using vs[OF p(1)] unfolding cut_badges_def by blast
      next
        assume "fst m \<in> cut_badges ?E ?u oid x"
        then obtain cid v where v: "cid \<in> ?E" "m_caps ?u cid = Some v" "c_obj v = oid" "c_badge v = Some (fst m)"
          "x \<in> c_rights v" unfolding cut_badges_def by blast
        show "\<exists>p \<in> set (cut_losses s ?u). c_obj (fst p) = oid \<and> c_badge (fst p) = Some (fst m) \<and> x \<in> snd p"
          using vs'[OF v(2,1)] v(3-5) x by (intro bexI[of _ "(v, c_rights v \<inter> {Write, Call})"]) simp_all
      qed
    qed
    then show ?thesis using True by (cases "o_kind ob") (simp_all add: ends_cleaned_def cut_obj_def)
  next
    case False
    have "\<not> cuts_write ?E ?u oid" if "o_kind ob = Buffer"
    proof
      assume "cuts_write ?E ?u oid"
      then obtain cid v where "cid \<in> ?E" "m_caps ?u cid = Some v" "c_obj v = oid"
        unfolding cuts_write_def by blast
      then show False using kind[of cid v] ob that by simp
    qed
    then have "cut_obj pd ?E ?u oid ob = ob" by (rule cut_obj_memory[OF False])
    moreover have "ends_cleaned (cut_losses s ?u) oid ob = ob" using False unfolding ends_cleaned_def by (rule if_not_P)
    ultimately show ?thesis by (rule trans[OF _ sym, rotated])
  qed
  have "leave_servers s ?u = ?v"
  proof (rule monitor_state.equality)
    show "m_objects (leave_servers s ?u) = m_objects ?v"
    proof
      fix oid show "m_objects (leave_servers s ?u) oid = m_objects ?v oid"
        unfolding eq objs cut_caps_object[of pd ?E ?u] using obj[of oid] by (cases "m_objects ?u oid") (simp_all add: w_def)
    qed
    show "m_caps (leave_servers s ?u) = m_caps ?v" unfolding eq using caps by auto
  qed (simp_all add: eq w_def)
  also have "\<dots> = cut_caps pd (?E \<union> X) t" by (rule cut_caps_cut_caps[OF t X ends_left_holds pd])
  finally show ?thesis .
qed

text \<open>Capabilities to endpoints do not decide which buffers are lost.\<close>

lemma servers_left_mono:
  assumes X: "\<And>cid c ob. cid \<in> X \<Longrightarrow> cid \<notin> X' \<Longrightarrow> m_caps s cid = Some c \<Longrightarrow> m_objects s (c_obj c) = Some ob \<Longrightarrow>
    o_kind ob \<noteq> Buffer"
  shows "servers_left pd X s \<subseteq> servers_left pd X' s"
proof
  fix srv assume "srv \<in> servers_left pd X s"
  then obtain cid c ob where *: "srv \<noteq> pd" "m_caps s cid = Some c" "c_holder c = pd"
    "Read \<in> c_rights c \<or> Write \<in> c_rights c" "m_objects s (c_obj c) = Some ob" "o_kind ob = Buffer"
    "o_server ob = Some srv" "\<not> rw_left pd X s (c_obj c)"
    unfolding servers_left_def by blast
  have "\<not> rw_left pd X' s (c_obj c)"
  proof
    assume "rw_left pd X' s (c_obj c)"
    then obtain j d where d: "m_caps s j = Some d" "c_holder d = pd" "c_obj d = c_obj c"
      "Read \<in> c_rights d \<or> Write \<in> c_rights d \<and> j \<notin> X'" unfolding rw_left_def by blast
    then have "Write \<in> c_rights d \<and> j \<in> X \<and> j \<notin> X'" using *(8) unfolding rw_left_def by blast
    then show False using X[of j d ob] d *(5,6) by simp
  qed
  then show "srv \<in> servers_left pd X' s" using * unfolding servers_left_def by blast
qed

lemma ends_left_kind:
  "cid \<in> ends_left pd X s \<Longrightarrow> m_caps s cid = Some c \<Longrightarrow> m_objects s (c_obj c) = Some ob \<Longrightarrow> o_kind ob \<noteq> Buffer"
  by (auto simp: ends_left_def ends_at_def)

lemma ends_left_mono:
  assumes "X \<subseteq> X' \<union> ends_left pd L s"
  shows "ends_left pd X s \<subseteq> ends_left pd X' s"
proof -
  have "servers_left pd X s \<subseteq> servers_left pd X' s"
  proof (rule servers_left_mono)
    fix cid c ob assume "cid \<in> X" "cid \<notin> X'" and c: "m_caps s cid = Some c" "m_objects s (c_obj c) = Some ob"
    then have "cid \<in> ends_left pd L s" using assms by blast
    then show "o_kind ob \<noteq> Buffer" using c by (rule ends_left_kind)
  qed
  then show ?thesis unfolding ends_left_def by (rule UN_mono) (rule subset_refl)
qed

section \<open>Cutting off during the request\<close>

text \<open>
  \<open>cut_and_leave cid\<close> cuts one capability, and at once leaves the server of a buffer lost by it.
  If this is done for every capability in \<open>B\<close>, in any order, the result is the same as cutting all
  of \<open>B\<close> first and leaving the servers after.
\<close>

definition cut_and_leave :: "pd_id \<Rightarrow> cap_id \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "cut_and_leave pd cid s = cut_caps pd (ends_left pd {cid} s \<union> {cid}) s"

lemma cut_and_leave_eq:
  assumes s: "cut_inv s" and c: "m_caps s cid = Some c" "c_holder c = pd" and pd: "pd \<noteq> monitor_pd"
  shows "cut_and_leave pd cid s = leave_servers s (cut_cap c s)"
proof -
  have h: "cid \<in> holds s pd" using c by (simp add: holds_def)
  have "cut_cap c s = cut_caps pd {cid} s" using cut_by_one[OF s h pd] c by (simp add: cut_by_def)
  then show ?thesis
    using leave_servers_cut_caps[OF s refl refl refl _ pd, of "{cid}"] h by (simp add: cut_and_leave_def)
qed

definition partly_cut :: "pd_id \<Rightarrow> cap_id set \<Rightarrow> cap_id set \<Rightarrow> monitor_state \<Rightarrow> cap_id set \<Rightarrow> bool" where
  "partly_cut pd B D s X \<longleftrightarrow> D \<subseteq> X \<and> X \<subseteq> B \<union> ends_left pd B s \<and> ends_left pd X s \<subseteq> X"

lemma partly_cut_empty: "partly_cut pd B {} s {}"
proof -
  have "servers_left pd {} s = {}" unfolding servers_left_def rw_left_def by blast
  then show ?thesis by (simp add: partly_cut_def ends_left_def)
qed

lemma partly_cut_all: "partly_cut pd B B s X \<Longrightarrow> X = ends_left pd B s \<union> B"
  unfolding partly_cut_def using ends_left_mono[of B X pd B s] by blast

lemma partly_cut_step:
  assumes s: "cut_inv s" and pc: "partly_cut pd B D s X" and B: "B \<subseteq> holds s pd" and cid: "cid \<in> B"
    and pd: "pd \<noteq> monitor_pd"
  obtains X' where "partly_cut pd B (insert cid D) s X'"
    "cut_and_leave pd cid (cut_caps pd X s) = cut_caps pd X' s"
proof -
  let ?u = "cut_caps pd X s"
  let ?J = "ends_left pd {cid} ?u \<union> {cid}"
  note bnd = cut_invD(6)[OF s]
  have X: "X \<subseteq> holds s pd" using pc B ends_left_holds unfolding partly_cut_def by blast
  have left: "rw_left pd {cid} ?u oid \<longleftrightarrow> rw_left pd (insert cid X) s oid" for oid
  proof -
    have "(\<exists>c. m_caps ?u j = Some c \<and> c_holder c = pd \<and> c_obj c = oid \<and> (Read \<in> c_rights c \<or> Write \<in> c_rights c \<and> j \<notin> {cid})) \<longleftrightarrow>
        (\<exists>c. m_caps s j = Some c \<and> c_holder c = pd \<and> c_obj c = oid \<and> (Read \<in> c_rights c \<or> Write \<in> c_rights c \<and> j \<notin> insert cid X))" for j
      unfolding cut_caps_cap by (cases "m_caps s j") auto
    then show ?thesis unfolding rw_left_def by simp
  qed
  have servers: "servers_left pd {cid} ?u \<subseteq> servers_left pd (insert cid X) s"
  proof
    fix srv assume "srv \<in> servers_left pd {cid} ?u"
    then obtain j c ob where *: "srv \<noteq> pd" "m_caps ?u j = Some c" "c_holder c = pd"
      "Read \<in> c_rights c \<or> Write \<in> c_rights c" "m_objects ?u (c_obj c) = Some ob" "o_kind ob = Buffer"
      "o_server ob = Some srv" "\<not> rw_left pd {cid} ?u (c_obj c)" unfolding servers_left_def by blast
    obtain d where d: "m_caps s j = Some d" "c = (if j \<in> X then disarm d else d)" using *(2) by (elim cut_caps_capD)
    obtain ob0 where ob0: "m_objects s (c_obj c) = Some ob0" "ob = cut_obj pd X s (c_obj c) ob0"
      using *(5) by (auto simp: cut_caps_object)
    have "c_obj d = c_obj c" "c_holder d = pd" "Read \<in> c_rights d \<or> Write \<in> c_rights d"
      using d(2) *(3,4) by (auto split: if_splits)
    moreover have "m_objects s (c_obj d) = Some ob0" "o_kind ob0 = Buffer" "o_server ob0 = Some srv"
      "\<not> rw_left pd (insert cid X) s (c_obj d)"
      using ob0 *(6,7,8) calculation(1) left by simp_all
    ultimately show "srv \<in> servers_left pd (insert cid X) s"
      using *(1) d(1) unfolding servers_left_def by blast
  qed
  then have J: "?J \<subseteq> insert cid X \<union> ends_left pd (insert cid X) s" unfolding ends_left_def by auto
  have "insert cid X \<subseteq> B \<union> ends_left pd B s" using pc cid unfolding partly_cut_def by blast
  then have up: "ends_left pd (insert cid X) s \<subseteq> ends_left pd B s" by (rule ends_left_mono)
  have "ends_left pd (?J \<union> X) s \<subseteq> ends_left pd (insert cid X) s"
    by (rule ends_left_mono) (use J in blast)
  also have "\<dots> \<subseteq> ?J \<union> X"
  proof
    fix e assume "e \<in> ends_left pd (insert cid X) s"
    then obtain srv where srv: "srv \<in> servers_left pd (insert cid X) s" "e \<in> ends_at s pd srv"
      by (auto simp: ends_left_def)
    then obtain j c ob where *: "srv \<noteq> pd" "m_caps s j = Some c" "c_holder c = pd"
      "Read \<in> c_rights c \<or> Write \<in> c_rights c" "m_objects s (c_obj c) = Some ob" "o_kind ob = Buffer"
      "o_server ob = Some srv" "\<not> rw_left pd (insert cid X) s (c_obj c)" unfolding servers_left_def by blast
    show "e \<in> ?J \<union> X"
    proof (cases "rw_left pd X s (c_obj c)")
      case False
      then have "srv \<in> servers_left pd X s" using * unfolding servers_left_def by blast
      then show ?thesis using srv(2) pc unfolding partly_cut_def ends_left_def by blast
    next
      case True
      then have "has_rw_cap ?u pd (c_obj c)" using has_rw_cut_caps[OF bnd X] by simp
      then obtain i d where "m_caps ?u i = Some d" "c_holder d = pd" "c_obj d = c_obj c" "Read \<in> c_rights d \<or> Write \<in> c_rights d"
        using has_rw_cap_iff[OF bounded_cut_caps[OF bnd]] by blast
      moreover have "m_objects ?u (c_obj c) = Some (cut_obj pd X s (c_obj c) ob)" using *(5) by (simp add: cut_caps_object)
      moreover have "o_kind (cut_obj pd X s (c_obj c) ob) = Buffer" "o_server (cut_obj pd X s (c_obj c) ob) = Some srv"
        "\<not> rw_left pd {cid} ?u (c_obj c)" using *(6,7,8) left by simp_all
      ultimately have "srv \<in> servers_left pd {cid} ?u"
        using *(1) unfolding servers_left_def mem_Collect_eq by metis
      then show ?thesis using srv(2) unfolding ends_left_def by auto
    qed
  qed
  finally have "partly_cut pd B (insert cid D) s (?J \<union> X)"
    using pc J up cid unfolding partly_cut_def by blast
  moreover have "cut_and_leave pd cid ?u = cut_caps pd (?J \<union> X) s"
    unfolding cut_and_leave_def
    by (rule cut_caps_cut_caps[OF s X _ pd]) (use ends_left_holds[of pd "{cid}" ?u] cid B in auto)
  ultimately show ?thesis by (rule that)
qed

section \<open>Raising a taint\<close>

text \<open>The capabilities of \<open>pd\<close> that a taint rules out.\<close>

definition ruled_out :: "pd_id \<Rightarrow> label \<Rightarrow> monitor_state \<Rightarrow> cap_id set" where
  "ruled_out pd l s = {cid. \<exists>c ob. m_caps s cid = Some c \<and> c_holder c = pd \<and>
    (Write \<in> c_rights c \<or> Call \<in> c_rights c) \<and> m_objects s (c_obj c) = Some ob \<and> \<not> admits ob l}"

definition raise :: "pd_id \<Rightarrow> label \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "raise pd l s = s\<lparr>m_pds := (m_pds s)(pd := map_option (\<lambda>p. p\<lparr>p_taint := p_taint p \<union> l\<rparr>) (m_pds s pd))\<rparr>"

lemma raise_same [simp]:
  "m_caps (raise pd l s) = m_caps s" "m_objects (raise pd l s) = m_objects s"
  "m_next_id (raise pd l s) = m_next_id s" "m_originals (raise pd l s) = m_originals s"
  by (simp_all add: raise_def)

lemma ruled_out_holds: "ruled_out pd l s \<subseteq> holds s pd"
  by (auto simp: ruled_out_def holds_def)

lemma taint_cuts:
  assumes s: "cut_inv s" and X: "X \<subseteq> holds s pd" and pd: "pd \<noteq> monitor_pd"
  shows "fold (taint_cut_one pd l) cids (cut_caps pd X s) = cut_caps pd (X \<union> (ruled_out pd l s \<inter> set cids)) s"
  using X
proof (induction cids arbitrary: X)
  case (Cons cid cids)
  note S = cut_invD[OF s]
  let ?R = "ruled_out pd l s \<inter> {cid}"
  have "taint_cut_one pd l cid (cut_caps pd X s) = cut_caps pd (X \<union> ?R) s"
  proof (cases "cid \<in> ruled_out pd l s - X")
    case True
    then obtain c ob where c: "m_caps s cid = Some c" "c_holder c = pd" "Write \<in> c_rights c \<or> Call \<in> c_rights c"
      "m_objects s (c_obj c) = Some ob" "\<not> admits ob l" "cid \<notin> X" by (auto simp: ruled_out_def)
    have "taint_cut_one pd l cid (cut_caps pd X s) = cut_by cid (cut_caps pd X s)"
      using c by (simp add: taint_cut_one_def cut_by_def cut_caps_cap cut_caps_object)
    also have "\<dots> = cut_caps pd (insert cid X) s"
      by (rule cut_by_cut_caps[OF S(1,2) Cons.prems _ pd]) (use c in \<open>simp add: holds_def\<close>)
    finally show ?thesis using True by (simp add: Int_absorb1 Int_commute)
  next
    case False
    have "taint_cut_one pd l cid (cut_caps pd X s) = cut_caps pd X s"
    proof (cases "m_caps s cid")
      case None
      then show ?thesis by (simp add: taint_cut_one_def cut_caps_cap)
    next
      case (Some c)
      then show ?thesis using False
        by (cases "m_objects s (c_obj c)"; cases "cid \<in> X")
          (auto simp: taint_cut_one_def cut_caps_cap cut_caps_object ruled_out_def)
    qed
    moreover have "X \<union> ?R = X" using False by blast
    ultimately show ?thesis by simp
  qed
  moreover have "X \<union> ?R \<subseteq> holds s pd" using Cons.prems ruled_out_holds by blast
  ultimately have "fold (taint_cut_one pd l) (cid # cids) (cut_caps pd X s) =
      cut_caps pd (X \<union> ?R \<union> (ruled_out pd l s \<inter> set cids)) s"
    using Cons.IH[of "X \<union> ?R"] by simp
  moreover have "X \<union> ?R \<union> (ruled_out pd l s \<inter> set cids) = X \<union> (ruled_out pd l s \<inter> set (cid # cids))" by auto
  ultimately show ?case by simp
qed simp

lemma raise_inv:
  assumes s: "cut_inv s" and p: "m_pds s pd = Some p"
  shows "cut_inv (raise pd l s)"
proof -
  note S = cut_invD[OF s]
  have "pds_grow (m_pds s) (m_pds s)" using S(5) by (auto simp: pds_grow_def wf_state_parts)
  then have "base_inv (raise pd l s)"
    using grow_base[OF S(1) pds_grow_taint[where P = "m_pds s" and Q = "m_pds s" and p = pd and pd = p and l = l]] p
    by (simp add: raise_def)
  moreover have "has_badge_right (raise pd l s) = has_badge_right s" by (rule has_badge_cong) simp_all
  ultimately show ?thesis using S unfolding cut_inv_def no_copies_def no_memory_badges_def queue_has_write_def
    by simp
qed

text \<open>
  The state after a taint is raised and the servers of lost buffers are left.
\<close>

definition tainted :: "pd_id \<Rightarrow> label \<Rightarrow> monitor_state \<Rightarrow> monitor_state" where
  "tainted pd l s = leave_servers s (do_taint pd l s)"

lemma do_taint_cut_caps:
  assumes s: "cut_inv s" and flow: "inv_flow_admissible s" and p: "m_pds s pd = Some p" and pd: "pd \<noteq> monitor_pd"
  shows "do_taint pd l s = cut_caps pd (ruled_out pd (p_taint p \<union> l) s) (raise pd l s)"
proof -
  let ?T = "p_taint p \<union> l" and ?t = "raise pd l s"
  have r: "ruled_out pd ?T ?t = ruled_out pd ?T s" by (simp add: ruled_out_def)
  have en: "ensure_pd pd s = s" using p by (simp add: ensure_pd_def)
  show ?thesis
  proof (cases "l \<subseteq> p_taint p")
    case True
    then have T: "?T = p_taint p" by blast
    have "ruled_out pd ?T s = {}"
      using flow p pd unfolding ruled_out_def inv_flow_admissible_def T by blast
    moreover have "?t = s" using p T by (simp add: raise_def fun_upd_idem)
    ultimately show ?thesis using True p pd en by (simp add: do_taint_def)
  next
    case False
    have t: "s\<lparr>m_pds := (m_pds s)(pd \<mapsto> p\<lparr>p_taint := ?T\<rparr>)\<rparr> = ?t" using p by (simp add: raise_def)
    have "ruled_out pd ?T ?t \<inter> set [0..<m_next_id ?t] = ruled_out pd ?T s"
      using cut_invD(6)[OF s] unfolding r by (auto simp: ruled_out_def bounded_def)
    then have "fold (taint_cut_one pd ?T) [0..<m_next_id ?t] ?t = cut_caps pd (ruled_out pd ?T s) ?t"
      using taint_cuts[OF raise_inv[OF s p] _ pd, of "{}" l ?T "[0..<m_next_id ?t]"] by simp
    then show ?thesis using False p pd en t by (simp add: do_taint_def Let_def)
  qed
qed

lemma tainted_cut_caps:
  fixes l
  assumes s: "cut_inv s" and flow: "inv_flow_admissible s" and p: "m_pds s pd = Some p" and pd: "pd \<noteq> monitor_pd"
  defines "B \<equiv> ruled_out pd (p_taint p \<union> l) s"
  shows "tainted pd l s = cut_caps pd (ends_left pd B (raise pd l s) \<union> B) (raise pd l s)"
  unfolding tainted_def do_taint_cut_caps[OF assms(1-4)] B_def
  by (rule leave_servers_cut_caps[OF raise_inv[OF s p] _ _ _ _ pd])
    (use ruled_out_holds in \<open>auto simp: holds_def\<close>)

lemma exec_taint:
  assumes s: "cut_inv s" and flow: "inv_flow_admissible s" and p: "m_pds s pd = Some p" and pd: "pd \<noteq> monitor_pd"
  shows "exec_action (OpTaint monitor_pd pd l) s = Some (RetLabel (p_taint p \<union> l), tainted pd l s)"
proof -
  have "m_pds (do_taint pd l s) pd = Some (p\<lparr>p_taint := p_taint p \<union> l\<rparr>)"
    unfolding do_taint_cut_caps[OF assms] using p by (simp add: raise_def)
  then show ?thesis using pd by (simp add: exec_action_def exec_raw_def Let_def tainted_def)
qed
section \<open>What the state relation gives\<close>

lemma base_state_rel_cut_inv:
  assumes rel: "base_state_rel cfg m s st"
  shows "cut_inv st"
proof -
  have "c_parent c = m_originals st (c_obj c) \<and>
      (\<forall>ob. m_objects st (c_obj c) = Some ob \<and> o_kind ob \<in> {Buffer, Store} \<longrightarrow> c_badge c = None)"
    if c: "m_caps st cid = Some c" "c_holder c \<noteq> monitor_pd" for cid c
  proof -
    obtain pd sl where p: "pd < pd_cnt s m" and sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)"
      and live: "live_C (get_c_cap s m pd sl) \<noteq> 0" and match: "cap_matches cfg st pd sl (get_c_cap s m pd sl) c"
      using base_state_rel_cap_slot[OF rel c] by blast
    note C = base_state_rel_capD[OF rel p sl]
    have badge: "badge_C (get_c_cap s m pd sl) = 0 \<longleftrightarrow>
        to_kind (kind_C (get_c_obj s m (object_C (get_c_cap s m pd sl)))) \<in> {Buffer, Store}"
      using C(5) live by blast
    have "c_badge c = None" if ob: "m_objects st (c_obj c) = Some ob" "o_kind ob \<in> {Buffer, Store}" for ob
      using base_state_rel_objD[OF rel C(1)] ob badge match unfolding cap_matches_def obj_rel_def
      by (metis option.inject)
    then show ?thesis using match unfolding cap_matches_def by blast
  qed
  then show ?thesis
    using base_state_rel_parts(3,4)[OF rel]
    unfolding cut_inv_def no_copies_def no_memory_badges_def by blast
qed

end
