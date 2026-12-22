(*
 * Invariant predicates corresponding to I2-I6 in docs/spec/sandbox.md, and
 * proofs that every reachable state of the transitions in Agentic_Operations
 * satisfies them (THM-02 to THM-06 in project/plan.toml).
 * Session Agentic_seL4 is checked with Isabelle2025-2 (quick_and_dirty=false).
 *)

theory Agentic_Invariants
  imports Agentic_Operations
begin

section \<open>Invariant predicates (I2 to I6)\<close>

(* I2: Every non-monitor capability descends from the monitor's original. *)
definition inv_cdt_revocable :: "monitor_state \<Rightarrow> bool" where
  "inv_cdt_revocable s \<equiv>
    \<forall>cid c. m_caps s cid = Some c \<and> c_holder c \<noteq> monitor_pd \<longrightarrow>
      (\<exists>orig. m_originals s (c_obj c) = Some orig \<and> descends s cid orig)"

(* I3: No two live capabilities to the same object share a badge unless they
   descend from the same direct child of the monitor's original. *)
definition same_subtree :: "monitor_state \<Rightarrow> obj_id \<Rightarrow> cap_id \<Rightarrow> cap_id \<Rightarrow> bool" where
  "same_subtree s oid a b \<equiv>
    \<exists>root r orig.
      m_originals s oid = Some orig \<and>
      m_caps s root = Some r \<and>
      c_parent r = Some orig \<and>
      descends s a root \<and>
      descends s b root"

definition inv_badge_unique :: "monitor_state \<Rightarrow> bool" where
  "inv_badge_unique s \<equiv>
    \<forall>id1 c1 id2 c2 b.
      m_caps s id1 = Some c1 \<and> m_caps s id2 = Some c2 \<and>
      c_obj c1 = c_obj c2 \<and>
      c_badge c1 = Some b \<and> c_badge c2 = Some b \<longrightarrow>
        id1 = id2 \<or> same_subtree s (c_obj c1) id1 id2"

(* I4: Every derived capability has rights no wider than its parent. *)
definition inv_rights_monotonic :: "monitor_state \<Rightarrow> bool" where
  "inv_rights_monotonic s \<equiv>
    \<forall>cid c pid p.
      m_caps s cid = Some c \<and> c_parent c = Some pid \<and> m_caps s pid = Some p \<longrightarrow>
        c_rights c \<subseteq> c_rights p"

(* I5: A non-monitor domain holds Write or Call only if its taint is admitted
   by the target object's clearance. *)
definition inv_flow_admissible :: "monitor_state \<Rightarrow> bool" where
  "inv_flow_admissible s \<equiv>
    \<forall>cid c obj pd.
      m_caps s cid = Some c \<and> c_holder c \<noteq> monitor_pd \<and>
      m_objects s (c_obj c) = Some obj \<and>
      m_pds s (c_holder c) = Some pd \<and>
      (Write \<in> c_rights c \<or> Call \<in> c_rights c) \<longrightarrow>
        admits obj (p_taint pd)"

(* I6: Domain taint never decreases across a transition from s to s'. *)
definition inv_taint_monotonic :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "inv_taint_monotonic s s' \<equiv>
    \<forall>pd_name p. m_pds s pd_name = Some p \<longrightarrow>
      (\<exists>p'. m_pds s' pd_name = Some p' \<and> p_taint p \<subseteq> p_taint p')"

section \<open>Facts about derivation\<close>

lemma descends_live:
  "descends s x r \<Longrightarrow> m_caps s x \<noteq> None \<and> m_caps s r \<noteq> None"
  by (induction rule: descends.induct) auto

lemma descends_trans:
  "descends s x y \<Longrightarrow> descends s y r \<Longrightarrow> descends s x r"
  by (induction rule: descends.induct) (auto intro: descends_step)

lemma descends_root:
  assumes "descends s x r" "m_caps s x = Some c" "c_parent c = None"
  shows "r = x"
  using assms by (cases rule: descends.cases) auto

(* Chains survive any change that keeps the parent links along them. *)
lemma descends_frame:
  assumes "descends s x r"
    and "\<And>y c. descends s x y \<Longrightarrow> m_caps s y = Some c \<Longrightarrow>
           \<exists>c'. m_caps s' y = Some c' \<and> c_parent c' = c_parent c"
  shows "descends s' x r"
  using assms
proof (induction rule: descends.induct)
  case (descends_refl cid c)
  then obtain c' where "m_caps s' cid = Some c'"
    using descends.descends_refl by blast
  then show ?case by (rule descends.descends_refl)
next
  case (descends_step cid c pid root)
  from descends_step.hyps(1) obtain c' where
    c': "m_caps s' cid = Some c'" "c_parent c' = c_parent c"
    using descends_step.prems descends.descends_refl by blast
  have "descends s' pid root"
    using descends_step.IH descends_step.prems descends_step.hyps(1,2)
    by (blast intro: descends.descends_step)
  then show ?case
    using c' descends_step.hyps(2) by (auto intro: descends.descends_step)
qed

lemma descends_same_caps:
  assumes "m_caps s' = m_caps s"
  shows "descends s' = descends s"
proof (intro ext iffI)
  show "descends s x r" if "descends s' x r" for x r
    using that by (rule descends_frame) (simp add: assms)
  show "descends s' x r" if "descends s x r" for x r
    using that by (rule descends_frame) (simp add: assms)
qed

(* No capability descends from its own child, given a root above it. *)
lemma descends_acyclic:
  assumes "descends s x r" "m_caps s r = Some rc" "c_parent rc = None"
  shows "m_caps s k = Some ck \<Longrightarrow> c_parent ck = Some x \<Longrightarrow> \<not> descends s x k"
  using assms
proof (induction arbitrary: k ck rule: descends.induct)
  case (descends_refl cid c)
  then show ?case by (metis descends_root option.distinct(1) option.sel)
next
  case (descends_step cid c pid root)
  show ?case
  proof
    assume "descends s cid k"
    then have "descends s cid cid \<and> (k = cid \<or> descends s pid k)"
      using descends_step.hyps(1,2)
      by (cases rule: descends.cases) (auto intro: descends.descends_refl)
    moreover have "\<not> descends s pid cid"
      using descends_step by blast
    moreover have "descends s k cid"
      using descends_step.prems(1,2) descends_step.hyps(1)
      by (blast intro: descends.intros)
    ultimately show False
      using descends_step by (metis descends_trans option.inject)
  qed
qed

(* Anything strictly below r reaches it through a direct child of r. *)
lemma descends_via_child:
  assumes "descends s x r" "x \<noteq> r"
  shows "\<exists>k ck. m_caps s k = Some ck \<and> c_parent ck = Some r \<and> descends s x k"
  using assms
  by (induction rule: descends.induct) (metis descends.intros)+

section \<open>Well-formed states\<close>

(* What I2 to I6 leave implicit: every capability names an object the monitor
   knows and a domain it knows, and the originals are intact. Without this,
   inv_flow_admissible says nothing about a capability whose object or holder
   is missing. *)
definition wf_state :: "monitor_state \<Rightarrow> bool" where
  "wf_state s \<equiv>
    (\<forall>oid orig. m_originals s oid = Some orig \<longrightarrow>
      (\<exists>c. m_caps s orig = Some c \<and> c_holder c = monitor_pd \<and> c_obj c = oid \<and>
           c_rights c = UNIV \<and> c_badge c = None \<and> c_parent c = None)) \<and>
    (\<forall>oid ob. m_objects s oid = Some ob \<longrightarrow>
      m_originals s oid \<noteq> None \<and> (o_kind ob = Sanitiser \<longrightarrow> o_clearance ob = None)) \<and>
    (\<forall>cid c. m_caps s cid = Some c \<longrightarrow>
      m_objects s (c_obj c) \<noteq> None \<and>
      (c_holder c \<noteq> monitor_pd \<longrightarrow> m_pds s (c_holder c) \<noteq> None) \<and>
      (\<exists>orig. m_originals s (c_obj c) = Some orig \<and> descends s cid orig))"

definition inv_struct :: "monitor_state \<Rightarrow> bool" where
  "inv_struct s \<equiv> wf_state s \<and> inv_rights_monotonic s \<and> inv_badge_unique s"

definition inv_all :: "monitor_state \<Rightarrow> bool" where
  "inv_all s \<equiv> inv_struct s \<and> inv_flow_admissible s"

lemma wf_original:
  assumes "wf_state s" "m_originals s oid = Some orig"
  obtains c where "m_caps s orig = Some c" "c_holder c = monitor_pd" "c_obj c = oid"
    "c_rights c = UNIV" "c_badge c = None" "c_parent c = None"
  using assms unfolding wf_state_def by blast

lemma wf_cap:
  assumes "wf_state s" "m_caps s cid = Some c"
  obtains orig ob where "m_originals s (c_obj c) = Some orig" "descends s cid orig"
    "m_objects s (c_obj c) = Some ob"
    "c_holder c \<noteq> monitor_pd \<Longrightarrow> m_pds s (c_holder c) \<noteq> None"
  using assms unfolding wf_state_def by blast

section \<open>Changes that preserve the invariants\<close>

(* Object updates that leave kind and clearance alone. *)
definition same_policy :: "monitor_state \<Rightarrow> monitor_state \<Rightarrow> bool" where
  "same_policy s s' \<equiv>
    \<forall>oid. rel_option (\<lambda>a b. o_kind a = o_kind b \<and> o_clearance a = o_clearance b)
            (m_objects s oid) (m_objects s' oid)"

lemma same_policyD:
  assumes "same_policy s s'"
  shows "m_objects s' oid = Some ob' \<Longrightarrow>
           \<exists>ob. m_objects s oid = Some ob \<and> o_kind ob = o_kind ob' \<and> o_clearance ob = o_clearance ob'"
    and "m_objects s oid \<noteq> None \<Longrightarrow> m_objects s' oid \<noteq> None"
proof -
  have rel: "rel_option (\<lambda>a b. o_kind a = o_kind b \<and> o_clearance a = o_clearance b)
              (m_objects s oid) (m_objects s' oid)"
    using assms unfolding same_policy_def by blast
  show "m_objects s' oid = Some ob' \<Longrightarrow>
          \<exists>ob. m_objects s oid = Some ob \<and> o_kind ob = o_kind ob' \<and> o_clearance ob = o_clearance ob'"
    using rel by (auto simp: option_rel_Some2)
  show "m_objects s oid \<noteq> None \<Longrightarrow> m_objects s' oid \<noteq> None"
    using rel by (auto simp: option_rel_Some1)
qed

lemma same_policy_refl [simp]: "m_objects s' = m_objects s \<Longrightarrow> same_policy s s'"
  by (simp add: same_policy_def option.rel_refl)

lemma admits_clearance: "o_clearance a = o_clearance b \<Longrightarrow> admits a = admits b"
  by (simp add: admits_def fun_eq_iff)

(* Capabilities in D go and the rest lose at most some rights. A capability
   that loses rights must have no surviving children. *)
lemma inv_struct_shrink:
  assumes inv: "inv_struct s"
    and orig: "m_originals s' = m_originals s"
    and pol: "same_policy s s'"
    and pds: "\<And>d. m_pds s d \<noteq> None \<Longrightarrow> m_pds s' d \<noteq> None"
    and gone: "\<And>x. x \<in> D \<Longrightarrow> m_caps s' x = None"
    and kept: "\<And>x. x \<notin> D \<Longrightarrow> rel_option (\<lambda>c c'. c_holder c' = c_holder c \<and> c_obj c' = c_obj c \<and>
                 c_badge c' = c_badge c \<and> c_parent c' = c_parent c \<and> c_rights c' \<subseteq> c_rights c)
                 (m_caps s x) (m_caps s' x)"
    and closed: "\<And>x y. descends s x y \<Longrightarrow> y \<in> D \<Longrightarrow> x \<in> D"
    and origs: "\<And>oid i. m_originals s oid = Some i \<Longrightarrow> i \<notin> D \<and> m_caps s' i = m_caps s i"
    and childless: "\<And>x k ck. m_caps s' x \<noteq> m_caps s x \<Longrightarrow> m_caps s k = Some ck \<Longrightarrow>
                      c_parent ck = Some x \<Longrightarrow> k \<in> D"
  shows "inv_struct s'"
proof -
  have wf: "wf_state s" and rm: "inv_rights_monotonic s" and bu: "inv_badge_unique s"
    using inv by (auto simp: inv_struct_def)
  have old: "\<exists>c. x \<notin> D \<and> m_caps s x = Some c \<and> c_holder c' = c_holder c \<and> c_obj c' = c_obj c \<and>
                 c_badge c' = c_badge c \<and> c_parent c' = c_parent c \<and> c_rights c' \<subseteq> c_rights c"
    if "m_caps s' x = Some c'" for x c'
    using gone[of x] kept[of x] that by (cases "x \<in> D") (auto simp: option_rel_Some2)
  have desc: "descends s' x r" if "descends s x r" "x \<notin> D" for x r
    using that(1)
  proof (rule descends_frame)
    fix y c assume "descends s x y" "m_caps s y = Some c"
    then show "\<exists>c'. m_caps s' y = Some c' \<and> c_parent c' = c_parent c"
      using closed that(2) kept[of y] by (auto simp: option_rel_Some1)
  qed
  have "wf_state s'"
    unfolding wf_state_def
  proof (intro conjI allI impI)
    fix oid i assume "m_originals s' oid = Some i"
    then show "\<exists>c. m_caps s' i = Some c \<and> c_holder c = monitor_pd \<and> c_obj c = oid \<and>
                 c_rights c = UNIV \<and> c_badge c = None \<and> c_parent c = None"
      using wf origs orig by (metis wf_original)
  next
    fix oid ob assume "m_objects s' oid = Some ob"
    then show "m_originals s' oid \<noteq> None" "o_kind ob = Sanitiser \<Longrightarrow> o_clearance ob = None"
      using same_policyD(1)[OF pol] wf orig unfolding wf_state_def by metis+
  next
    fix cid c' assume "m_caps s' cid = Some c'"
    from old[OF this] obtain c where c: "cid \<notin> D" "m_caps s cid = Some c"
      "c_holder c' = c_holder c" "c_obj c' = c_obj c" by blast
    from wf c(2) obtain i ob where i: "m_originals s (c_obj c) = Some i" "descends s cid i"
      "m_objects s (c_obj c) = Some ob"
      "c_holder c \<noteq> monitor_pd \<Longrightarrow> m_pds s (c_holder c) \<noteq> None"
      by (rule wf_cap) blast
    show "m_objects s' (c_obj c') \<noteq> None"
      using same_policyD(2)[OF pol] i(3) c(4) by simp
    show "c_holder c' \<noteq> monitor_pd \<Longrightarrow> m_pds s' (c_holder c') \<noteq> None"
      using i(4) c(3) pds by simp
    show "\<exists>orig. m_originals s' (c_obj c') = Some orig \<and> descends s' cid orig"
      using i desc c orig by auto
  qed
  moreover have "inv_rights_monotonic s'"
    unfolding inv_rights_monotonic_def
  proof (intro allI impI, elim conjE)
    fix cid c' pid p'
    assume a: "m_caps s' cid = Some c'" "c_parent c' = Some pid" "m_caps s' pid = Some p'"
    from old[OF a(1)] obtain c where c: "cid \<notin> D" "m_caps s cid = Some c"
      "c_parent c = Some pid" "c_rights c' \<subseteq> c_rights c" using a(2) by auto
    then have "m_caps s pid = Some p'"
      using childless[of pid cid c] a(3) by metis
    then show "c_rights c' \<subseteq> c_rights p'"
      using rm c unfolding inv_rights_monotonic_def by blast
  qed
  moreover have "inv_badge_unique s'"
    unfolding inv_badge_unique_def
  proof (intro allI impI, elim conjE)
    fix x a' y b' b
    assume a: "m_caps s' x = Some a'" "m_caps s' y = Some b'" "c_obj a' = c_obj b'"
      "c_badge a' = Some b" "c_badge b' = Some b"
    from old[OF a(1)] old[OF a(2)] obtain ca cb where
      c: "x \<notin> D" "m_caps s x = Some ca" "c_obj a' = c_obj ca" "c_badge ca = Some b"
         "y \<notin> D" "m_caps s y = Some cb" "c_obj ca = c_obj cb" "c_badge cb = Some b"
      using a(3-5) by metis
    then have "x = y \<or> same_subtree s (c_obj ca) x y"
      using bu unfolding inv_badge_unique_def by blast
    then show "x = y \<or> same_subtree s' (c_obj a') x y"
    proof
      assume "same_subtree s (c_obj ca) x y"
      then obtain root r i where r: "m_originals s (c_obj ca) = Some i" "m_caps s root = Some r"
        "c_parent r = Some i" "descends s x root" "descends s y root"
        unfolding same_subtree_def by blast
      have "root \<notin> D" using closed r(4) c(1) by blast
      then obtain r' where "m_caps s' root = Some r'" "c_parent r' = Some i"
        using kept[of root] r(2,3) by (auto simp: option_rel_Some1)
      then have "same_subtree s' (c_obj ca) x y"
        unfolding same_subtree_def using r c orig desc by metis
      then show ?thesis using c(3) by simp
    qed simp
  qed
  ultimately show ?thesis by (simp add: inv_struct_def)
qed

lemma inv_flow_shrink:
  assumes "inv_flow_admissible s" "same_policy s s'" "m_pds s' = m_pds s"
    and "\<And>x c'. m_caps s' x = Some c' \<Longrightarrow>
           \<exists>c. m_caps s x = Some c \<and> c_holder c' = c_holder c \<and> c_obj c' = c_obj c \<and>
               c_rights c' \<subseteq> c_rights c"
  shows "inv_flow_admissible s'"
  unfolding inv_flow_admissible_def
proof (intro allI impI, elim conjE)
  fix x c' ob' pd
  assume a: "m_caps s' x = Some c'" "c_holder c' \<noteq> monitor_pd"
    "m_objects s' (c_obj c') = Some ob'" "m_pds s' (c_holder c') = Some pd"
    "Write \<in> c_rights c' \<or> Call \<in> c_rights c'"
  from assms(4)[OF a(1)] obtain c where c: "m_caps s x = Some c" "c_holder c' = c_holder c"
    "c_obj c' = c_obj c" "c_rights c' \<subseteq> c_rights c" by blast
  from same_policyD(1)[OF assms(2) a(3)] obtain ob where
    ob: "m_objects s (c_obj c) = Some ob" "o_clearance ob = o_clearance ob'"
    using c(3) by auto
  have "admits ob (p_taint pd)"
    using assms(1) c ob(1) a(2,4,5) unfolding inv_flow_admissible_def assms(3)
    by (metis subsetD)
  then show "admits ob' (p_taint pd)" using admits_clearance[OF ob(2)] by simp
qed

(* Updates that touch neither capabilities, clearances nor taints. *)
lemma inv_all_same_policy:
  assumes "inv_all s" "m_caps s' = m_caps s" "m_originals s' = m_originals s"
    "m_pds s' = m_pds s" "same_policy s s'"
  shows "inv_all s'"
proof -
  have "inv_struct s'"
    by (rule inv_struct_shrink[where s = s and D = "{}"])
       (use assms in \<open>auto simp: inv_all_def option.rel_refl\<close>)
  moreover have "inv_flow_admissible s'"
    by (rule inv_flow_shrink[where s = s]) (use assms in \<open>auto simp: inv_all_def\<close>)
  ultimately show ?thesis by (simp add: inv_all_def)
qed

lemma same_policy_upd_obj:
  assumes "\<And>ob. o_kind (f ob) = o_kind ob \<and> o_clearance (f ob) = o_clearance ob"
  shows "same_policy s (upd_obj oid f s)"
  using assms unfolding same_policy_def upd_obj_def
  by (auto simp: option.rel_map intro!: option.rel_refl)

lemma inv_all_upd_obj:
  assumes "inv_all s"
    and "\<And>ob. o_kind (f ob) = o_kind ob \<and> o_clearance (f ob) = o_clearance ob"
  shows "inv_all (upd_obj oid f s)"
  using assms(1) _ _ _ same_policy_upd_obj[OF assms(2)]
  by (rule inv_all_same_policy) (simp_all add: upd_obj_def)

lemma clean_obj_policy [simp]:
  "o_kind (clean_obj caps lost oid ob) = o_kind ob"
  "o_clearance (clean_obj caps lost oid ob) = o_clearance ob"
  by (auto simp: clean_obj_def Let_def split: obj_kind.split)

lemma cleanup_simps [simp]:
  "m_caps (cleanup lost s) = m_caps s"
  "m_pds (cleanup lost s) = m_pds s"
  "m_originals (cleanup lost s) = m_originals s"
  by (simp_all add: cleanup_def)

lemma same_policy_cleanup:
  "m_objects t = m_objects s \<Longrightarrow> same_policy s (cleanup lost t)"
  by (auto simp: same_policy_def cleanup_def option.rel_map intro!: option.rel_refl)

lemma inv_all_ensure_pd:
  assumes "inv_all s"
  shows "inv_all (ensure_pd d s)"
proof (cases "m_pds s d")
  case None
  let ?s' = "ensure_pd d s"
  have eq: "m_caps ?s' = m_caps s" "m_originals ?s' = m_originals s" "m_objects ?s' = m_objects s"
    using None by (simp_all add: ensure_pd_def)
  have "inv_struct ?s'"
    by (rule inv_struct_shrink[where s = s and D = "{}"])
       (use assms eq None in \<open>auto simp: inv_all_def option.rel_refl ensure_pd_def\<close>)
  moreover have "inv_flow_admissible ?s'"
    using assms None unfolding inv_all_def inv_flow_admissible_def eq
    by (auto simp: ensure_pd_def new_pd_def admits_def split: option.split)
  ultimately show ?thesis by (simp add: inv_all_def)
qed (use assms in \<open>simp add: ensure_pd_def\<close>)

lemma ensure_pd_simps [simp]:
  "m_caps (ensure_pd d s) = m_caps s"
  "m_originals (ensure_pd d s) = m_originals s"
  "m_objects (ensure_pd d s) = m_objects s"
  "m_pds (ensure_pd d s) d \<noteq> None"
  "taint_of (ensure_pd d s) d' = taint_of s d'"
  by (auto simp: ensure_pd_def taint_of_def new_pd_def split: option.split)

section \<open>Every operation preserves the invariants\<close>

(* Deleting a set of capabilities that is closed under descent and leaves the
   originals alone, possibly while raising taints. *)
lemma inv_struct_delete:
  assumes "inv_struct s"
    and "\<And>x y. descends s x y \<Longrightarrow> y \<in> D \<Longrightarrow> x \<in> D"
    and "\<And>oid i. m_originals s oid = Some i \<Longrightarrow> i \<notin> D"
    and "m_caps t = m_caps s" "m_originals t = m_originals s" "m_objects t = m_objects s"
    and "\<And>d. m_pds s d \<noteq> None \<Longrightarrow> m_pds t d \<noteq> None"
  shows "inv_struct (delete_caps D t)"
proof (rule inv_struct_shrink[OF assms(1), where D = D])
  show "same_policy s (delete_caps D t)"
    unfolding delete_caps_def by (rule same_policy_cleanup) (simp add: assms)
  show "k \<in> D" if "m_caps (delete_caps D t) x \<noteq> m_caps s x" "m_caps s k = Some ck"
    "c_parent ck = Some x" for x k ck
  proof -
    from that(1) have x: "x \<in> D \<and> m_caps s x \<noteq> None"
      by (cases "m_caps s x") (auto simp: delete_caps_def assms restrict_map_def split: if_splits)
    then have "descends s k x"
      using that(2,3) by (blast intro: descends.intros)
    then show ?thesis using assms(2) x by blast
  qed
qed (use assms in \<open>auto simp: delete_caps_def restrict_map_def option.rel_refl\<close>)

lemma subtree_no_original:
  assumes "wf_state s" "m_originals s oid = Some i"
    "m_caps s cid = Some c" "c_holder c \<noteq> monitor_pd"
  shows "\<not> descends s i cid"
  using assms by (metis descends_root option.inject wf_original)

lemma inv_all_revoke:
  assumes "inv_all s" "m_caps s cid = Some c" "c_holder c \<noteq> monitor_pd"
  shows "inv_all (revoke_cap cid s)"
proof -
  have "inv_struct (revoke_cap cid s)"
    unfolding revoke_cap_def
  proof (rule inv_struct_delete[where s = s])
    show "i \<notin> subtree s cid" if "m_originals s oid = Some i" for oid i
      using subtree_no_original[OF _ that assms(2,3)] assms(1)
      by (simp add: subtree_def inv_all_def inv_struct_def)
  qed (use assms(1) in \<open>auto simp: inv_all_def subtree_def intro: descends_trans\<close>)
  moreover have "inv_flow_admissible (revoke_cap cid s)"
  proof (rule inv_flow_shrink[where s = s])
    show "same_policy s (revoke_cap cid s)"
      unfolding revoke_cap_def delete_caps_def by (rule same_policy_cleanup) simp
  qed (use assms(1) in \<open>auto simp: inv_all_def revoke_cap_def delete_caps_def restrict_map_def
         split: if_splits\<close>)
  ultimately show ?thesis by (simp add: inv_all_def)
qed

lemma inv_all_narrow:
  assumes "inv_all s" "m_caps s cid = Some c" "c_holder c \<noteq> monitor_pd" "R \<subseteq> c_rights c"
  shows "inv_all (narrow_cap cid c R s)"
proof -
  let ?D = "subtree s cid - {cid}" and ?s' = "narrow_cap cid c R s"
  have wf: "wf_state s" using assms(1) by (simp add: inv_all_def inv_struct_def)
  have caps: "m_caps ?s' = (m_caps s |` (- ?D))(cid \<mapsto> c\<lparr> c_rights := R \<rparr>)"
    and rest: "m_originals ?s' = m_originals s" "m_pds ?s' = m_pds s"
    by (simp_all add: narrow_cap_def Let_def)
  from wf assms(2) obtain i where i: "m_originals s (c_obj c) = Some i" "descends s cid i"
    by (rule wf_cap)
  from wf i(1) obtain ic where ic: "m_caps s i = Some ic" "c_parent ic = None"
    by (rule wf_original)
  have acyc: "\<not> descends s cid k" if "m_caps s k = Some ck" "c_parent ck = Some cid" for k ck
    using descends_acyclic[OF i(2) ic that] .
  have pol: "same_policy s ?s'"
    unfolding narrow_cap_def Let_def by (rule same_policy_cleanup) simp
  have "inv_struct ?s'"
  proof (rule inv_struct_shrink[where s = s and D = ?D])
    show "x \<in> ?D" if d: "descends s x y" and y: "y \<in> ?D" for x y
    proof -
      from y have yc: "descends s y cid" "y \<noteq> cid" by (auto simp: subtree_def)
      from descends_via_child[OF yc] obtain k ck where
        k: "m_caps s k = Some ck" "c_parent ck = Some cid" "descends s y k" by blast
      have "x \<noteq> cid" using acyc[OF k(1,2)] descends_trans[OF d k(3)] by blast
      then show ?thesis using descends_trans[OF d yc(1)] by (simp add: subtree_def)
    qed
    show "i \<notin> ?D \<and> m_caps ?s' i = m_caps s i" if "m_originals s oid = Some i" for oid i
    proof -
      have "\<not> descends s i cid" using subtree_no_original[OF wf that assms(2,3)] .
      moreover have "i \<noteq> cid" using wf that assms(2,3) by (metis option.inject wf_original)
      ultimately show ?thesis by (simp add: caps subtree_def restrict_map_def)
    qed
    show "k \<in> ?D" if ch: "m_caps ?s' x \<noteq> m_caps s x" and k: "m_caps s k = Some ck"
      "c_parent ck = Some x" for x k ck
    proof -
      have x: "x = cid \<or> x \<in> ?D"
        using ch by (auto simp: caps restrict_map_def split: if_splits)
      then have "descends s x cid"
        using assms(2) by (auto simp: subtree_def intro: descends.descends_refl)
      then have "descends s k cid" using k by (blast intro: descends_step)
      moreover have "k \<noteq> cid"
      proof
        assume "k = cid"
        then have "c_parent c = Some x" using k assms(2) by simp
        then have "descends s cid x"
          using assms(2) descends_live[OF \<open>descends s x cid\<close>] by (auto intro: descends.intros)
        show False
        proof (cases "x = cid")
          case True
          then show False using acyc[OF k(1)] k(2) \<open>k = cid\<close> \<open>descends s x cid\<close> by simp
        next
          case False
          from descends_via_child[OF \<open>descends s x cid\<close> False] obtain j cj where
            "m_caps s j = Some cj" "c_parent cj = Some cid" "descends s x j" by blast
          then show False using acyc descends_trans[OF \<open>descends s cid x\<close>] by blast
        qed
      qed
      ultimately show ?thesis by (simp add: subtree_def)
    qed
  qed (use assms rest pol in \<open>auto simp: inv_all_def caps restrict_map_def option.rel_refl\<close>)
  moreover have "inv_flow_admissible ?s'"
    by (rule inv_flow_shrink[where s = s])
       (use assms pol rest in \<open>auto simp: inv_all_def caps restrict_map_def split: if_splits\<close>)
  ultimately show ?thesis by (simp add: inv_all_def)
qed

lemma set_taint_simps [simp]:
  "m_caps (set_taint d T s) = m_caps s"
  "m_originals (set_taint d T s) = m_originals s"
  "m_objects (set_taint d T s) = m_objects s"
  by (simp_all add: set_taint_def)

lemma inv_all_taint:
  assumes "inv_all s0" "d \<noteq> monitor_pd"
  shows "inv_all (taint_pd d L s0)"
proof -
  define s where "s = ensure_pd d s0"
  define T where "T = taint_of s d \<union> L"
  let ?D = "cut_off s d T" and ?t = "set_taint d T s"
  have inv: "inv_all s" using assms(1) by (simp add: s_def inv_all_ensure_pd)
  then have wf: "wf_state s" by (simp add: inv_all_def inv_struct_def)
  show ?thesis
  proof (cases "L \<subseteq> taint_of s d")
    case True
    then show ?thesis using inv by (simp add: taint_pd_def s_def Let_def)
  next
    case False
    then have eq: "taint_pd d L s0 = delete_caps ?D ?t"
      by (simp add: taint_pd_def s_def T_def Let_def)
    have "inv_struct (delete_caps ?D ?t)"
    proof (rule inv_struct_delete[where s = s])
      show "i \<notin> ?D" if "m_originals s oid = Some i" for oid i
        using subtree_no_original[OF wf that] assms(2) by (auto simp: cut_off_def)
      show "x \<in> ?D" if "descends s x y" "y \<in> ?D" for x y
        using that descends_trans unfolding cut_off_def by blast
    qed (use inv in \<open>auto simp: inv_all_def set_taint_def\<close>)
    moreover have "inv_flow_admissible (delete_caps ?D ?t)"
      unfolding inv_flow_admissible_def
    proof (intro allI impI, elim conjE)
      fix x c ob' pd
      assume a: "m_caps (delete_caps ?D ?t) x = Some c" "c_holder c \<noteq> monitor_pd"
        "m_objects (delete_caps ?D ?t) (c_obj c) = Some ob'"
        "m_pds (delete_caps ?D ?t) (c_holder c) = Some pd"
        "Write \<in> c_rights c \<or> Call \<in> c_rights c"
      from a(1) have c: "m_caps s x = Some c" "x \<notin> ?D"
        by (auto simp: delete_caps_def restrict_map_def split: if_splits)
      from a(3) obtain ob where ob: "m_objects s (c_obj c) = Some ob" "admits ob = admits ob'"
        using admits_clearance[OF clean_obj_policy(2)]
        by (auto simp: delete_caps_def cleanup_def)
      show "admits ob' (p_taint pd)"
      proof (cases "c_holder c = d")
        case True
        have "admits ob T"
          using c a(5) ob(1) True unfolding cut_off_def by (auto intro: descends.descends_refl)
        moreover have "p_taint pd = T"
          using a(4) True by (auto simp: delete_caps_def set_taint_def)
        ultimately show ?thesis using ob(2) by simp
      next
        case False
        then have "m_pds s (c_holder c) = Some pd"
          using a(4) by (simp add: delete_caps_def set_taint_def)
        then show ?thesis
          using inv c(1) a(2,5) ob unfolding inv_all_def inv_flow_admissible_def by metis
      qed
    qed
    ultimately show ?thesis by (simp add: eq inv_all_def)
  qed
qed

lemma inv_all_add_cap:
  assumes inv: "inv_all s0" and new: "m_caps s0 cid = None"
    and par: "m_caps s0 pid = Some p" "c_obj p = oid" "R \<subseteq> c_rights p"
    and ob: "m_objects s0 oid = Some ob" "flow_ok s0 d ob R"
    and bdg: "b = c_badge p \<or> b = None \<or> (\<exists>n. b = Some n \<and> fresh_badge s0 oid n)"
  shows "inv_all (add_cap cid d oid R b pid s0)"
proof -
  define s where "s = ensure_pd d s0"
  let ?n = "\<lparr> c_id = cid, c_holder = d, c_obj = oid, c_rights = R, c_badge = b, c_parent = Some pid \<rparr>"
  let ?s' = "add_cap cid d oid R b pid s0"
  have invs: "inv_all s" using inv by (simp add: s_def inv_all_ensure_pd)
  then have wf: "wf_state s" and rm: "inv_rights_monotonic s" and bu: "inv_badge_unique s"
    and fl: "inv_flow_admissible s" by (auto simp: inv_all_def inv_struct_def)
  have eq: "m_caps ?s' = (m_caps s)(cid \<mapsto> ?n)" "m_originals ?s' = m_originals s"
    "m_objects ?s' = m_objects s" "m_pds ?s' = m_pds s"
    by (simp_all add: add_cap_def s_def Let_def)
  have cid: "m_caps s cid = None" and pid: "m_caps s pid = Some p" and "pid \<noteq> cid"
    using new par by (auto simp: s_def)
  have live_parent: "k \<noteq> cid" if "m_caps s x = Some c" "c_parent c = Some k" for x c k
  proof -
    from wf that(1) obtain i where i: "m_originals s (c_obj c) = Some i" "descends s x i"
      by (rule wf_cap)
    from wf i(1) obtain ic where "m_caps s i = Some ic" "c_parent ic = None" by (rule wf_original)
    with i(2) that have "descends s k i"
      by (auto elim: descends.cases)
    then show ?thesis using descends_live cid by blast
  qed
  have desc: "descends ?s' x r" if "descends s x r" for x r
    using that
  proof (rule descends_frame)
    fix y c assume "m_caps s y = Some c"
    then show "\<exists>c'. m_caps ?s' y = Some c' \<and> c_parent c' = c_parent c" using cid by (auto simp: eq)
  qed
  have desc_new: "descends ?s' cid r" if "descends s pid r" for r
    using desc[OF that] descends_step[of ?s' cid ?n pid r] by (simp add: eq)
  from wf pid obtain i where i: "m_originals s oid = Some i" "descends s pid i"
    using par(2) by (metis wf_cap)
  from wf i(1) obtain ic where ic: "m_caps s i = Some ic" "c_badge ic = None" "c_parent ic = None"
    by (rule wf_original)
  have "wf_state ?s'"
    unfolding wf_state_def
  proof (intro conjI allI impI)
    fix oid' j assume "m_originals ?s' oid' = Some j"
    then have j: "m_originals s oid' = Some j" by (simp add: eq)
    from wf j obtain c where "m_caps s j = Some c" "c_holder c = monitor_pd" "c_obj c = oid'"
      "c_rights c = UNIV" "c_badge c = None" "c_parent c = None" by (rule wf_original)
    then show "\<exists>c. m_caps ?s' j = Some c \<and> c_holder c = monitor_pd \<and> c_obj c = oid' \<and>
                 c_rights c = UNIV \<and> c_badge c = None \<and> c_parent c = None"
      using cid by (auto simp: eq)
  next
    fix oid' ob' assume "m_objects ?s' oid' = Some ob'"
    then show "m_originals ?s' oid' \<noteq> None" "o_kind ob' = Sanitiser \<Longrightarrow> o_clearance ob' = None"
      using wf unfolding eq wf_state_def by blast+
  next
    fix x c assume x: "m_caps ?s' x = Some c"
    have "m_objects s (c_obj c) \<noteq> None \<and> (c_holder c \<noteq> monitor_pd \<longrightarrow> m_pds s (c_holder c) \<noteq> None) \<and>
      (\<exists>orig. m_originals s (c_obj c) = Some orig \<and> descends ?s' x orig)"
    proof (cases "x = cid")
      case True
      then have "c = ?n" using x by (simp add: eq)
      then show ?thesis using True i desc_new ob(1) by (auto simp: s_def)
    next
      case False
      then have "m_caps s x = Some c" using x by (simp add: eq)
      then show ?thesis using wf desc unfolding wf_state_def by blast
    qed
    then show "m_objects ?s' (c_obj c) \<noteq> None"
      "c_holder c \<noteq> monitor_pd \<Longrightarrow> m_pds ?s' (c_holder c) \<noteq> None"
      "\<exists>orig. m_originals ?s' (c_obj c) = Some orig \<and> descends ?s' x orig"
      by (simp_all add: eq)
  qed
  moreover have "inv_rights_monotonic ?s'"
    unfolding inv_rights_monotonic_def
  proof (intro allI impI, elim conjE)
    fix x c k q assume a: "m_caps ?s' x = Some c" "c_parent c = Some k" "m_caps ?s' k = Some q"
    show "c_rights c \<subseteq> c_rights q"
    proof (cases "x = cid")
      case True
      then show ?thesis using a pid par(3) \<open>pid \<noteq> cid\<close> by (auto simp: eq)
    next
      case False
      then have "m_caps s x = Some c" using a by (simp add: eq)
      moreover from this have "m_caps s k = Some q" using live_parent a by (simp add: eq)
      ultimately show ?thesis using rm a(2) unfolding inv_rights_monotonic_def by blast
    qed
  qed
  moreover have "inv_badge_unique ?s'"
  proof -
    have sub: "same_subtree ?s' oid' x y" if "same_subtree s oid' x y" for oid' x y
    proof -
      from that obtain root r j where "m_originals s oid' = Some j" "m_caps s root = Some r"
        "c_parent r = Some j" "descends s x root" "descends s y root"
        unfolding same_subtree_def by blast
      moreover from this have "m_caps ?s' root = Some r" using cid by (auto simp: eq)
      ultimately show ?thesis unfolding same_subtree_def eq(2) using desc by blast
    qed
    have new_sub: "same_subtree ?s' oid x cid \<and> same_subtree ?s' oid cid x"
      if x: "m_caps s x = Some c" "c_obj c = oid" "c_badge c = Some n" "b = Some n" for x c n
    proof -
      have pb: "c_badge p = Some n"
        using bdg x unfolding fresh_badge_def by (auto simp: s_def)
      have "\<exists>root r. m_caps s root = Some r \<and> c_parent r = Some i \<and>
              descends s x root \<and> descends s pid root"
      proof (cases "x = pid")
        case True
        have "pid \<noteq> i" using pb pid ic by auto
        then show ?thesis using descends_via_child[OF i(2)] True by blast
      next
        case False
        then have "same_subtree s oid x pid"
          using bu x pid pb par(2) unfolding inv_badge_unique_def by metis
        then show ?thesis using i(1) unfolding same_subtree_def by auto
      qed
      then obtain root r where r: "m_caps s root = Some r" "c_parent r = Some i"
        "descends s x root" "descends s pid root" by blast
      then have "m_caps ?s' root = Some r" using cid by (auto simp: eq)
      then show ?thesis
        unfolding same_subtree_def eq(2) using r i(1) desc desc_new by blast
    qed
    show ?thesis
      unfolding inv_badge_unique_def
    proof (intro allI impI, elim conjE)
      fix x cx y cy n
      assume a: "m_caps ?s' x = Some cx" "m_caps ?s' y = Some cy" "c_obj cx = c_obj cy"
        "c_badge cx = Some n" "c_badge cy = Some n"
      show "x = y \<or> same_subtree ?s' (c_obj cx) x y"
      proof (cases "x = cid"; cases "y = cid")
        assume "x = cid" "y \<noteq> cid"
        then show ?thesis using a new_sub[of y cy n] by (auto simp: eq)
      next
        assume "x \<noteq> cid" "y = cid"
        then show ?thesis using a new_sub[of x cx n] by (auto simp: eq)
      next
        assume "x \<noteq> cid" "y \<noteq> cid"
        then have "m_caps s x = Some cx" "m_caps s y = Some cy" using a by (simp_all add: eq)
        then have "x = y \<or> same_subtree s (c_obj cx) x y"
          using bu a(3-5) unfolding inv_badge_unique_def by blast
        then show ?thesis using sub by blast
      qed simp
    qed
  qed
  moreover have "inv_flow_admissible ?s'"
    unfolding inv_flow_admissible_def
  proof (intro allI impI, elim conjE)
    fix x c ob' pd
    assume a: "m_caps ?s' x = Some c" "c_holder c \<noteq> monitor_pd" "m_objects ?s' (c_obj c) = Some ob'"
      "m_pds ?s' (c_holder c) = Some pd" "Write \<in> c_rights c \<or> Call \<in> c_rights c"
    show "admits ob' (p_taint pd)"
    proof (cases "x = cid")
      case True
      then have c: "c = ?n" using a(1) by (simp add: eq)
      have "taint_of s0 d = p_taint pd"
        using a(4) c ensure_pd_simps(5)[of d s0 d] by (simp add: eq s_def taint_of_def)
      then show ?thesis
        using ob a(3,5) c unfolding flow_ok_def by (auto simp: eq s_def)
    next
      case False
      then show ?thesis
        using fl a unfolding inv_flow_admissible_def by (simp add: eq)
    qed
  qed
  ultimately show ?thesis by (simp add: inv_all_def inv_struct_def)
qed

lemma inv_all_map_buffer: "inv_all s \<Longrightarrow> inv_all (map_buffer d oid ob R s)"
  by (auto simp: map_buffer_def intro: inv_all_upd_obj)

lemma inv_all_taint_reader:
  "inv_all s \<Longrightarrow> d \<noteq> monitor_pd \<Longrightarrow> inv_all (taint_reader d ob R s)"
  by (auto simp: taint_reader_def intro: inv_all_taint)

(* A capability the monitor issues is a child of the object's original. *)
lemma inv_all_issue:
  assumes "inv_all s" "m_objects s oid = Some ob" "m_originals s oid = Some orig"
    "m_caps s cid = None" "flow_ok s d ob R"
    "b = None \<or> (\<exists>n. b = Some n \<and> fresh_badge s oid n)"
  shows "inv_all (add_cap cid d oid R b orig s)"
proof -
  have "wf_state s" using assms(1) by (simp add: inv_all_def inv_struct_def)
  then obtain c where "m_caps s orig = Some c" "c_obj c = oid" "c_rights c = UNIV"
    using assms(3) by (rule wf_original)
  then show ?thesis using assms by (intro inv_all_add_cap) auto
qed

lemma inv_all_monitor_step:
  assumes "monitor_step s s'" "inv_all s"
  shows "inv_all s'"
  using assms
proof (cases rule: monitor_step.cases)
  case (declassify d oid ob b orig cid)
  have "o_clearance ob = None"
    using assms(2) declassify unfolding inv_all_def inv_struct_def wf_state_def by blast
  then have "flow_ok s d ob {Call}" by (simp add: flow_ok_def admits_def)
  then show ?thesis using declassify assms(2) by (auto intro: inv_all_issue)
qed (auto intro: inv_all_issue inv_all_map_buffer inv_all_taint_reader inv_all_narrow
        inv_all_revoke inv_all_taint)

(* In-flight calls are only ever made by domains, so a reply never taints the
   monitor. *)
definition callers_ok :: "monitor_state \<Rightarrow> bool" where
  "callers_ok s \<equiv> \<forall>oid ob b data. m_objects s oid = Some ob \<longrightarrow> (b, monitor_pd, data) \<notin> set (o_inflight ob)"

lemma callers_ok_upd_obj:
  assumes "callers_ok s"
    and "\<And>ob b data. (b, monitor_pd, data) \<in> set (o_inflight (f ob)) \<Longrightarrow>
           (b, monitor_pd, data) \<in> set (o_inflight ob)"
  shows "callers_ok (upd_obj oid f s)"
  using assms(1) unfolding callers_ok_def upd_obj_def
  by (auto split: if_splits dest!: assms(2))

lemma clean_obj_inflight: "set (o_inflight (clean_obj caps lost oid ob)) \<subseteq> set (o_inflight ob)"
  by (auto simp: clean_obj_def Let_def split: obj_kind.split)

lemma callers_ok_cleanup:
  assumes "callers_ok s" "m_objects t = m_objects s"
  shows "callers_ok (cleanup lost t)"
  unfolding callers_ok_def
proof (intro allI impI)
  fix oid ob b data assume "m_objects (cleanup lost t) oid = Some ob"
  then obtain ob0 where "m_objects s oid = Some ob0" "ob = clean_obj (m_caps t) lost oid ob0"
    using assms(2) by (auto simp: cleanup_def)
  then show "(b, monitor_pd, data) \<notin> set (o_inflight ob)"
    using assms(1) clean_obj_inflight unfolding callers_ok_def by blast
qed

lemma callers_ok_objects: "callers_ok s \<Longrightarrow> m_objects t = m_objects s \<Longrightarrow> callers_ok t"
  by (simp add: callers_ok_def)

lemma callers_ok_taint_pd:
  assumes "callers_ok s"
  shows "callers_ok (taint_pd d L s)"
proof -
  have "callers_ok (ensure_pd d s)"
    using assms by (rule callers_ok_objects) simp
  moreover have "callers_ok (delete_caps D (set_taint d T (ensure_pd d s)))" for D T
    unfolding delete_caps_def using assms by (rule callers_ok_cleanup) simp
  ultimately show ?thesis by (simp add: taint_pd_def Let_def)
qed

lemma callers_ok_taint_reader: "callers_ok s \<Longrightarrow> callers_ok (taint_reader d ob R s)"
  by (simp add: taint_reader_def callers_ok_taint_pd)

lemma callers_ok_map_buffer: "callers_ok s \<Longrightarrow> callers_ok (map_buffer d oid ob R s)"
  by (auto simp: map_buffer_def intro: callers_ok_upd_obj)

lemma callers_ok_add_cap: "callers_ok s \<Longrightarrow> callers_ok (add_cap cid d oid R b p s)"
  by (erule callers_ok_objects) (simp add: add_cap_def Let_def)

lemma callers_ok_ensure_pd: "callers_ok s \<Longrightarrow> callers_ok (ensure_pd d s)"
  by (erule callers_ok_objects) simp

lemmas callers_ok_intros = callers_ok_taint_pd callers_ok_taint_reader callers_ok_map_buffer
  callers_ok_add_cap callers_ok_ensure_pd

lemma callers_ok_step:
  assumes "step s s'" "callers_ok s"
  shows "callers_ok s'"
  using assms(1) unfolding step_def
proof
  assume "monitor_step s s'"
  then show ?thesis
    by (cases rule: monitor_step.cases)
       (use assms(2) in \<open>auto intro!: callers_ok_intros callers_ok_cleanup
          simp: revoke_cap_def narrow_cap_def delete_caps_def Let_def\<close>)
next
  assume "domain_step s s'"
  then show ?thesis
  proof (cases rule: domain_step.cases)
    case (reply oid ob b d data ms)
    have "callers_ok (upd_obj oid (\<lambda>ob. ob\<lparr> o_inflight := ms \<rparr>) s)"
      using assms(2) reply(2,3) unfolding callers_ok_def upd_obj_def
      by (fastforce split: if_splits)
    then show ?thesis using reply by (simp add: callers_ok_taint_pd)
  qed (use assms(2) in \<open>auto intro!: callers_ok_intros callers_ok_upd_obj
         simp: uses_def\<close>)
qed

lemma inv_all_domain_step:
  assumes "domain_step s s'" "inv_all s" "callers_ok s"
  shows "inv_all s'"
  using assms(1)
proof (cases rule: domain_step.cases)
  case (copy d cid c R cid')
  have wf: "wf_state s" and fl: "inv_flow_admissible s"
    using assms(2) by (auto simp: inv_all_def inv_struct_def)
  obtain ob where ob: "m_objects s (c_obj c) = Some ob"
    using wf copy(3) unfolding wf_state_def by blast
  have "flow_ok s d ob R"
    unfolding flow_ok_def
  proof
    assume R: "R \<inter> {Write, Call} \<noteq> {}"
    obtain p where p: "m_pds s d = Some p"
      using wf copy(2-4) unfolding wf_state_def by blast
    have "Write \<in> c_rights c \<or> Call \<in> c_rights c" using R copy(6) by blast
    then have "admits ob (p_taint p)"
      using fl copy(2-4) ob p unfolding inv_flow_admissible_def by blast
    then show "admits ob (taint_of s d)" using p by (simp add: taint_of_def)
  qed
  then show ?thesis using copy assms(2) ob(1) by (auto intro: inv_all_add_cap)
next
  case (transfer d cid c via v vob d' ob cid')
  then have "inv_all (add_cap cid' d' (c_obj c) (c_rights c) (c_badge c) cid s)"
    using assms(2) by (auto intro: inv_all_add_cap)
  then show ?thesis using transfer by (simp add: inv_all_map_buffer inv_all_taint_reader)
next
  case (reply oid ob b d data ms)
  have "d \<noteq> monitor_pd" using assms(3) reply unfolding callers_ok_def by force
  then show ?thesis using reply assms(2) by (auto intro!: inv_all_taint inv_all_upd_obj)
qed (use assms(2) in \<open>auto intro!: inv_all_ensure_pd inv_all_taint inv_all_upd_obj simp: uses_def\<close>)

lemma initial_inv:
  assumes "initial s"
  shows "inv_all s \<and> callers_ok s"
proof -
  have caps: "\<And>cid c. m_caps s cid = Some c \<Longrightarrow> m_objects s (c_obj c) \<noteq> None \<and>
      m_originals s (c_obj c) = Some cid \<and> c_holder c = monitor_pd \<and> c_rights c = UNIV \<and>
      c_badge c = None \<and> c_parent c = None"
    using assms unfolding initial_def by blast
  have objs: "\<And>oid ob. m_objects s oid = Some ob \<Longrightarrow>
      (\<exists>orig c. m_originals s oid = Some orig \<and> m_caps s orig = Some c \<and> c_obj c = oid) \<and>
      (o_kind ob = Sanitiser \<longrightarrow> o_clearance ob = None) \<and> o_inflight ob = []"
    using assms unfolding initial_def by blast
  have origs: "\<And>oid. m_originals s oid \<noteq> None \<Longrightarrow> m_objects s oid \<noteq> None"
    using assms unfolding initial_def by blast
  have "wf_state s"
    unfolding wf_state_def
  proof (intro conjI allI impI)
    fix oid orig assume "m_originals s oid = Some orig"
    then obtain ob where "m_objects s oid = Some ob" using origs by fastforce
    from objs[OF this] obtain c where "m_caps s orig = Some c" "c_obj c = oid"
      using \<open>m_originals s oid = Some orig\<close> by auto
    then show "\<exists>c. m_caps s orig = Some c \<and> c_holder c = monitor_pd \<and> c_obj c = oid \<and>
                 c_rights c = UNIV \<and> c_badge c = None \<and> c_parent c = None"
      using caps by blast
  qed (use objs caps in \<open>auto intro: descends.descends_refl\<close>)
  moreover have "inv_rights_monotonic s" "inv_badge_unique s" "inv_flow_admissible s"
    using caps unfolding inv_rights_monotonic_def inv_badge_unique_def inv_flow_admissible_def
    by fastforce+
  moreover have "callers_ok s" using objs unfolding callers_ok_def by fastforce
  ultimately show ?thesis by (simp add: inv_all_def inv_struct_def)
qed

lemma reachable_inv: "reachable s \<Longrightarrow> inv_all s \<and> callers_ok s"
proof (induction rule: reachable.induct)
  case (reachable_step s s')
  then show ?case
    using callers_ok_step inv_all_monitor_step inv_all_domain_step unfolding step_def by blast
qed (rule initial_inv)

section \<open>Theorems\<close>

(* The invariants below are not vacuous for want of an object, a holder or a
   parent: in every reachable state those are all present. *)
lemma reachable_wf_state: "reachable s \<Longrightarrow> wf_state s"
  using reachable_inv by (simp add: inv_all_def inv_struct_def)

(* THM-02, I2 *)
theorem cdt_revocability: "reachable s \<Longrightarrow> inv_cdt_revocable s"
  using reachable_wf_state unfolding wf_state_def inv_cdt_revocable_def by blast

(* THM-03, I3 *)
theorem badge_uniqueness: "reachable s \<Longrightarrow> inv_badge_unique s"
  using reachable_inv by (simp add: inv_all_def inv_struct_def)

(* THM-04, I4 *)
theorem rights_monotonic: "reachable s \<Longrightarrow> inv_rights_monotonic s"
  using reachable_inv by (simp add: inv_all_def inv_struct_def)

(* THM-05, I5 *)
theorem flow_admissibility: "reachable s \<Longrightarrow> inv_flow_admissible s"
  using reachable_inv by (simp add: inv_all_def)

lemma taint_mono_refl: "inv_taint_monotonic s s"
  by (auto simp: inv_taint_monotonic_def)

lemma taint_mono_trans:
  "inv_taint_monotonic s t \<Longrightarrow> inv_taint_monotonic t u \<Longrightarrow> inv_taint_monotonic s u"
  unfolding inv_taint_monotonic_def by (meson subset_trans)

lemma taint_mono_ensure_pd: "inv_taint_monotonic s (ensure_pd d s)"
  by (auto simp: inv_taint_monotonic_def ensure_pd_def split: option.split)

lemma taint_mono_same_pds: "m_pds t = m_pds s \<Longrightarrow> inv_taint_monotonic s t"
  by (auto simp: inv_taint_monotonic_def)

lemma taint_mono_taint_pd: "inv_taint_monotonic s (taint_pd d L s)"
proof -
  have "inv_taint_monotonic t (delete_caps D (set_taint d (taint_of t d \<union> L) t))" for t D
    by (auto simp: inv_taint_monotonic_def delete_caps_def set_taint_def taint_of_def)
  then show ?thesis
    using taint_mono_ensure_pd taint_mono_trans unfolding taint_pd_def Let_def by (metis (full_types))
qed

lemma taint_mono_add_cap: "inv_taint_monotonic s (add_cap cid d oid R b p s)"
  by (rule taint_mono_trans[OF taint_mono_ensure_pd[of s d]])
     (simp add: taint_mono_same_pds add_cap_def Let_def)

lemma pds_map_buffer: "m_pds (map_buffer d oid ob R s) = m_pds s"
  by (simp add: map_buffer_def upd_obj_def)

lemma taint_mono_issue:
  "inv_taint_monotonic s (taint_reader d ob R (map_buffer d oid ob' R' (add_cap cid d oid R b p s)))"
proof -
  let ?t = "map_buffer d oid ob' R' (add_cap cid d oid R b p s)"
  have "inv_taint_monotonic s ?t"
    using taint_mono_trans[OF taint_mono_add_cap taint_mono_same_pds] pds_map_buffer by blast
  then show ?thesis
    using taint_mono_trans taint_mono_taint_pd by (auto simp: taint_reader_def)
qed

(* THM-06, I6 *)
theorem taint_monotonic:
  assumes "step s s'"
  shows "inv_taint_monotonic s s'"
  using assms unfolding step_def
proof
  assume "monitor_step s s'"
  then show ?thesis
    by (cases rule: monitor_step.cases)
       (auto intro: taint_mono_issue taint_mono_add_cap taint_mono_taint_pd taint_mono_same_pds
          simp: narrow_cap_def revoke_cap_def delete_caps_def Let_def)
next
  assume "domain_step s s'"
  then show ?thesis
  proof (cases rule: domain_step.cases)
    case (reply oid ob b d data ms)
    then show ?thesis
      using taint_mono_trans[OF taint_mono_same_pds taint_mono_taint_pd] by (simp add: upd_obj_def)
  qed (auto intro: taint_mono_issue taint_mono_add_cap taint_mono_taint_pd taint_mono_same_pds
         taint_mono_ensure_pd simp: upd_obj_def)
qed

corollary taint_monotonic_run: "step\<^sup>*\<^sup>* s s' \<Longrightarrow> inv_taint_monotonic s s'"
  by (induction rule: rtranclp_induct) (auto intro: taint_mono_refl taint_mono_trans taint_monotonic)

section \<open>Non-vacuity witnesses\<close>

(* A run in which the policy changes. The agent may write to the notes, which
   admit credentials, and call the web, which admits nothing. Tainting it with
   credentials cuts it off from the web and leaves the notes. *)
definition w_cap :: "cap_id \<Rightarrow> obj_id \<Rightarrow> cap" where
  "w_cap i oid = \<lparr> c_id = i, c_holder = monitor_pd, c_obj = oid, c_rights = UNIV,
                    c_badge = None, c_parent = None \<rparr>"

definition w_notes :: obj_state where
  "w_notes = \<lparr> o_name = ''notes'', o_kind = Store, o_label = {},
     o_clearance = Some {''credentials''}, o_external = False, o_server = None, o_sink = None,
     o_mapped = {}, o_queue = [], o_inflight = [], o_base = {}, o_contents = '''' \<rparr>"

definition w_web :: obj_state where
  "w_web = \<lparr> o_name = ''web'', o_kind = Tool, o_label = {},
     o_clearance = Some {}, o_external = True, o_server = Some ''net'', o_sink = None,
     o_mapped = {}, o_queue = [], o_inflight = [], o_base = {}, o_contents = '''' \<rparr>"

definition w0 :: monitor_state where
  "w0 = \<lparr> m_objects = [''notes'' \<mapsto> w_notes, ''web'' \<mapsto> w_web],
          m_pds = [monitor_pd \<mapsto> new_pd monitor_pd],
          m_caps = [0 \<mapsto> w_cap 0 ''notes'', 1 \<mapsto> w_cap 1 ''web''],
          m_originals = [''notes'' \<mapsto> 0, ''web'' \<mapsto> 1] \<rparr>"

definition w1 :: monitor_state where
  "w1 = add_cap 2 ''agent'' ''notes'' {Write} None 0 w0"

definition w2 :: monitor_state where
  "w2 = add_cap 3 ''agent'' ''web'' {Call} (Some 1) 1 w1"

definition w3 :: monitor_state where
  "w3 = taint_pd ''agent'' {''credentials''} w2"

lemma w_initial: "initial w0"
  by (auto simp: initial_def w0_def w_cap_def w_notes_def w_web_def new_pd_def split: if_splits)

lemma w_step1: "step w0 w1"
proof -
  have "monitor_step w0 (taint_reader ''agent'' w_notes {Write}
          (map_buffer ''agent'' ''notes'' w_notes {Write} (add_cap 2 ''agent'' ''notes'' {Write} None 0 w0)))"
    by (rule monitor_step.grant)
       (auto simp: w0_def monitor_pd_def w_notes_def flow_ok_def admits_def taint_of_def)
  then show ?thesis
    by (simp add: step_def w1_def taint_reader_def map_buffer_def w_notes_def)
qed

lemma w_step2: "step w1 w2"
proof -
  have "monitor_step w1 w2"
    unfolding w2_def
    by (rule monitor_step.mint[where ob = w_web])
       (auto simp: w1_def add_cap_def Let_def ensure_pd_def new_pd_def w0_def monitor_pd_def w_web_def
          w_cap_def flow_ok_def admits_def taint_of_def fresh_badge_def split: if_splits)
  then show ?thesis by (simp add: step_def)
qed

lemma w_step3: "step w2 w3"
  unfolding step_def w3_def by (auto intro: monitor_step.taint simp: monitor_pd_def)

lemma w_reachable: "reachable w2" "reachable w3"
  using w_initial w_step1 w_step2 w_step3 by (blast intro: reachable.intros)+

lemma w2_simps:
  "m_caps w2 = [0 \<mapsto> w_cap 0 ''notes'', 1 \<mapsto> w_cap 1 ''web'',
     2 \<mapsto> \<lparr> c_id = 2, c_holder = ''agent'', c_obj = ''notes'', c_rights = {Write},
           c_badge = None, c_parent = Some 0 \<rparr>,
     3 \<mapsto> \<lparr> c_id = 3, c_holder = ''agent'', c_obj = ''web'', c_rights = {Call},
           c_badge = Some 1, c_parent = Some 1 \<rparr>]"
  "m_pds w2 = [monitor_pd \<mapsto> new_pd monitor_pd, ''agent'' \<mapsto> new_pd ''agent'']"
  "m_objects w2 = [''notes'' \<mapsto> w_notes, ''web'' \<mapsto> w_web]"
  by (simp_all add: w2_def w1_def add_cap_def Let_def ensure_pd_def w0_def monitor_pd_def)

lemma w3_eq: "w3 = delete_caps (cut_off w2 ''agent'' {''credentials''})
                     (set_taint ''agent'' {''credentials''} w2)"
  by (simp add: w3_def taint_pd_def Let_def ensure_pd_def w2_simps taint_of_def new_pd_def)

lemma w_cut: "3 \<in> cut_off w2 ''agent'' {''credentials''}"
             "2 \<notin> cut_off w2 ''agent'' {''credentials''}"
proof -
  have "descends w2 3 3" by (rule descends_refl) (simp add: w2_simps)
  then show "3 \<in> cut_off w2 ''agent'' {''credentials''}"
    unfolding cut_off_def by (auto simp: w2_simps w_web_def admits_def intro!: exI[of _ 3])
  have "r = 2 \<or> r = 0" if "descends w2 2 r" for r
    using that
  proof (cases rule: descends.cases)
    case (descends_step c pid)
    then have "descends w2 0 r" by (auto simp: w2_simps)
    then show ?thesis using descends_root[of w2 0 r] by (simp add: w2_simps w_cap_def)
  qed simp
  then show "2 \<notin> cut_off w2 ''agent'' {''credentials''}"
    unfolding cut_off_def
    by (auto simp: w2_simps w_notes_def w_cap_def monitor_pd_def admits_def split: if_splits
          dest: \<open>\<And>r. descends w2 2 r \<Longrightarrow> r = 2 \<or> r = 0\<close>)
qed

(* THM-05: a reachable state in which a tainted agent still holds Write on an
   object of limited clearance, reached by a step that took away its Call on an
   object that does not admit the new taint. *)
lemma flow_admissibility_nonvacuous:
  "\<exists>s s' cid c ob pd cid' c' ob'.
     reachable s \<and> step s s' \<and> reachable s' \<and>
     m_caps s' cid = Some c \<and> c_holder c \<noteq> monitor_pd \<and> Write \<in> c_rights c \<and>
     m_objects s' (c_obj c) = Some ob \<and> o_clearance ob \<noteq> None \<and>
     m_pds s' (c_holder c) = Some pd \<and> p_taint pd \<noteq> {} \<and>
     m_caps s cid' = Some c' \<and> c_holder c' = c_holder c \<and> Call \<in> c_rights c' \<and>
     m_objects s (c_obj c') = Some ob' \<and> \<not> admits ob' (p_taint pd) \<and>
     m_caps s' cid' = None"
proof -
  have caps: "m_caps w3 2 = m_caps w2 2" "m_caps w3 3 = None"
    using w_cut by (simp_all add: w3_eq delete_caps_def)
  have pd: "m_pds w3 ''agent'' = Some \<lparr> p_name = ''agent'', p_taint = {''credentials''}, p_running = True \<rparr>"
    by (simp add: w3_eq delete_caps_def set_taint_def w2_simps new_pd_def)
  obtain ob where ob: "m_objects w3 ''notes'' = Some ob" "o_clearance ob = Some {''credentials''}"
    by (simp add: w3_eq delete_caps_def cleanup_def w2_simps w_notes_def)
  let ?c = "\<lparr> c_id = 2, c_holder = ''agent'', c_obj = ''notes'', c_rights = {Write},
              c_badge = None, c_parent = Some 0 \<rparr>"
  let ?c' = "\<lparr> c_id = 3, c_holder = ''agent'', c_obj = ''web'', c_rights = {Call},
               c_badge = Some 1, c_parent = Some 1 \<rparr>"
  let ?pd = "\<lparr> p_name = ''agent'', p_taint = {''credentials''}, p_running = True \<rparr>"
  have "m_caps w3 2 = Some ?c" "m_caps w2 3 = Some ?c'" "m_objects w2 ''web'' = Some w_web"
    using caps by (simp_all add: w2_simps)
  then show ?thesis
    using w_reachable w_step3 caps(2) pd ob
    by (intro exI[where x = w2] exI[where x = w3] exI[where x = "2 :: nat"] exI[where x = ?c]
          exI[where x = ob] exI[where x = ?pd] exI[where x = "3 :: nat"] exI[where x = ?c']
          exI[where x = w_web])
       (simp add: monitor_pd_def w_web_def admits_def)
qed

(* THM-06: a reachable step that strictly raises a domain's taint. *)
lemma taint_monotonic_nonvacuous:
  "\<exists>s s' d p p'. reachable s \<and> step s s' \<and> m_pds s d = Some p \<and> m_pds s' d = Some p' \<and>
     p_taint p \<subset> p_taint p'"
  using w_reachable(1) w_step3
  by (intro exI[of _ w2] exI[of _ w3] exI[of _ "''agent''"])
     (auto simp: w3_eq delete_caps_def set_taint_def w2_simps new_pd_def)

end
