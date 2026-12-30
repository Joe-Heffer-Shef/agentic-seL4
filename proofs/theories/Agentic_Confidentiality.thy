(*
 * THM-09: end-to-end confidentiality while permissions change, up to what the
 * sanitisers release. THM-10, THM-13 and THM-14: revocation is not a covert channel.
 *)

theory Agentic_Confidentiality
  imports Agentic_Declassification
begin

section \<open>Revoking and narrowing\<close>

lemma without_view [simp]: "yobj_view g L (without k e s) = yobj_view g L s"
  by (simp add: yobj_view_def fun_eq_iff)

lemma no_descendants:
  assumes "sys_ok g s" "kcap_at s k = None" "y_caps s p i = Some c"
  shows "k \<notin> fst ` set (k_line c)"
  using sys_okD(3)[OF assms(1)] assms(2,3) unfolding lines_ok_def by force

lemma without_absent:
  assumes "sys_ok g s" "kcap_at s k = None"
  shows "without k None s = s"
proof -
  have "y_caps (without k None s) p i = y_caps s p i" for p i
    using no_descendants[OF assms] assms(2) unfolding without_at kcap_at_def
    by (cases k) (auto split: option.split)
  then show ?thesis by (intro sys.equality) (simp_all add: fun_eq_iff)
qed

lemma revoke_eq:
  assumes "sys_ok g s"
  shows "sup_raw g (SRevoke k) s = settle g s (without k None s)"
  using without_absent[OF assms] settle_idle[OF assms] by (cases "kcap_at s k") (simp_all add: without_def)

lemma without_consistent:
  assumes low: "ylow g L s t" and ok: "sys_ok g s" "sys_ok g t" and wait: "waiting_ok g L s"
    and tight: "tight_config g"
    and e: "weakened s k e" "weakened t k e'"
    and same: "y_taint s (fst k) \<subseteq> L \<Longrightarrow> e' = e"
  shows "ylow g L (settle g s (without k e s)) (settle g t (without k e' t))"
proof (rule settle_consistent[OF low _ tight ok sys_ok_without[OF ok(1) e(1)] sys_ok_without[OF ok(2) e(2)]
      without_shrinks[OF e(1)] without_shrinks[OF e(2)]])
  have caps: "y_caps (without k e s) p i = y_caps (without k e' t) p i" if p: "y_taint s p \<subseteq> L" for p i
    using ylow_dom(2)[OF low p] same p unfolding without_at by (cases "(p, i) = k") auto
  then have "ydom_view L (without k e s) p = ydom_view L (without k e' t) p" for p
    using ylow_domD[OF low, of p] by (auto simp: ydom_view_def fun_eq_iff split: if_splits)
  then show low': "ylow g L (without k e s) (without k e' t)"
    using low by (simp add: ylow_def fun_eq_iff)
  show "g_kind g x = Some Tool" if "m \<in> set (y_queue (without k e s) x) \<union> set (y_calls (without k e s) x)" for x m
    using tools_only[OF ok(1)] that by simp
  show "waiting_ok g L (without k e s)" using wait by (simp add: waiting_ok_def)
qed simp_all

lemma without_invisible:
  assumes ok: "sys_ok g s" and wait: "waiting_ok g L s" and tight: "tight_config g"
    and high: "\<not> y_taint s (fst k) \<subseteq> L"
    and e: "weakened s k e"
    and none: "\<And>p i c. \<lbrakk> y_taint s p \<subseteq> L; y_caps s p i = Some c \<rbrakk> \<Longrightarrow> k \<notin> fst ` set (k_line c)"
  shows "ylow g L s (settle g s (without k e s))"
proof -
  have less: "shrinks s (without k e s)" by (rule without_shrinks[OF e])
  have caps: "y_caps (without k e s) p i = y_caps s p i" if p: "y_taint s p \<subseteq> L" for p i
    using none[OF p] p high unfolding without_at by (auto split: option.split)
  then have "ydom_view L s p = ydom_view L (without k e s) p" for p
    by (auto simp: ydom_view_def fun_eq_iff)
  then have low: "ylow g L s (without k e s)" by (simp add: ylow_def fun_eq_iff)
  have "ylow g L (settle g s s) (settle g s (without k e s))"
  proof (rule settle_consistent[OF ylow_refl low tight ok ok _ sys_ok_without[OF ok e] shrinks_refl less])
    show "sys_ok g (settle g s s)" using ok settle_idle[OF ok] by simp
    show "g_kind g x = Some Tool" if "m \<in> set (y_queue s x) \<union> set (y_calls s x)" for x m
      by (rule tools_only[OF ok that])
    show "waiting_ok g L s" by (rule wait)
  qed simp_all
  then show ?thesis using settle_idle[OF ok] by simp
qed

lemma high_revoke_invisible:
  assumes "sys_ok g s" "waiting_ok g L s" "tight_config g" "\<not> y_taint s (fst k) \<subseteq> L"
    and "\<And>p i c. \<lbrakk> y_taint s p \<subseteq> L; y_caps s p i = Some c \<rbrakk> \<Longrightarrow> k \<notin> fst ` set (k_line c)"
  shows "ylow g L s (sup_raw g (SRevoke k) s)" "ylow g L s (sup_raw g (SNarrow k R) s)"
proof -
  show "ylow g L s (sup_raw g (SRevoke k) s)"
    unfolding revoke_eq[OF assms(1)] by (rule without_invisible[OF assms(1-4) _ assms(5)]) simp
  show "ylow g L s (sup_raw g (SNarrow k R) s)"
  proof (cases "kcap_at s k")
    case (Some c)
    have "ylow g L s (settle g s (without k (Some (c\<lparr>k_rights := k_rights c \<inter> R, k_issued := R\<rparr>)) s))"
      by (rule without_invisible[OF assms(1-4) _ assms(5)]) (simp add: Some kfewer_def)
    then show ?thesis using Some by (simp add: without_def ylow_refl)
  qed (simp add: ylow_refl)
qed

lemma revoke_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "waiting_ok g L s" "tight_config g"
  shows "ylow g L (sup_raw g (SRevoke k) s) (sup_raw g (SRevoke k) t)"
  unfolding revoke_eq[OF assms(2)] revoke_eq[OF assms(3)] by (rule without_consistent[OF assms]) simp_all

text \<open>
  A descendant records the rights that its ancestor was issued with. If the observer
  sees a descendant, both runs therefore accept the request or both refuse it.
\<close>

lemma narrow_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "waiting_ok g L s" "tight_config g"
  shows "ylow g L (sup_raw g (SNarrow k R) s) (sup_raw g (SNarrow k R) t)"
proof (cases "\<exists>p i c. y_taint s p \<subseteq> L \<and> y_caps s p i = Some c \<and> (p, i) = k \<or>
    y_taint s p \<subseteq> L \<and> y_caps s p i = Some c \<and> k \<in> fst ` set (k_line c)")
  case True
  obtain c c' where c: "kcap_at s k = Some c" "kcap_at t k = Some c'" "k_issued c' = k_issued c"
    "y_taint s (fst k) \<subseteq> L \<Longrightarrow> c' = c"
  proof -
    obtain p i d where p: "y_taint s p \<subseteq> L" "y_caps s p i = Some d" "(p, i) = k \<or> k \<in> fst ` set (k_line d)"
      using True by blast
    have d: "y_caps t p i = Some d" using ylow_dom(2)[OF assms(1) p(1)] p(2) by simp
    have low: "kcap_at t k = kcap_at s k" if "y_taint s (fst k) \<subseteq> L"
      using ylow_dom(2)[OF assms(1) that] by (simp add: kcap_at_def)
    show thesis
    proof (cases "(p, i) = k")
      case True
      then show thesis using that[of d d] p(2) d by (auto simp: kcap_at_def)
    next
      case False
      then obtain I where I: "(k, I) \<in> set (k_line d)" using p(3) by force
      obtain c where "kcap_at s k = Some c" "k_issued c = I"
        using sys_okD(3)[OF assms(2)] p(2) I unfolding lines_ok_def by blast
      moreover obtain c' where "kcap_at t k = Some c'" "k_issued c' = I"
        using sys_okD(3)[OF assms(3)] d I unfolding lines_ok_def by blast
      ultimately show thesis using that[of c c'] low by simp
    qed
  qed
  let ?e = "\<lambda>c. Some (c\<lparr>k_rights := k_rights c \<inter> R, k_issued := R\<rparr>)"
  have "ylow g L (settle g s (without k (?e c) s)) (settle g t (without k (?e c') t))"
    by (rule without_consistent[OF assms]) (use c in \<open>simp_all add: kfewer_def\<close>)
  then show ?thesis using assms(1) c(1-3) by (simp add: without_def)
next
  case False
  then have none: "k \<notin> fst ` set (k_line c)" if "y_taint s p \<subseteq> L" "y_caps s p i = Some c" for p i c
    using that by blast
  have none': "k \<notin> fst ` set (k_line c)" if "y_taint t p \<subseteq> L" "y_caps t p i = Some c" for p i c
    using none[of p i c] that ylow_high[OF assms(1)] ylow_dom(2)[OF assms(1), of p] by simp
  show ?thesis
  proof (cases "y_taint s (fst k) \<subseteq> L")
    case True
    have "kcap_at s k = None"
    proof (rule ccontr)
      assume "kcap_at s k \<noteq> None"
      then obtain c where "y_caps s (fst k) (snd k) = Some c" by (auto simp: kcap_at_def)
      then show False using False \<open>y_taint s (fst k) \<subseteq> L\<close> by (metis prod.collapse)
    qed
    moreover have "kcap_at t k = None" using calculation ylow_dom(2)[OF assms(1) True] by (simp add: kcap_at_def)
    ultimately show ?thesis using assms(1) by simp
  next
    case high: False
    then have "\<not> y_taint t (fst k) \<subseteq> L" using ylow_high[OF assms(1)] by blast
    then have "ylow g L t (sup_raw g (SNarrow k R) t)"
      by (rule high_revoke_invisible(2)[OF assms(3) waiting_ylow[OF assms(4,1)] assms(5)]) (rule none')
    moreover have "ylow g L s (sup_raw g (SNarrow k R) s)"
      by (rule high_revoke_invisible(2)[OF assms(2,4,5) high]) (rule none)
    ultimately show ?thesis using assms(1) by (blast intro: ylow_sym ylow_trans)
  qed
qed

section \<open>Raising taints\<close>

lemma raised_view [simp]: "yobj_view g L (raised g' P l s) = yobj_view g L s"
  by (simp add: yobj_view_def fun_eq_iff)

lemma raised_none: "raised g {} l s = s"
  by (intro sys.equality) (simp_all add: raised_def)

lemma cut_idle: "(outbound (k_rights c) \<Longrightarrow> clears (g_clear g (k_obj c)) l) \<Longrightarrow> cut_kcap g l c = c"
  by (cases c) (auto simp: cut_kcap_def outbound_def)

lemma raise_eq:
  assumes ok: "sys_ok g s" and p: "p \<noteq> monitor_pd"
  shows "raise g p l s = settle g s (raised g {p} l s)"
proof (cases "l \<subseteq> y_taint s p")
  case True
  then have l: "y_taint s p \<union> l = y_taint s p" by blast
  have "cut_kcap g (y_taint s p) c = c" if "y_caps s p k = Some c" for k c
    by (rule cut_idle) (rule sys_ok_cap(4)[OF ok that])
  then have "map_option (cut_kcap g (y_taint s p)) (y_caps s p k) = y_caps s p k" for k
    by (cases "y_caps s p k") simp_all
  then have "raised g {p} l s = s"
    by (intro sys.equality) (simp_all add: raised_def l fun_eq_iff)
  then show ?thesis using True settle_idle[OF ok] by (simp add: raise_def)
next
  case False
  then show ?thesis using p by (simp add: raise_raised)
qed

lemma cut_cut: "cut_kcap g l (cut_kcap g l c) = cut_kcap g l c"
  by (cases c) (auto simp: cut_kcap_def)

text \<open>The order of the raises, and how often each domain is raised, make no difference.\<close>

lemma settle_raised:
  fixes P l p
  assumes one: "one_client g s"
  defines "s1 \<equiv> raised g P l s" and "s2 \<equiv> raised g (insert p P) l s"
  shows "settle g (settle g s s1) (raised g {p} l (settle g s s1)) = settle g s s2"
proof -
  let ?u = "settle g s s1"
  let ?v = "raised g {p} l ?u"
  have caps: "y_caps ?v q k = y_caps s2 q k" for q k
    by (cases "y_caps s q k") (auto simp: s1_def s2_def raised_def cut_cut Un_assoc)
  have taint: "y_taint ?v q = y_taint s2 q" for q by (auto simp: s1_def s2_def)
  have h: "holds ?v = holds s2" "client g ?v = client g s2"
    unfolding holds_def client_def caps by simp_all
  have less: "shrinks s s1" "shrinks s1 s2"
  proof -
    show "shrinks s s1" unfolding s1_def by (rule raised_shrinks)
    have "shrinks ?u ?v" by (rule raised_shrinks)
    then show "shrinks s1 s2" unfolding shrinks_def caps settle_same .
  qed
  have holds: "\<exists>q. holds s1 q x b r" if "holds s2 q x b r" for q x b r
    using shrinks_holds[OF less(2) that] by blast
  have "y_queue (settle g ?u ?v) x = y_queue (settle g s s2) x" for x
    unfolding settle_queue h using holds
    by (auto simp: s1_def s2_def settle_queue intro!: filter_cong)
  moreover have "y_calls (settle g ?u ?v) x = y_calls (settle g s s2) x" for x
    unfolding settle_calls h using holds
    by (auto simp: s1_def s2_def settle_calls intro!: filter_cong)
  moreover have "y_mem (settle g ?u ?v) x = y_mem (settle g s s2) x" for x
  proof -
    let ?first = "(\<exists>q. client g s x q \<and> y_taint s1 q \<subseteq> g_label g x) \<and> (\<forall>q. \<not> client g s1 x q)"
    let ?then = "(\<exists>q. client g s1 x q \<and> y_taint s2 q \<subseteq> g_label g x) \<and> (\<forall>q. \<not> client g s2 x q)"
    let ?once = "(\<exists>q. client g s x q \<and> y_taint s2 q \<subseteq> g_label g x) \<and> (\<forall>q. \<not> client g s2 x q)"
    have kept: "y_taint s2 q = y_taint s1 q" if "client g s x q" "\<not> client g s1 x q" for q
    proof -
      have "q \<in> P" using that unfolding s1_def client_def by (metis raised_fields(2))
      then show ?thesis by (simp add: s1_def s2_def)
    qed
    have mono: "y_taint s1 q \<subseteq> y_taint s2 q" for q by (auto simp: s1_def s2_def)
    have "?first \<or> ?then \<longleftrightarrow> ?once"
    proof
      assume "?first \<or> ?then"
      then show ?once using kept shrinks_client[OF less(1)] shrinks_client[OF less(2)] by metis
    next
      assume once: ?once
      then obtain q where q: "client g s x q" "y_taint s2 q \<subseteq> g_label g x" by blast
      show "?first \<or> ?then"
      proof (cases "client g s1 x q")
        case True then show ?thesis using q once by blast
      next
        case False
        then have "\<not> client g s1 x r" for r
          using one q(1) shrinks_client[OF less(1)] unfolding one_client_def by blast
        then show ?thesis using q mono[of q] by blast
      qed
    qed
    moreover have mem: "y_mem s1 x = y_mem s x" "y_mem s2 x = y_mem s x" "y_mem ?v x = y_mem ?u x"
      by (simp_all add: s1_def s2_def)
    have "y_mem (settle g ?u ?v) x = (if ?then then '''' else if ?first then '''' else y_mem s x)"
      by (simp only: settle_mem h taint client_settle mem)
    moreover have "y_mem (settle g s s2) x = (if ?once then '''' else y_mem s x)"
      by (simp only: settle_mem mem)
    ultimately show ?thesis by argo
  qed
  ultimately show ?thesis
    by (intro sys.equality) (simp_all add: fun_eq_iff caps taint del: raised_fields(1), simp_all add: s1_def s2_def)
qed

lemma raise_fold:
  assumes ok: "sys_ok g s"
  shows "monitor_pd \<notin> set ps \<Longrightarrow> fold (\<lambda>p. raise g p l) ps s = settle g s (raised g (set ps) l s)"
proof (induction ps rule: rev_induct)
  case Nil
  then show ?case by (simp add: raised_none settle_idle[OF ok])
next
  case (snoc p ps)
  let ?u = "fold (\<lambda>p. raise g p l) ps s"
  have "raise g p l ?u = settle g ?u (raised g {p} l ?u)"
    by (rule raise_eq[OF sys_ok_raises[OF ok]]) (use snoc.prems in auto)
  then show ?case using snoc settle_raised[OF sys_okD(4)[OF ok], of "set ps" l p] by simp
qed

lemma raised_consistent:
  assumes low: "ylow g L s t" and ok: "sys_ok g s" "sys_ok g t" and tight: "tight_config g"
    and wait: "waiting_ok g L s"
    and same: "\<And>p. y_taint s p \<subseteq> L \<Longrightarrow> p \<in> P \<longleftrightarrow> p \<in> Q"
  shows "ylow g L (settle g s (raised g P l s)) (settle g t (raised g Q l t))"
proof (rule settle_consistent[OF low _ tight ok sys_ok_raised[OF ok(1)] sys_ok_raised[OF ok(2)]
      raised_shrinks raised_shrinks])
  have "ydom_view L (raised g P l s) p = ydom_view L (raised g Q l t) p" for p
  proof (cases "y_taint s p \<subseteq> L")
    case p: True
    have "y_caps (raised g P l s) p = y_caps (raised g Q l t) p"
      using same[OF p] ylow_dom[OF low p] by (auto simp: raised_def fun_eq_iff)
    then show ?thesis using ylow_domD[OF low, of p] same[OF p] ylow_dom[OF low p] p
      by (simp add: ydom_view_def)
  next
    case False
    moreover have "\<not> y_taint t p \<subseteq> L" using False ylow_high[OF low] by blast
    ultimately show ?thesis by (auto simp: ydom_view_def)
  qed
  then show low': "ylow g L (raised g P l s) (raised g Q l t)"
    using low by (simp add: ylow_def fun_eq_iff)
  show "g_kind g x = Some Tool" if "m \<in> set (y_queue (raised g P l s) x) \<union> set (y_calls (raised g P l s) x)" for x m
    using tools_only[OF ok(1)] that by simp
  show "waiting_ok g L (raised g P l s)" by (rule waiting_less[OF wait]) auto
qed auto

lemma raise_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "tight_config g" "waiting_ok g L s"
  shows "ylow g L (raise g p l s) (raise g p l t)"
proof (cases "p = monitor_pd")
  case True
  then show ?thesis using assms(1) by (simp add: raise_def)
next
  case False
  show ?thesis unfolding raise_eq[OF assms(2) False] raise_eq[OF assms(3) False]
    by (rule raised_consistent[OF assms]) simp
qed

lemma taint_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "waiting_ok g L s" "tight_config g"
  shows "ylow g L (sup_raw g (STaint p l) s) (sup_raw g (STaint p l) t)"
  using raise_consistent[OF assms(1-3,5,4)] by simp

lemma high_taint_invisible:
  assumes "sys_ok g s" "waiting_ok g L s" "tight_config g" "\<not> y_taint s p \<subseteq> L"
  shows "ylow g L s (sup_raw g (STaint p l) s)"
  using high_raise_ok[OF assms] by simp

section \<open>Answers\<close>

lemma tell_same: "ylow g L s t \<Longrightarrow> ylow g L (tell P a s) (tell P a t)"
  by (auto simp: ylow_defs tell_def fun_eq_iff split: if_splits)

lemma tell_high: "(\<And>p. p \<in> P \<Longrightarrow> \<not> y_taint s p \<subseteq> L) \<Longrightarrow> ylow g L s (tell P a s)"
  by (auto simp: ylow_defs tell_def fun_eq_iff)

text \<open>
  Whoever is told something with label l is raised by l. If l is within L, both runs
  say the same. If not, the domains that were told are above L afterwards.
\<close>

lemma answer_consistent:
  assumes low: "ylow g L s t" and ok: "sys_ok g s" "sys_ok g t" and tight: "tight_config g"
    and wait: "waiting_ok g L s"
    and same: "\<And>p. y_taint s p \<subseteq> L \<Longrightarrow> p \<in> set ps \<longleftrightarrow> p \<in> set qs"
    and told: "l \<subseteq> L \<Longrightarrow> ps = qs \<and> a = b" and pd: "monitor_pd \<notin> set ps" "monitor_pd \<notin> set qs"
  shows "ylow g L (fold (\<lambda>p. raise g p l) ps (tell (set ps) a s)) (fold (\<lambda>p. raise g p l) qs (tell (set qs) b t))"
proof -
  let ?s = "settle g s (raised g (set ps) l s)" and ?t = "settle g t (raised g (set qs) l t)"
  have after: "ylow g L ?s ?t" by (rule raised_consistent[OF low ok tight wait same])
  have "ylow g L (tell (set ps) a ?s) (tell (set qs) b ?t)"
  proof (cases "l \<subseteq> L")
    case True
    then show ?thesis using told tell_same[OF after] by simp
  next
    case False
    then have "ylow g L ?s (tell (set ps) a ?s)" "ylow g L ?t (tell (set qs) b ?t)"
      by (auto intro!: tell_high)
    then show ?thesis using after by (blast intro: ylow_sym ylow_trans)
  qed
  then show ?thesis unfolding raises_tell raise_fold[OF ok(1) pd(1)] raise_fold[OF ok(2) pd(2)] .
qed

section \<open>Issuing\<close>

lemma add_same: "ylow g L s t \<Longrightarrow> ylow g L (add_kcap p c s) (add_kcap p c t)"
  by (auto simp: ylow_defs add_kcap_def fun_eq_iff split: if_splits)

lemma badge_same: "ylow g L s t \<Longrightarrow> ylow g L (use_kbadge x b s) (use_kbadge x b t)"
  by (auto simp: ylow_defs use_kbadge_def fun_eq_iff split: if_splits)

lemma issue_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "waiting_ok g L s" "tight_config g"
    and "sys_ok g (add_kcap p c s)" "sys_ok g (add_kcap p c t)"
  shows "ylow g L (issue_kcap g p c s) (issue_kcap g p c t)" and "ylow g L (mint_kcap g p c s) (mint_kcap g p c t)"
  using add_same[OF assms(1)] raise_consistent[OF add_same[OF assms(1)] assms(6,7,5)] assms(4)
  by (simp_all add: issue_kcap_def mint_kcap_def)

lemma issue_invisible:
  assumes "sys_ok g (add_kcap p c s)" "waiting_ok g L s" "tight_config g" "\<not> y_taint s p \<subseteq> L"
  shows "ylow g L s (issue_kcap g p c s)" and "ylow g L s (mint_kcap g p c s)"
proof -
  have "ylow g L (add_kcap p c s) (raise g p l (add_kcap p c s))" for l
    by (rule high_raise_ok[OF assms(1) _ assms(3)]) (use assms(2,4) in simp_all)
  then show "ylow g L s (issue_kcap g p c s)" "ylow g L s (mint_kcap g p c s)"
    using high_add[OF assms(4)] by (auto simp: issue_kcap_def mint_kcap_def intro: ylow_trans)
qed

lemma mint_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "waiting_ok g L s" "tight_config g"
  shows "ylow g L (sup_raw g (SMint p x R b) s) (sup_raw g (SMint p x R b) t)"
proof -
  let ?c = "\<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = Some b, k_line = []\<rparr>"
  have badges: "y_badges t = y_badges s" using assms(1) by (simp add: ylow_def)
  note used = badge_same[OF assms(1), of x b]
  let ?go = "\<lambda>u. p \<noteq> monitor_pd \<and> g_kind g x = Some Tool \<and> holds_selected g u p x (Some b) \<and> \<not> unsafe g u p x R"
  have wait: "waiting_ok g L (use_kbadge x b s)" using assms(4) by (simp add: waiting_ok_def use_kbadge_def)
  have add: "sys_ok g (add_kcap p ?c (use_kbadge x b u))" if "?go u" "sys_ok g u" for u
    by (rule sys_ok_add) (use that in \<open>simp_all add: unsafe_def\<close>)
  show ?thesis
  proof (cases "y_taint s p \<subseteq> L")
    case True
    then have "unsafe g t p x R = unsafe g s p x R" "holds_selected g t p x (Some b) = holds_selected g s p x (Some b)"
      using ylow_dom(1)[OF assms(1)] ylow_client[OF assms(1)] by (simp_all add: unsafe_def holds_selected_def)
    moreover have "ylow g L (mint_kcap g p ?c (use_kbadge x b s)) (mint_kcap g p ?c (use_kbadge x b t))"
      if "?go s" "?go t"
      using issue_consistent(2)[OF used _ _ wait assms(5) add add] assms(2,3) that by simp
    ultimately show ?thesis using assms(1) used badges by simp
  next
    case False
    then have t: "\<not> y_taint t p \<subseteq> L" using ylow_high[OF assms(1)] by blast
    have "ylow g L (use_kbadge x b s) (mint_kcap g p ?c (use_kbadge x b s))" if "?go s"
      using issue_invisible(2)[OF add wait assms(5)] assms(2) that False by simp
    moreover have "ylow g L (use_kbadge x b t) (mint_kcap g p ?c (use_kbadge x b t))" if "?go t"
      using issue_invisible(2)[OF add waiting_ylow[OF wait used] assms(5)] assms(3) that t by simp
    ultimately have "ylow g L u v"
      if "u = use_kbadge x b s \<or> ?go s \<and> u = mint_kcap g p ?c (use_kbadge x b s)"
        "v = use_kbadge x b t \<or> ?go t \<and> v = mint_kcap g p ?c (use_kbadge x b t)" for u v
      using that used by (blast intro: ylow_sym ylow_trans)
    then show ?thesis using assms(1) badges by simp
  qed
qed

lemma declassify_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "waiting_ok g L s" "tight_config g"
  shows "ylow g L (sup_raw g (SDeclassify p x b) s) (sup_raw g (SDeclassify p x b) t)"
proof -
  let ?c = "\<lparr>k_obj = x, k_rights = {Call}, k_issued = {Call}, k_badge = Some b, k_line = []\<rparr>"
  have badges: "y_badges t = y_badges s" using assms(1) by (simp add: ylow_def)
  note used = badge_same[OF assms(1), of x b]
  show ?thesis
  proof (cases "y_taint s p \<subseteq> L")
    case True
    then have "holds_selected g t p x (Some b) = holds_selected g s p x (Some b)"
      using ylow_client[OF assms(1)] by (simp add: holds_selected_def)
    then show ?thesis using assms(1) badges used add_same[OF used] by simp
  next
    case False
    then have t: "\<not> y_taint t p \<subseteq> L" using ylow_high[OF assms(1)] by blast
    have "ylow g L (use_kbadge x b s) (add_kcap p ?c (use_kbadge x b s))"
      "ylow g L (use_kbadge x b t) (add_kcap p ?c (use_kbadge x b t))"
      using high_add False t by simp_all
    then have "ylow g L u v" if "u = use_kbadge x b s \<or> u = add_kcap p ?c (use_kbadge x b s)"
        "v = use_kbadge x b t \<or> v = add_kcap p ?c (use_kbadge x b t)" for u v
      using that used by (blast intro: ylow_sym ylow_trans)
    then show ?thesis using assms(1) badges by simp
  qed
qed

lemma take_back_same:
  assumes "ylow g L s t"
  shows "ylow g L (take_back g x p s) (take_back g x p t)"
proof -
  have "ydom_view L (take_back g x p s) q = ydom_view L (take_back g x p t) q" for q
    using ylow_domD[OF assms, of q] by (auto simp: ydom_view_def take_back_def split: if_splits)
  moreover have "yobj_view g L (take_back g x p s) y = yobj_view g L (take_back g x p t) y" for y
    using ylow_objD[OF assms, of y] by (auto simp: yobj_view_def take_back_def split: if_splits)
  ultimately show ?thesis using assms by (simp add: ylow_def fun_eq_iff)
qed

lemma grant_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "waiting_ok g L s" "tight_config g"
  shows "ylow g L (sup_raw g (SGrant p x R) s) (sup_raw g (SGrant p x R) t)"
proof -
  let ?c = "\<lparr>k_obj = x, k_rights = R, k_issued = R, k_badge = None, k_line = []\<rparr>"
  let ?s = "grant_from g x p R s" and ?t = "grant_from g x p R t"
  note step = sup_raw_grant[of g p x R]
  have low: "ylow g L ?s ?t" using assms(1) take_back_same[OF assms(1)] by (auto simp: grant_from_def)
  have ok: "sys_ok g ?s" "sys_ok g ?t" using assms(2,3) by (simp_all add: sys_ok_grant_from)
  have wait: "waiting_ok g L ?s" using assms(4) by (simp add: waiting_ok_def grant_from_def)
  show ?thesis
  proof (cases "p = monitor_pd \<or> R = {} \<or> Call \<in> R \<or> \<not> is_mem g x")
    case True
    then show ?thesis unfolding step using assms(1) by simp
  next
    case go: False
    then have p: "p \<noteq> monitor_pd" by blast
    show ?thesis
    proof (cases "y_taint ?s p \<subseteq> L")
      case True
      then have "unsafe g ?t p x R = unsafe g ?s p x R" using ylow_dom(1)[OF low] by (simp add: unsafe_def)
      then show ?thesis unfolding step
        using go low issue_consistent[OF low ok wait assms(5) sys_ok_grant[OF assms(2) p] sys_ok_grant[OF assms(3) p]]
        by simp
    next
      case False
      then have t: "\<not> y_taint ?t p \<subseteq> L" using ylow_high[OF low] by blast
      have "ylow g L ?s (sup_raw g (SGrant p x R) s)" unfolding step
        using go ylow_refl issue_invisible[OF sys_ok_grant[OF assms(2) p] wait assms(5) False] by simp
      moreover have "ylow g L ?t (sup_raw g (SGrant p x R) t)" unfolding step
        using go ylow_refl issue_invisible[OF sys_ok_grant[OF assms(3) p] waiting_ylow[OF wait low] assms(5) t] by simp
      ultimately show ?thesis using low by (blast intro: ylow_sym ylow_trans)
    qed
  qed
qed

section \<open>A domain within L acts the same way in both runs\<close>

lemma low_answer:
  assumes low: "ylow g L s t" and ok: "sys_ok g s" "sys_ok g t" and wait: "waiting_ok g L s"
    and tight: "tight_config g" and p: "p \<noteq> monitor_pd" and told: "l \<subseteq> L \<Longrightarrow> a = b"
  shows "ylow g L (raise g p l (tell {p} a s)) (raise g p l (tell {p} b t))"
  using answer_consistent[OF low ok tight wait,
      of "[p]" "[p]" l a b] p told by simp

lemma give_consistent:
  assumes low: "ylow g L s t" and ok: "sys_ok g s" "sys_ok g t" and wait: "waiting_ok g L s"
    and tight: "tight_config g" and p: "y_taint s p \<subseteq> L" and q: "q \<noteq> monitor_pd" and c: "y_caps s p k = Some c"
  defines "after \<equiv> \<lambda>u. if refused_quietly g u p q c then u else issue_kcap g q (derive (p, k) c (k_rights c)) u"
  shows "ylow g L (after s) (after t)"
proof -
  have c': "y_caps t p k = Some c" using ylow_dom(2)[OF low p] c by simp
  show ?thesis
  proof (cases "y_taint s q \<subseteq> L")
    case True
    then have "refused_quietly g t p q c = refused_quietly g s p q c"
      using ylow_dom(1)[OF low p] ylow_dom(1)[OF low True] ylow_client[OF low True]
      by (simp add: refused_quietly_def unsafe_def holds_selected_def)
    then show ?thesis unfolding after_def
      using low issue_consistent[OF low ok wait tight sys_ok_give[OF ok(1) c _ q] sys_ok_give[OF ok(2) c' _ q]] by simp
  next
    case False
    then have t: "\<not> y_taint t q \<subseteq> L" using ylow_high[OF low] by blast
    have "ylow g L s (after s)" "ylow g L t (after t)" unfolding after_def
      using ylow_refl issue_invisible[OF sys_ok_give[OF ok(1) c _ q] wait tight False]
        issue_invisible[OF sys_ok_give[OF ok(2) c' _ q] waiting_ylow[OF wait low] tight t] by simp_all
    then show ?thesis using low by (blast intro: ylow_sym ylow_trans)
  qed
qed

lemma low_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "waiting_ok g L s" "tight_config g" "y_taint s p \<subseteq> L"
  shows "ylow g L (dom_raw g p a s) (dom_raw g p a t)"
proof -
  note low = assms(1) and same = ylow_dom[OF assms(1,6)]
  have obj: "y_mem t x = y_mem s x" "y_recv t x = y_recv s x" "y_resp t x = y_resp s x" if "g_label g x \<subseteq> L" for x
    using ylow_objD[OF low, of x] that by (simp_all add: yobj_view_def)
  have tell: "ylow g L (tell {p} b s) (tell {p} b t)" for b by (rule tell_same[OF low])
  have pd: "p \<noteq> monitor_pd" if "y_caps s p k = Some c" for k c by (rule sys_ok_cap(1)[OF assms(2) that])
  show ?thesis
  proof (cases a)
    case (DRead k)
    have "ylow g L (raise g p (g_label g x) (tell {p} (Data [y_mem s x]) s))
        (raise g p (g_label g x) (tell {p} (Data [y_mem t x]) t))" if "y_caps s p k = Some c" for x c
      by (rule low_answer[OF assms(1-5) pd[OF that]]) (simp add: obj)
    then show ?thesis unfolding DRead using tell by (simp add: same Let_def split: option.split)
  next
    case (DWrite k d)
    have "ylow g L (s\<lparr>y_mem := (y_mem s)(x := d)\<rparr>) (t\<lparr>y_mem := (y_mem t)(x := d)\<rparr>)"
      "ylow g L (s\<lparr>y_queue := (y_queue s)(x := y_queue s x @ [m])\<rparr>) (t\<lparr>y_queue := (y_queue t)(x := y_queue t x @ [m])\<rparr>)"
      for x m
      using low by (auto simp: ylow_defs fun_eq_iff split: if_splits)
    then show ?thesis unfolding DWrite using tell tell_same by (auto simp: same Let_def split: option.split)
  next
    case (DCall k d hold)
    have "ylow g L (s\<lparr>y_calls := (y_calls s)(x := y_calls s x @ [m])\<rparr>) (t\<lparr>y_calls := (y_calls t)(x := y_calls t x @ [m])\<rparr>)"
      for x m
      using low by (auto simp: ylow_defs fun_eq_iff split: if_splits)
    moreover have "ylow g L (tell {p} b (put x d s)) (tell {p} b (put x d t))" for x b
      by (rule tell_same[OF ylow_put[OF low]])
    moreover have "ylow g L
        (raise g p (g_label g x) (tell {p} (Data (g_answer g x (y_resp s x) (y_recv s x @ [d]))) (put x d s)))
        (raise g p (g_label g x) (tell {p} (Data (g_answer g x (y_resp t x) (y_recv t x @ [d]))) (put x d t)))"
      if "y_caps s p k = Some c" for x c
      by (rule low_answer[OF ylow_put[OF low] _ _ _ assms(5) pd[OF that]]) (use assms(2-4) obj in simp_all)
    ultimately show ?thesis unfolding DCall using tell tell_same by (simp add: same Let_def split: option.split)
  next
    case (DCopy k R)
    then show ?thesis using tell tell_same[OF add_same[OF low]] by (simp add: same split: option.split)
  next
    case (DGive k via q)
    show ?thesis
    proof (cases "\<exists>c v. y_caps s p k = Some c \<and> y_caps s p via = Some v \<and> q \<noteq> monitor_pd \<and> k_rights c \<noteq> {} \<and>
        Grant \<in> k_rights v \<and> g_kind g (k_obj v) = Some Tool \<and> g_server g (k_obj v) = Some q \<and>
        clears (g_clear g (k_obj v)) (y_taint s p)")
      case True
      then obtain c v where c: "y_caps s p k = Some c" "y_caps s p via = Some v" "q \<noteq> monitor_pd" "k_rights c \<noteq> {}"
        "Grant \<in> k_rights v" "g_kind g (k_obj v) = Some Tool" "g_server g (k_obj v) = Some q"
        "clears (g_clear g (k_obj v)) (y_taint s p)" by blast
      show ?thesis unfolding DGive
        using tell_same[OF give_consistent[OF assms c(3,1)]] by (simp add: same c split del: if_split)
    next
      case False
      then have "dom_raw g p a s = tell {p} Refused s" "dom_raw g p a t = tell {p} Refused t"
        unfolding DGive by (auto simp: same split: option.split)
      then show ?thesis using tell by simp
    qed
  qed (simp add: low)
qed

section \<open>So does a tool server within L\<close>

lemma low_serve_raw:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "waiting_ok g L s" "tight_config g" "g_label g x \<subseteq> L"
  shows "ylow g L (srv_raw g x a s) (srv_raw g x a t)"
proof -
  note low = assms(1)
  have same: "y_recv t x = y_recv s x" "y_resp t x = y_resp s x" "y_queue t x = y_queue s x" "y_calls t x = y_calls s x"
    using ylow_objD[OF low, of x] assms(6) by (simp_all add: yobj_view_def)
  let ?rest = "\<lambda>d ms u. u\<lparr>y_recv := (y_recv u)(x := d), y_calls := (y_calls u)(x := ms)\<rparr>"
  have rest: "ylow g L (?rest d ms s) (?rest d ms t)" for d ms
    using low by (auto simp: ylow_defs fun_eq_iff split: if_splits)
  have ok: "sys_ok g (?rest d ms u)" "waiting_ok g L u \<Longrightarrow> waiting_ok g L (?rest d ms u)"
    if "sys_ok g u" "set ms \<subseteq> set (y_calls u x)" for d ms u
    by (rule sys_ok_cong[OF that(1)]; use that(2) in \<open>auto split: if_split_asm\<close>)
      (erule waiting_less; use that(2) in \<open>auto\<close>)
  have pd: "p \<noteq> monitor_pd" if "(b, p, d) \<in> set (y_calls s x)" for b p d
    using sys_okD(2)[OF assms(2)] that unfolding messages_ok_def by blast
  show ?thesis
  proof (cases a)
    case VTake
    then show ?thesis using low by (auto simp: ylow_defs fun_eq_iff split: if_splits)
  next
    case VReply
    have "monitor_pd \<notin> set (map (fst \<circ> snd) (y_calls s x))" using pd by fastforce
    then show ?thesis unfolding VReply srv_raw.simps Let_def same
      by (intro answer_consistent[OF rest ok(1)[OF assms(2)] ok(1)[OF assms(3)] assms(5) ok(2)[OF assms(2) _ assms(4)]]) simp_all
  next
    case (VAnswer b)
    show ?thesis
    proof (cases "find (\<lambda>(b', _, _). b' = b) (y_calls s x)")
      case None
      then show ?thesis using low by (simp add: VAnswer same)
    next
      case (Some m)
      obtain p d where m: "m = (b, p, d)" "m \<in> set (y_calls s x)" by (rule find_call[OF Some])
      have sub: "set (remove1 m (y_calls s x)) \<subseteq> set (y_calls s x)" by (rule set_remove1_subset)
      then have sub': "set (remove1 m (y_calls s x)) \<subseteq> set (y_calls t x)" by (simp add: same)
      have "p \<noteq> monitor_pd" using pd m by blast
      then show ?thesis unfolding VAnswer srv_raw.simps same Some option.case Let_def m(1) fst_conv snd_conv
        by (intro low_answer[OF rest ok(1)[OF assms(2) sub[unfolded m(1)]] ok(1)[OF assms(3) sub'[unfolded m(1)]]
              ok(2)[OF assms(2) sub[unfolded m(1)] assms(4)] assms(5)]) simp_all
    qed
  next
    case (VAccept b)
    have "ylow g L (u\<lparr>y_recv := (y_recv u)(x := d), y_queue := (y_queue u)(x := ms)\<rparr>)
        (v\<lparr>y_recv := (y_recv v)(x := d), y_queue := (y_queue v)(x := ms)\<rparr>)" if "ylow g L u v" for d ms u v
      using that by (auto simp: ylow_defs fun_eq_iff split: if_splits)
    then show ?thesis unfolding VAccept srv_raw.simps same using low rest by (simp split: option.split)
  next
    case (VFill y d)
    then show ?thesis using low by (auto simp: ylow_defs fun_eq_iff split: if_splits)
  qed (simp add: low)
qed

lemma view_within: "ylow g L s t \<Longrightarrow> l \<subseteq> L \<Longrightarrow> yobj_view g l t = yobj_view g l s"
proof
  fix x assume low: "ylow g L s t" and l: "l \<subseteq> L"
  show "yobj_view g l t x = yobj_view g l s x"
    using ylow_objD[OF low, of x] l by (auto simp: yobj_view_def split: if_splits)
qed

lemma serve_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "callers_ok g L s" "tight_config g"
  shows "ylow g L (ystep g prog (Serve x server) s) (ystep g prog (Serve x server) t)"
proof (cases "g_label g x \<subseteq> L")
  case True
  show ?thesis unfolding ystep.simps view_within[OF assms(1) True]
    by (rule srv_leave_consistent[OF assms low_serve_raw[OF assms(1-3) callers_waiting[OF assms(4)] assms(5) True]])
next
  case False
  have "ylow g L s (ystep g prog (Serve x server) s)" "ylow g L t (ystep g prog (Serve x server) t)"
    using high_serve[OF assms(2,4,5) False] high_serve[OF assms(3) callers_ylow[OF assms(4,1)] assms(5) False] by blast+
  then show ?thesis using assms(1) by (blast intro: ylow_sym ylow_trans)
qed

section \<open>THM-10, THM-13 and THM-14\<close>

text \<open>
  Clean-up goes by badge. If another domain holds a copy of the capability behind a call, that
  domain decides whether the call outlives the caller's own capability, and the caller can see
  whether it did. All three theorems therefore need callers_ok: a caller within L waits only for
  a tool within L, and then whoever else may call that tool is within L as well.

  THM-10: a revocation or narrowing shows an observer nothing about how two systems differ.
\<close>

theorem revocation_no_covert_channel:
  assumes "tight_config g" "sys_ok g s" "sys_ok g t" "callers_ok g L s" "ylow g L s t"
  shows "ylow g L (sup_step g (SRevoke k) s) (sup_step g (SRevoke k) t)"
    and "ylow g L (sup_step g (SNarrow k R) s) (sup_step g (SNarrow k R) t)"
  by (rule sup_leave_consistent[OF assms(5,2-4,1)],
      rule revoke_consistent[OF assms(5,2,3) callers_waiting[OF assms(4)] assms(1)]
        narrow_consistent[OF assms(5,2,3) callers_waiting[OF assms(4)] assms(1)])+

text \<open>
  THM-13: when a domain above L loses a capability, the observer cannot tell that anything
  happened, so cannot tell whether the victim held it or had a message queued. The
  exception is a capability that an observable domain holds and that was derived from the
  revoked one, because its holder sees it go.
\<close>

theorem high_revocation_invisible:
  assumes "tight_config g" "sys_ok g s" "callers_ok g L s" "\<not> y_taint s (fst k) \<subseteq> L"
    and "\<forall>p i c. y_taint s p \<subseteq> L \<and> y_caps s p i = Some c \<longrightarrow> k \<notin> fst ` set (k_line c)"
  shows "ylow g L s (sup_step g (SRevoke k) s)"
    and "ylow g L s (sup_step g (SNarrow k R) s)"
proof -
  have k: "k \<notin> fst ` set (k_line c)" if "y_taint s p \<subseteq> L" "y_caps s p i = Some c" for p i c
    using assms(5) that by blast
  show "ylow g L s (sup_step g (SRevoke k) s)" "ylow g L s (sup_step g (SNarrow k R) s)"
    by (rule sup_leave_invisible[OF assms(2,3,1)], rule high_revoke_invisible[OF assms(2) callers_waiting[OF assms(3)] assms(1,4) k]; assumption)+
qed

text \<open>THM-14: nor can it tell when such a domain loses access because its taint rose.\<close>

theorem high_taint_rise_invisible:
  assumes "tight_config g" "sys_ok g s" "callers_ok g L s" "\<not> y_taint s p \<subseteq> L"
  shows "ylow g L s (sup_step g (STaint p l) s)"
  by (rule sup_leave_invisible[OF assms(2,3,1) high_taint_invisible[OF assms(2) callers_waiting[OF assms(3)] assms(1,4)]])

section \<open>One step\<close>

lemma sup_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "waiting_ok g L s" "tight_config g"
  shows "ylow g L (sup_raw g r s) (sup_raw g r t)"
proof (cases r)
  case (SGrant p x R)
  show ?thesis unfolding SGrant by (rule grant_consistent[OF assms])
next
  case (SNarrow k R)
  show ?thesis unfolding SNarrow by (rule narrow_consistent[OF assms])
next
  case (SRevoke k)
  show ?thesis unfolding SRevoke by (rule revoke_consistent[OF assms])
next
  case (STaint p l)
  show ?thesis unfolding STaint by (rule taint_consistent[OF assms])
next
  case (SMint p x R b)
  show ?thesis unfolding SMint by (rule mint_consistent[OF assms])
next
  case (SDeclassify p x b)
  show ?thesis unfolding SDeclassify by (rule declassify_consistent[OF assms])
qed

lemma ystep_consistent:
  assumes low: "ylow g L s t" and ok: "sys_ok g s" "sys_ok g t" and callers: "callers_ok g L s" and tight: "tight_config g"
    and same: "visible g L (release g prog e s) = visible g L (release g prog e t)"
  shows "ylow g L (ystep g prog e s) (ystep g prog e t)"
proof (cases e)
  case (Ask r)
  then show ?thesis using sup_leave_consistent[OF low ok callers tight sup_consistent[OF low ok callers_waiting[OF callers] tight]] by simp
next
  case (Go p)
  show ?thesis
  proof (cases "y_taint s p \<subseteq> L")
    case True
    then show ?thesis
      using Go dom_leave_consistent[OF low ok callers tight low_consistent[OF low ok callers_waiting[OF callers] tight True]] ylow_dom[OF low True] by simp
  next
    case False
    then show ?thesis using Go high_step_consistent[OF low tight ok callers False] same by simp
  qed
next
  case (Serve x server)
  then show ?thesis using serve_consistent[OF low ok callers tight] by simp
qed

section \<open>THM-09\<close>

text \<open>
  Two systems that look the same to an observer at L still look the same after any
  sequence of grants, narrowings, revocations, taints, arbitrary agent behaviour and arbitrary
  tool servers, provided the sanitisers released the same visible messages. Capabilities may be
  passed on. Every state that a run from boot reaches meets the conditions on s and t.
\<close>

theorem dynamic_confidentiality:
  assumes "tight_config g" "sys_ok g s" "sys_ok g t" "ylow g L s t" "callers_ok g L s"
    and "releases g L prog es s = releases g L prog es t"
  shows "ylow g L (yrun g prog es s) (yrun g prog es t)"
  using assms(2-)
proof (induction es arbitrary: s t)
  case Nil
  then show ?case by (simp add: yrun_def)
next
  case (Cons e es)
  have san: "open_sanitisers g" using assms(1) by (simp add: tight_config_def)
  have rel: "visible g L (release g prog e s) = visible g L (release g prog e t)"
    "releases g L prog es (ystep g prog e s) = releases g L prog es (ystep g prog e t)"
    using Cons.prems(5) by simp_all
  have "ylow g L (ystep g prog e s) (ystep g prog e t)"
    by (rule ystep_consistent[OF Cons.prems(3,1,2,4) assms(1) rel(1)])
  from Cons.IH[OF sys_ok_step[OF san Cons.prems(1)] sys_ok_step[OF san Cons.prems(2)] this
      callers_ok_step[OF Cons.prems(4)] rel(2)]
  show ?case by (simp add: yrun_def)
qed

text \<open>From boot: an external service learns no more about the secrets than was released.\<close>

corollary external_service_learns_only_releases:
  assumes "tight_config g" "\<And>x. g_label g x \<subseteq> L \<Longrightarrow> d x = d' x \<and> r x = r' x" "g_label g snk \<subseteq> L"
    and "releases g L prog es (yboot d r) = releases g L prog es (yboot d' r')"
  shows "y_recv (yrun g prog es (yboot d r)) snk = y_recv (yrun g prog es (yboot d' r')) snk"
proof -
  have "ylow g L (yrun g prog es (yboot d r)) (yrun g prog es (yboot d' r'))"
    by (rule dynamic_confidentiality[OF assms(1) sys_ok_boot sys_ok_boot ylow_boot callers_boot assms(4)])
      (rule assms(2))
  from ylow_objD[OF this, of snk] assms(3) show ?thesis by (simp add: yobj_view_def)
qed

section \<open>Non-vacuity witnesses\<close>

text \<open>
  The hypotheses hold for two different secrets, the agent is tainted, loses the network,
  and something is released.
\<close>

lemma dynamic_confidentiality_nonvacuous:
  fixes s t
  defines "s \<equiv> yboot (x_data ''0'') (\<lambda>_. '''')" and "t \<equiv> yboot (x_data ''1'') (\<lambda>_. '''')"
    and "es \<equiv> x_before @ [Go ''agent'']"
  shows "tight_config x_config \<and> sys_ok x_config s \<and> sys_ok x_config t \<and> ylow x_config {} s t \<and> s \<noteq> t"
    and "callers_ok x_config {} s"
    and "releases x_config {} x_agent es s = releases x_config {} x_agent es t"
    and "y_recv (yrun x_config x_agent es s) ''net'' = [''hello'', ''report'']"
    and "\<not> holds (yrun x_config x_agent es s) ''agent'' ''net'' 7 Call"
proof -
  have "ylow x_config {} s t"
    unfolding s_def t_def by (rule ylow_boot) (simp add: x_config_def x_data_def split: if_splits)
  moreover have "y_mem s ''vault'' \<noteq> y_mem t ''vault''"
    by (simp add: s_def t_def yboot_def x_data_def)
  ultimately show "tight_config x_config \<and> sys_ok x_config s \<and> sys_ok x_config t \<and>
      ylow x_config {} s t \<and> s \<noteq> t"
    using x_tight sys_ok_boot by (auto simp: s_def t_def)
  show "callers_ok x_config {} s" unfolding s_def by (rule callers_boot)
  have final: "yrun x_config x_agent es (yboot (x_data v) (\<lambda>_. '''')) =
      x_state v {''cred''} x_caps3 4 [Data [''''], Data [v], Refused, Data [''delivered'']]
        [''hello'', ''report''] {7} {9}" for v
    using x_run[of v] by (simp only: es_def yrun_def fold_append fold_simps o_apply x7)
  have "releases x_config {} x_agent es (yboot (x_data v) (\<lambda>_. '''')) =
      [None, None, None, None, None, None, Some (''net'', ''report'')]" for v
    unfolding es_def x_before_def append.simps releases.simps x0 x1 x2 x3 x4 x5 x6 x_last
    by (simp add: release_def visible_def x_step_defs)
  then show "releases x_config {} x_agent es s = releases x_config {} x_agent es t"
    unfolding s_def t_def by simp
  show "y_recv (yrun x_config x_agent es s) ''net'' = [''hello'', ''report'']"
    unfolding s_def final by (simp add: x_state_def)
  show "\<not> holds (yrun x_config x_agent es s) ''agent'' ''net'' 7 Call"
    unfolding s_def final by (simp add: holds_def x_state_def x_lost_def x_vault_def x_san_def)
qed

text \<open>A victim above L that does hold a capability, next to one that does not.\<close>

lemma revocation_no_covert_channel_nonvacuous:
  "\<exists>s t. sys_ok x_config s \<and> sys_ok x_config t \<and> callers_ok x_config {} s \<and>
     tight_config x_config \<and> ylow x_config {} s t \<and> \<not> y_taint s ''agent'' \<subseteq> {} \<and>
     kcap_at s (''agent'', 1) \<noteq> None \<and> kcap_at t (''agent'', 1) = None \<and>
     (\<forall>p i c. y_taint s p \<subseteq> {} \<and> y_caps s p i = Some c \<longrightarrow> (''agent'', 1) \<notin> fst ` set (k_line c))"
proof -
  let ?with = "\<lambda>caps. (yboot (\<lambda>_. '''') (\<lambda>_. ''''))\<lparr>y_taint := (\<lambda>_. {})(''agent'' := {''cred''}),
    y_caps := (\<lambda>_ _. None)(''agent'' := caps), y_next := \<lambda>_. 2\<rparr>"
  let ?s = "?with [1 \<mapsto> x_vault]" and ?t = "?with (\<lambda>_. None)"
  have "sys_ok x_config ?s" "sys_ok x_config ?t"
    by (auto simp: sys_ok_defs client_def
        yboot_def outbound_def x_vault_def x_config_def monitor_pd_def)
  moreover have "ylow x_config {} ?s ?t"
    by (auto simp: ylow_defs yboot_def fun_eq_iff)
  moreover have "callers_ok x_config {} ?s"
    by (auto simp: callers_ok_def waiting_ok_def yboot_def x_config_def x_vault_def)
  ultimately show ?thesis
    using x_tight by (intro exI[of _ ?s] exI[of _ ?t]) (auto simp: kcap_at_def yboot_def split: if_split_asm)
qed

end
