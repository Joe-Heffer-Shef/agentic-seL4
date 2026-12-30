(*
 * What an observer learns from the monitor's clean-up: nothing. Used by the
 * confidentiality theorems (THM-08 to THM-10, THM-13 and THM-14).
 *)

theory Agentic_Flow_Cleanup
  imports Agentic_Flow_System
begin

section \<open>What a domain above L can reach\<close>

text \<open>
  If every object is tight, a domain above L holds no right to write to or call an
  object that the observer sees, unless the object is a sanitiser.
\<close>

lemma high_outbound:
  assumes "tight_config g" "\<not> y_taint s p \<subseteq> L" "clears (g_clear g x) (y_taint s p)"
    and "g_kind g x \<noteq> Some Sanitiser"
  shows "\<not> g_label g x \<subseteq> L"
  using assms unfolding tight_config_def clears_def by fastforce

section \<open>Clean-up tells the observer nothing new\<close>

text \<open>
  Every request and action that removes rights ends in settle. If the observer cannot
  tell two states apart before clean-up, it cannot tell them apart afterwards. An
  outbound right on an object within L is held by a domain within L, whose capabilities
  the observer already sees, so the two runs drop the same messages.
\<close>

lemma low_outbound:
  assumes "sys_ok g s" "tight_config g" "g_label g x \<subseteq> L" "g_kind g x \<noteq> Some Sanitiser"
    and "holds s p x b r" "r \<in> {Write, Call}"
  shows "y_taint s p \<subseteq> L"
proof (rule ccontr)
  assume high: "\<not> y_taint s p \<subseteq> L"
  obtain k c where c: "y_caps s p k = Some c" "k_obj c = x" "r \<in> k_rights c"
    using assms(5) unfolding holds_def by blast
  then have "clears (g_clear g x) (y_taint s p)"
    using sys_ok_cap(4)[OF assms(1) c(1)] assms(6) by (auto simp: outbound_def)
  then show False using high_outbound[OF assms(2) high _ assms(4)] assms(3) by blast
qed

lemma ylow_holds:
  assumes "ylow g L s t" "y_taint s p \<subseteq> L"
  shows "holds t p = holds s p"
  using ylow_dom(2)[OF assms] by (simp add: holds_def fun_eq_iff)

lemma ylow_client:
  assumes "ylow g L s t" "y_taint s p \<subseteq> L"
  shows "client g t x p = client g s x p"
  using ylow_dom(2)[OF assms] by (simp add: client_def)

lemma ylow_calls_own:
  assumes "ylow g L s t" "y_taint s p \<subseteq> L"
  shows "filter (\<lambda>m. fst (snd m) = p) (y_calls t x) = filter (\<lambda>m. fst (snd m) = p) (y_calls s x)"
  using ylow_domD[OF assms(1), of p] assms(2)
  by (simp add: ydom_view_def fun_eq_iff split: if_splits)

lemma ylow_calls_iff:
  assumes "ylow g L s t" "y_taint s p \<subseteq> L"
  shows "(b, p, d) \<in> set (y_calls t x) \<longleftrightarrow> (b, p, d) \<in> set (y_calls s x)"
  using arg_cong[OF ylow_calls_own[OF assms, of x], of "\<lambda>ms. (b, p, d) \<in> set ms"] by simp

lemma settle_backed:
  assumes low: "ylow g L s' t'" and ok: "sys_ok g (settle g s s')" and tight: "tight_config g"
    and x: "g_label g x \<subseteq> L" "g_kind g x = Some Tool" and h: "holds s' q x b r" "r \<in> {Write, Call}"
  shows "holds t' q x b r"
proof -
  have "y_taint s' q \<subseteq> L"
    using low_outbound[OF ok tight x(1) _ _ h(2), of q b] x(2) h(1) by simp
  then show ?thesis using ylow_holds[OF low] h(1) by simp
qed

text \<open>A buffer loses its contents in one run only if it does in the other.\<close>

lemma settle_wipe:
  assumes low: "ylow g L s t" "ylow g L s' t'" and one: "one_client g t" and less: "shrinks t t'"
    and up: "y_taint s p \<subseteq> y_taint s' p"
    and x: "g_label g x \<subseteq> L" and p: "client g s x p" "y_taint s' p \<subseteq> g_label g x" "\<forall>q. \<not> client g s' x q"
  shows "(\<exists>q. client g t x q \<and> y_taint t' q \<subseteq> g_label g x) \<and> (\<forall>q. \<not> client g t' x q)"
proof -
  have p': "y_taint s' p \<subseteq> L" "y_taint s p \<subseteq> L" using p(2) x up by blast+
  have t: "client g t x p" "y_taint t' p \<subseteq> g_label g x" "\<not> client g t' x p"
    using ylow_client[OF low(1) p'(2)] ylow_client[OF low(2) p'(1)] ylow_dom(1)[OF low(2) p'(1)] p by simp_all
  have "\<not> client g t' x q" for q
    using shrinks_client[OF less] one t(1,3) unfolding one_client_def by blast
  then show ?thesis using t(1,2) by blast
qed

lemma settle_consistent:
  assumes low: "ylow g L s t" "ylow g L s' t'" and tight: "tight_config g"
    and ok: "sys_ok g s" "sys_ok g t" "sys_ok g (settle g s s')" "sys_ok g (settle g t t')"
    and less: "shrinks s s'" "shrinks t t'"
    and up: "\<And>p. y_taint s p \<subseteq> y_taint s' p" "\<And>p. y_taint t p \<subseteq> y_taint t' p"
    and tools: "\<And>x m. m \<in> set (y_queue s' x) \<union> set (y_calls s' x) \<Longrightarrow> g_kind g x = Some Tool"
    and wait: "waiting_ok g L s'"
  shows "ylow g L (settle g s s') (settle g t t')"
proof -
  note sym = ylow_sym[OF low(1)] ylow_sym[OF low(2)]
  have backed: "(\<exists>q. holds s' q x b r) \<longleftrightarrow> (\<exists>q. holds t' q x b r)"
    if "g_label g x \<subseteq> L" "g_kind g x = Some Tool" "r \<in> {Write, Call}" for x b r
    using settle_backed[OF low(2) ok(3) tight that(1,2) _ that(3)]
      settle_backed[OF sym(2) ok(4) tight that(1,2) _ that(3)] by blast
  have obj: "yobj_view g L (settle g s s') x = yobj_view g L (settle g t t') x" for x
  proof (cases "g_label g x \<subseteq> L")
    case x: True
    have same: "y_mem t' x = y_mem s' x" "y_recv t' x = y_recv s' x" "y_resp t' x = y_resp s' x"
      "y_queue t' x = y_queue s' x" "y_calls t' x = y_calls s' x"
      using ylow_objD[OF low(2), of x] x by (simp_all add: yobj_view_def)
    have kept: "(case m of (b, _, _) \<Rightarrow> \<exists>q. holds s' q x b r) \<longleftrightarrow> (case m of (b, _, _) \<Rightarrow> \<exists>q. holds t' q x b r)"
      if "m \<in> set (y_queue s' x) \<union> set (y_calls s' x)" "r \<in> {Write, Call}" for m r
      using backed[OF x tools[OF that(1)] that(2)] by (cases m) simp
    have "y_queue (settle g s s') x = y_queue (settle g t t') x"
      unfolding settle_queue same by (rule filter_cong[OF refl kept]) simp_all
    moreover have "y_calls (settle g s s') x = y_calls (settle g t t') x"
      unfolding settle_calls same by (rule filter_cong[OF refl kept]) simp_all
    moreover have "(\<exists>p. client g s x p \<and> y_taint s' p \<subseteq> g_label g x) \<and> (\<forall>p. \<not> client g s' x p) \<longleftrightarrow>
        (\<exists>p. client g t x p \<and> y_taint t' p \<subseteq> g_label g x) \<and> (\<forall>p. \<not> client g t' x p)"
      using settle_wipe[OF low sys_okD(4)[OF ok(2)] less(2) up(1) x]
        settle_wipe[OF sym sys_okD(4)[OF ok(1)] less(1) up(2) x] by blast
    then have "y_mem (settle g s s') x = y_mem (settle g t t') x"
      unfolding settle_mem same(1) by (simp only:)
    ultimately show ?thesis using same by (simp add: yobj_view_def)
  qed (simp add: yobj_view_def)
  have dom: "ydom_view L (settle g s s') p = ydom_view L (settle g t t') p" for p
  proof (cases "y_taint s' p \<subseteq> L")
    case p: True
    have calls: "filter (\<lambda>m. fst (snd m) = p) (y_calls (settle g s s') x) =
        filter (\<lambda>m. fst (snd m) = p) (y_calls (settle g t t') x)" for x
    proof -
      have swap: "filter (\<lambda>m. fst (snd m) = p) (y_calls (settle g u u') x) =
          filter (\<lambda>(b, _, _). \<exists>q. holds u' q x b Call) (filter (\<lambda>m. fst (snd m) = p) (y_calls u' x))" for u u'
        unfolding settle_calls filter_filter by (rule filter_cong) auto
      show ?thesis unfolding swap ylow_calls_own[OF low(2) p]
      proof (rule filter_cong[OF refl])
        fix m assume m: "m \<in> set (filter (\<lambda>m. fst (snd m) = p) (y_calls s' x))"
        then have "fst (snd m) = p" by simp
        then obtain b d where "m = (b, p, d)" by (cases m) simp
        then show "(case m of (b, _, _) \<Rightarrow> \<exists>q. holds s' q x b Call) \<longleftrightarrow> (case m of (b, _, _) \<Rightarrow> \<exists>q. holds t' q x b Call)"
          using backed[of x Call b] waitingD[OF wait, of b p d x] p tools[of m x] m by auto
      qed
    qed
    then show ?thesis using ylow_domD[OF low(2), of p] ylow_dom(1)[OF low(2) p] p
      by (simp add: ydom_view_def)
  next
    case False
    then show ?thesis using ylow_high[OF low(2)] by (simp add: ydom_view_def)
  qed
  show ?thesis using dom obj low(2) unfolding ylow_def by (simp add: fun_eq_iff)
qed

lemma tools_only:
  "sys_ok g s \<Longrightarrow> m \<in> set (y_queue s x) \<union> set (y_calls s x) \<Longrightarrow> g_kind g x = Some Tool"
  using sys_okD(2)[of g s] unfolding messages_ok_def by (cases m) blast

lemma waiting_tell_put [simp]:
  "waiting_ok g L (tell P a s) = waiting_ok g L s" "waiting_ok g L (put x d s) = waiting_ok g L s"
  "y_taint (tell P a s) = y_taint s" "y_taint (put x d s) = y_taint s"
  by (simp_all add: waiting_ok_def tell_def put_def)

lemma waiting_add [simp]: "waiting_ok g L (add_kcap p c s) = waiting_ok g L s"
  by (simp add: waiting_ok_def)

section \<open>Losing a server's endpoints with its buffer\<close>

text \<open>
  Every step ends in leave, which takes the endpoints of a server away from a domain
  that lost a buffer there. A domain within L loses the same endpoints in both runs,
  because the observer sees its capabilities. A domain above L holds none that the
  observer sees.
\<close>

lemma leave_consistent:
  assumes low: "ylow g L s t" "ylow g L s' t'" and ok: "sys_ok g s'" "sys_ok g t'" and tight: "tight_config g"
    and up: "\<And>p. y_taint s p \<subseteq> y_taint s' p" "\<And>p. y_taint t p \<subseteq> y_taint t' p"
    and wait: "waiting_ok g L s'"
  shows "ylow g L (leave g s s') (leave g t t')"
  unfolding leave_def
proof (rule settle_consistent[OF low(2) _ tight ok sys_ok_leave[OF ok(1), unfolded leave_def]
      sys_ok_leave[OF ok(2), unfolded leave_def] strip_shrinks strip_shrinks])
  have lost: "lost_server g t t' p S = lost_server g s s' p S" if p: "y_taint s' p \<subseteq> L" for p S
  proof -
    have "y_taint s p \<subseteq> L" using p up(1) by blast
    then show ?thesis using ylow_client[OF low(1)] ylow_client[OF low(2) p] by (simp add: lost_server_def)
  qed
  have caps: "y_caps (strip g t t') p = y_caps (strip g s s') p" if p: "y_taint s' p \<subseteq> L" for p
    using ylow_dom(2)[OF low(2) p] lost[OF p] by (simp add: strip_def unserved_def)
  have "ydom_view L (strip g s s') p = ydom_view L (strip g t t') p" for p
  proof (cases "y_taint s' p \<subseteq> L")
    case p: True
    then show ?thesis using ylow_domD[OF low(2), of p] caps[OF p] ylow_dom(1)[OF low(2) p]
      by (simp add: ydom_view_def)
  next
    case False
    then show ?thesis using ylow_high[OF low(2), of p] by (simp add: ydom_view_def)
  qed
  moreover have "yobj_view g L (strip g a b) = yobj_view g L b" for a b by (simp add: yobj_view_def fun_eq_iff)
  ultimately show low': "ylow g L (strip g s s') (strip g t t')" using low(2) by (simp add: ylow_def fun_eq_iff)
  show "g_kind g x = Some Tool" if "m \<in> set (y_queue (strip g s s') x) \<union> set (y_calls (strip g s s') x)" for x m
    using tools_only[OF ok(1)] that by simp
  show "waiting_ok g L (strip g s s')" using wait by (simp add: waiting_ok_def)
qed simp_all

section \<open>What a step leaves for the clean-up\<close>

text \<open>Taints only grow, and a domain within L waits only for tools within L.\<close>

definition ready :: "config \<Rightarrow> label \<Rightarrow> sys \<Rightarrow> sys \<Rightarrow> bool" where
  "ready g L s t \<equiv> (\<forall>p. y_taint s p \<subseteq> y_taint t p) \<and> waiting_ok g L t"

lemma ready_callers: "callers_ok g L t \<Longrightarrow> (\<And>p. y_taint s p \<subseteq> y_taint t p) \<Longrightarrow> ready g L s t"
  using callers_waiting by (simp add: ready_def)

lemma raise_up: "y_taint s p \<subseteq> y_taint (raise g q l s) p"
  by (simp add: raise_raised)

lemma raises_up: "y_taint s p \<subseteq> y_taint (fold (\<lambda>p. raise g p l) ps s) p"
proof (induction ps arbitrary: s)
  case (Cons q ps)
  then show ?case using raise_up[of s p g q l] by fastforce
qed simp

lemma issue_up: "y_taint s q \<subseteq> y_taint (issue_kcap g p c s) q" "y_taint s q \<subseteq> y_taint (mint_kcap g p c s) q"
  using raise_up[of "add_kcap p c s" q g p "g_label g (k_obj c)"] by (simp_all add: issue_kcap_def mint_kcap_def)

lemma ready_sup:
  assumes "callers_ok g L s"
  shows "ready g L s (sup_raw g r s)"
proof (rule ready_callers[OF callers_sup_raw[OF assms]])
  show "y_taint s q \<subseteq> y_taint (sup_raw g r s) q" for q
  proof (cases r)
    case (SGrant p x R)
    have "y_taint (grant_from g x p R s) = y_taint s" by (simp add: grant_from_def)
    then show ?thesis unfolding SGrant sup_raw_grant
      using issue_up(1)[of "grant_from g x p R s" q] by simp
  next
    case (SMint p x R b)
    then show ?thesis using issue_up(2)[of "use_kbadge x b s" q] by simp
  next
    case (STaint p l)
    then show ?thesis using raise_up by simp
  qed (simp_all add: without_def[symmetric] split: option.split)
qed

lemma ready_dom:
  assumes "callers_ok g L s"
  shows "ready g L s (dom_raw g p a s)"
proof (rule ready_callers[OF callers_dom_raw[OF assms]])
  have up: "y_taint s q \<subseteq> y_taint (raise g r l t) q" if "y_taint t = y_taint s" for q r l t
    using raise_up[of t q g r l] that by simp
  show "y_taint s q \<subseteq> y_taint (dom_raw g p a s) q" for q
    using issue_up(1)[of s q] by (cases a) (auto simp: Let_def split: option.split intro: subsetD[OF up])
qed

lemma ready_consistent:
  assumes "ylow g L s t" "ylow g L s' t'" "sys_ok g s'" "sys_ok g t'" "tight_config g" "ready g L s s'" "ready g L t t'"
  shows "ylow g L (leave g s s') (leave g t t')"
  using leave_consistent[OF assms(1-5)] assms(6,7) unfolding ready_def by blast

lemma leave_invisible:
  assumes "ylow g L s s'" "sys_ok g s" "sys_ok g s'" "callers_ok g L s" "tight_config g" "ready g L s s'"
  shows "ylow g L s (leave g s s')"
proof -
  have "ylow g L (leave g s s) (leave g s s')"
    by (rule ready_consistent[OF ylow_refl assms(1-3,5) _ assms(6)]) (rule ready_callers[OF assms(4)], simp)
  then show ?thesis using leave_idle[OF assms(2) refl] by simp
qed

lemma ready_srv:
  assumes "callers_ok g L s"
  shows "ready g L s (srv_raw g x a s)"
proof (rule ready_callers[OF callers_srv_raw[OF assms]])
  have up: "y_taint s q \<subseteq> y_taint (fold (\<lambda>p. raise g p l) ps t) q" if "y_taint t = y_taint s" for q l ps t
    using raises_up[of t q g l ps] that by simp
  show "y_taint s q \<subseteq> y_taint (srv_raw g x a s) q" for q
  proof (cases a)
    case VReply
    then show ?thesis unfolding VReply srv_raw.simps Let_def by (intro up) simp
  next
    case (VAnswer b)
    then show ?thesis using raise_up by (auto simp: Let_def split: option.split intro: subsetD[OF up[where ps = "[_]", simplified]])
  next
    case (VAccept b)
    then show ?thesis by (simp split: option.split)
  qed simp_all
qed

lemma tight_open: "tight_config g \<Longrightarrow> open_sanitisers g"
  by (simp add: tight_config_def)

lemma sup_leave_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "callers_ok g L s" "tight_config g"
    and "ylow g L (sup_raw g r s) (sup_raw g r t)"
  shows "ylow g L (sup_step g r s) (sup_step g r t)"
proof -
  note san = tight_open[OF assms(5)]
  show ?thesis unfolding sup_step_def
    by (rule ready_consistent[OF assms(1,6) sys_ok_sup_raw[OF assms(2) san] sys_ok_sup_raw[OF assms(3) san] assms(5)
          ready_sup[OF assms(4)] ready_sup[OF callers_ylow[OF assms(4,1)]]])
qed

lemma sup_leave_invisible:
  assumes "sys_ok g s" "callers_ok g L s" "tight_config g" "ylow g L s (sup_raw g r s)"
  shows "ylow g L s (sup_step g r s)"
proof -
  note san = tight_open[OF assms(3)]
  show ?thesis unfolding sup_step_def
    by (rule leave_invisible[OF assms(4,1) sys_ok_sup_raw[OF assms(1) san] assms(2,3) ready_sup[OF assms(2)]])
qed

lemma dom_leave_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "callers_ok g L s" "tight_config g"
    and "ylow g L (dom_raw g p a s) (dom_raw g p a t)"
  shows "ylow g L (dom_step g p a s) (dom_step g p a t)"
  unfolding dom_step_def
  by (rule ready_consistent[OF assms(1,6) sys_ok_dom_raw[OF assms(2)] sys_ok_dom_raw[OF assms(3)] assms(5)
        ready_dom[OF assms(4)] ready_dom[OF callers_ylow[OF assms(4,1)]]])

lemma srv_leave_consistent:
  assumes "ylow g L s t" "sys_ok g s" "sys_ok g t" "callers_ok g L s" "tight_config g"
    and "ylow g L (srv_raw g x a s) (srv_raw g x a t)"
  shows "ylow g L (srv_step g x a s) (srv_step g x a t)"
  unfolding srv_step_def
  by (rule ready_consistent[OF assms(1,6) sys_ok_srv_raw[OF assms(2)] sys_ok_srv_raw[OF assms(3)] assms(5)
        ready_srv[OF assms(4)] ready_srv[OF callers_ylow[OF assms(4,1)]]])

lemma srv_leave_invisible:
  assumes "sys_ok g s" "callers_ok g L s" "tight_config g" "ylow g L s (srv_raw g x a s)"
  shows "ylow g L s (srv_step g x a s)"
  unfolding srv_step_def
  by (rule leave_invisible[OF assms(4,1) sys_ok_srv_raw[OF assms(1)] assms(2,3) ready_srv[OF assms(2)]])

lemma dom_leave_invisible:
  assumes "sys_ok g s" "callers_ok g L s" "tight_config g" "ylow g L s (dom_raw g p a s)"
  shows "ylow g L s (dom_step g p a s)"
  unfolding dom_step_def
  by (rule leave_invisible[OF assms(4,1) sys_ok_dom_raw[OF assms(1)] assms(2,3) ready_dom[OF assms(2)]])

end
