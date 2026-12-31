(*
 * Two runs of the C monitor that need not take the same steps. Each run has a state of the model. Whoever may look at L finds the same in
 * both, as long as the parties that L covers do the same. The others may do anything, in either run and at any time.
 *)

theory Agentic_Joined_Pairs
  imports Agentic_Joined_Learning
begin

section \<open>A run and the state of the model that it leads to\<close>

text \<open>
  \<open>led i kern pool v c k y\<close>: the C monitor and the kernel have reached \<open>c\<close> and \<open>k\<close>, and \<open>y\<close> is the state of the model there. The
  programs are not named, because \<open>y\<close> is the same for all programs that have done the same so far.
\<close>

definition model_at :: "system \<Rightarrow> secrets \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> sys_event list \<Rightarrow> sys" where
  "model_at i v prog es = yrun (config_of i) prog es (see_run (model_of i v))"

definition led :: "system \<Rightarrow> ((pd_id \<Rightarrow> program) \<Rightarrow> 'k c_kernel) \<Rightarrow> nat \<Rightarrow> secrets \<Rightarrow> c_state \<Rightarrow> 'k \<Rightarrow> sys \<Rightarrow> bool" where
  "led i kern pool v c k y \<longleftrightarrow> (\<exists>prog es. reached i kern pool v prog es c k \<and> (\<forall>q. agrees (c_seen c) prog q \<longrightarrow> model_at i v q es = y))"

lemma model_at_event: "model_at i v q (es @ [e]) = ystep (config_of i) q e (model_at i v q es)"
  by (simp add: model_at_def yrun_def)

lemma led_start:
  assumes "boots i v c" "s_grants (shown_of (c_plat c)) = (\<lambda>_ _. None)" "\<And>prog. stands (kern prog) k c"
  shows "led i kern pool v c k (see_run (model_of i v))"
  unfolding led_def using reached_start[OF assms] by (intro exI[of _ "\<lambda>_ _ _ _. DIdle"] exI[of _ "[]"]) (simp add: model_at_def yrun_def)

context
  fixes i :: system and kern :: "(pd_id \<Rightarrow> program) \<Rightarrow> 'k c_kernel" and pool :: nat
  assumes follow: "\<And>prog. stops_follow (kern prog)" "\<And>prog. tools_follow (kern prog)" "\<And>prog. memory_follows (kern prog)"
    "\<And>prog. contents_follow (kern prog)" "\<And>prog. messages_follow (kern prog)" "\<And>prog. programs_follow i (kern prog) prog"
begin

abbreviation "rel_of \<equiv> c_rel (config_of i) (i_names i) (i_mon i) (i_pds i) (i_count i)"
abbreviation "c_does \<equiv> dom_does (config_of i) (i_names i) (i_mon i)"
abbreviation "serves \<equiv> srv_does (config_of i) (i_names i) (i_mon i)"

lemma led_state:
  assumes "led i kern pool v c k y"
  obtains prog es x where "reached i kern pool v prog es c k" "stands (kern prog) k c" "rel_of c x" "see_run x = y"
proof -
  obtain prog es where r: "reached i kern pool v prog es c k" "\<And>q. agrees (c_seen c) prog q \<Longrightarrow> model_at i v q es = y" using assms unfolding led_def by blast
  note s = reached_state[OF follow r(1)]
  have "see_run (rrun prog es (model_of i v)) = y" using r(2)[OF agrees_refl] unfolding s(3) model_at_def .
  then show ?thesis using that r(1) s(1,2) by blast
qed

lemma led_boot:
  assumes "led i kern pool v c k y" "open_sanitisers (config_of i)"
  shows "sys_ok (config_of i) y" "callers_ok (config_of i) L y"
proof -
  obtain prog es where r: "reached i kern pool v prog es c k" and y: "model_at i v prog es = y" using assms(1) agrees_refl unfolding led_def by blast
  obtain a where a: "boots i v a" using reached_run(2)[OF r] unfolding real_run_def by blast
  have b: "\<exists>d z. see_run (model_of i v) = yboot d z" using monitor_implementation.boot_see[OF c_implements[OF a]] by metis
  show "sys_ok (config_of i) y" using b sys_ok_run[OF assms(2) sys_ok_boot] unfolding y[symmetric] model_at_def by metis
  show "callers_ok (config_of i) L y" using b callers_ok_run[OF callers_boot] unfolding y[symmetric] model_at_def by metis
qed

lemma awake_or_no_domain:
  assumes "rel_of c s" shows "\<not> (c_pd (i_names i) (i_mon i) c p \<noteq> None \<and> \<not> c_runs (i_names i) (i_mon i) c p)"
proof (cases "\<exists>pd < pd_cnt (c_mem c) (i_mon i). c_pd_name (i_names i) pd = p")
  case True
  then show ?thesis using c_rel_awake(2)[OF assms] by blast
next
  case False
  then show ?thesis by (auto simp: c_pd_def)
qed

section \<open>One more step\<close>

lemma led_quiet:
  assumes l: "led i kern pool v c k y" and quiet: "\<And>prog. (k, k') \<in> k_quiet (kern prog)" shows "led i kern pool v c k' y"
proof -
  obtain prog es where r: "reached i kern pool v prog es c k" "\<forall>q. agrees (c_seen c) prog q \<longrightarrow> model_at i v q es = y" using l unfolding led_def by blast
  have "reached i kern pool v prog es c k'" by (rule reached_quiet[OF follow r(1) quiet])
  then show ?thesis using r(2) unfolding led_def by blast
qed

lemma led_go:
  assumes l: "led i kern pool v c k y" and a: "a \<noteq> DIdle" "\<And>n R. a = DCopy n R \<Longrightarrow> R = {}"
    and acts: "\<And>prog. c_outside (config_of i) (i_names i) (i_mon i) prog (Go p) c (c_does p a c) \<Longrightarrow> (k, k') \<in> k_acts (kern prog) (Go p, c)"
  shows "led i kern pool v (c_does p a c) k' (dom_step (config_of i) p a y)"
proof -
  obtain prog es where r: "reached i kern pool v prog es c k" and y: "\<And>q. agrees (c_seen c) prog q \<Longrightarrow> model_at i v q es = y" using l unfolding led_def by blast
  note rel = reached_state(2)[OF follow r]
  have now: "see_run (rrun prog es (model_of i v)) = y" using y[OF agrees_refl] unfolding reached_state(3)[OF follow r] model_at_def .
  let ?prog = "then_does prog p (length (c_seen c p)) a"
  have pick: "q p (c_seen c p) l cs = a" if "agrees (c_seen (c_does p a c)) ?prog q" for q l cs
    using that dom_told[OF a(1), of "config_of i" "i_names i" "i_mon i" p c] unfolding agrees_def then_does_def by simp
  have seen: "y_seen (see_run s) p = c_seen c p" if "rel_of c s" for s using c_rel_seen[OF that] by simp
  have out: "c_outside (config_of i) (i_names i) (i_mon i) q (Go p) c (c_does p a c)" if "agrees (c_seen (c_does p a c)) ?prog q" for q
    unfolding c_outside_def using awake_or_no_domain[OF rel, of p] by (auto simp: pick[OF that])
  have "reached i kern pool v ?prog (es @ [Go p]) (c_does p a c) k'"
  proof (rule reached_event[OF follow r then_does_agrees dom_longer])
    show "real_step i (kern q) q (Go p) (c, k) (c_does p a c, k')" if "agrees (c_seen (c_does p a c)) ?prog q" for q
      unfolding real_step_def cstep_def using out[OF that] acts[OF out[OF that]] by (simp add: by_monitor_def)
    show "fits (config_of i) (limits_of i pool) q (Go p) (see_run s)" if "agrees (c_seen (c_does p a c)) ?prog q" "rel_of c s" for q s
      using a(2) seen[OF that(2)] by (simp add: pick[OF that(1)])
  qed (simp add: by_monitor_def)
  moreover have "model_at i v q (es @ [Go p]) = dom_step (config_of i) p a y" if ag: "agrees (c_seen (c_does p a c)) ?prog q" for q
  proof -
    have "agrees (c_seen c) prog q" by (rule agrees_before[OF ag dom_longer then_does_agrees])
    then have s: "model_at i v q es = y" by (rule y)
    show ?thesis unfolding model_at_event s ystep.simps seen[OF rel, unfolded now] pick[OF ag] ..
  qed
  ultimately show ?thesis unfolding led_def by blast
qed

lemma led_serve:
  assumes l: "led i kern pool v c k y"
    and acts: "\<And>prog. c_outside (config_of i) (i_names i) (i_mon i) prog (Serve x (\<lambda>_. a)) c (serves x a c) \<Longrightarrow> (k, k') \<in> k_acts (kern prog) (Serve x (\<lambda>_. a), c)"
  shows "led i kern pool v (serves x a c) k' (srv_step (config_of i) x a y)"
proof -
  obtain prog es where r: "reached i kern pool v prog es c k" and y: "\<And>q. agrees (c_seen c) prog q \<Longrightarrow> model_at i v q es = y" using l unfolding led_def by blast
  have out: "c_outside (config_of i) (i_names i) (i_mon i) q (Serve x (\<lambda>_. a)) c (serves x a c)" for q unfolding c_outside_def by simp
  have "reached i kern pool v prog (es @ [Serve x (\<lambda>_. a)]) (serves x a c) k'"
  proof (rule reached_event[OF follow r agrees_refl srv_longer])
    show "real_step i (kern q) q (Serve x (\<lambda>_. a)) (c, k) (serves x a c, k')" for q
      unfolding real_step_def cstep_def using out acts[OF out] by (simp add: by_monitor_def)
  qed (simp_all add: by_monitor_def)
  moreover have "model_at i v q (es @ [Serve x (\<lambda>_. a)]) = srv_step (config_of i) x a y" if "agrees (c_seen (serves x a c)) prog q" for q
    unfolding model_at_event y[OF agrees_before[OF that srv_longer agrees_refl]] by simp
  ultimately show ?thesis unfolding led_def by blast
qed

lemma led_ask:
  assumes l: "led i kern pool v c k y" and step: "\<And>prog. real_step i (kern prog) prog (Ask q) (c, k) (c', k')" and works: "c_works (Ask q) c c'"
    and fit: "\<And>prog s. rel_of c s \<Longrightarrow> fits (config_of i) (limits_of i pool) prog (Ask q) (see_run s)"
  shows "led i kern pool v c' k' (sup_step (config_of i) q y)" "c_seen c' = c_seen c"
proof -
  obtain prog es where r: "reached i kern pool v prog es c k" and y: "\<And>q. agrees (c_seen c) prog q \<Longrightarrow> model_at i v q es = y" using l unfolding led_def by blast
  have "c_step (i_names i) (i_mon i) (Ask q) c c'" using step unfolding real_step_def cstep_def by (simp add: by_monitor_def)
  then have "told_of c' = told_of c" by (rule step_told)
  then show s: "c_seen c' = c_seen c" by (simp add: told_of_def)
  have "reached i kern pool v prog (es @ [Ask q]) c' k'" by (rule reached_request[OF follow r step works fit])
  moreover have "model_at i v u (es @ [Ask q]) = sup_step (config_of i) q y" if "agrees (c_seen c') prog u" for u
    unfolding model_at_event y[OF that[unfolded s]] by simp
  ultimately show "led i kern pool v c' k' (sup_step (config_of i) q y)" unfolding led_def by blast
qed

section \<open>Two runs that look the same at a label\<close>

text \<open>
  \<open>twins L\<close>: two runs from boot, with any secrets, any programs and any events. Whoever may look at \<open>L\<close> finds the same in the two states of
  the model.
\<close>

definition twins :: "label \<Rightarrow> secrets \<Rightarrow> secrets \<Rightarrow> c_state \<Rightarrow> 'k \<Rightarrow> c_state \<Rightarrow> 'k \<Rightarrow> bool" where
  "twins L v v' c k c' k' \<longleftrightarrow> (\<exists>y y'. led i kern pool v c k y \<and> led i kern pool v' c' k' y' \<and> ylow (config_of i) L y y')"

lemma twins_sym: "twins L v v' c k c' k' \<Longrightarrow> twins L v' v c' k' c k"
  unfolding twins_def using ylow_sym by blast

lemma twins_start:
  assumes "boots i v c" "s_grants (shown_of (c_plat c)) = (\<lambda>_ _. None)" "\<And>prog. stands (kern prog) k c"
    and "boots i v' c'" "s_grants (shown_of (c_plat c')) = (\<lambda>_ _. None)" "\<And>prog. stands (kern prog) k' c'"
    and "ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v'))"
  shows "twins L v v' c k c' k'"
  unfolding twins_def using led_start[where kern=kern and pool=pool, OF assms(1-3)] led_start[where kern=kern and pool=pool, OF assms(4-6)] assms(7) by blast

theorem twins_low:
  assumes "twins L v v' c k c' k'"
  shows "c_low i L c = c_low i L c'" and "c_taint (i_names i) (i_mon i) c p \<subseteq> L \<Longrightarrow> c_caps (i_names i) (i_mon i) c p = c_caps (i_names i) (i_mon i) c' p
    \<and> c_taint (i_names i) (i_mon i) c' p = c_taint (i_names i) (i_mon i) c p"
proof -
  obtain y y' where l: "led i kern pool v c k y" "led i kern pool v' c' k' y'" and low: "ylow (config_of i) L y y'" using assms unfolding twins_def by blast
  obtain x where x: "rel_of c x" "see_run x = y" using led_state[OF l(1)] by metis
  obtain x' where x': "rel_of c' x'" "see_run x' = y'" using led_state[OF l(2)] by metis
  have "yobj_view (config_of i) L y = yobj_view (config_of i) L y'" using low unfolding ylow_def by blast
  moreover have "(if y_taint y p \<subseteq> L then Some (y_taint y p, \<lambda>k. map_option (\<lambda>a. (k_obj a, k_rights a)) (y_caps y p k), y_seen y p) else None) =
      (if y_taint y' p \<subseteq> L then Some (y_taint y' p, \<lambda>k. map_option (\<lambda>a. (k_obj a, k_rights a)) (y_caps y' p k), y_seen y' p) else None)" for p
  proof (cases "y_taint y p \<subseteq> L")
    case True
    show ?thesis unfolding ylow_dom[OF low True] ..
  next
    case False
    then have "\<not> y_taint y' p \<subseteq> L" using ylow_high[OF low] by blast
    then show ?thesis unfolding if_not_P[OF False] by (rule if_not_P[symmetric])
  qed
  ultimately show "c_low i L c = c_low i L c'"
    unfolding c_low_def c_view_see[OF x(1)] c_view_see[OF x'(1)] c_rel_taint[OF x(1)] c_rel_taint[OF x'(1)]
      c_rel_held[OF x(1), abs_def] c_rel_held[OF x'(1), abs_def] c_rel_seen[OF x(1)] c_rel_seen[OF x'(1)] x(2) x'(2) by (simp only:)
  show "c_caps (i_names i) (i_mon i) c p = c_caps (i_names i) (i_mon i) c' p \<and> c_taint (i_names i) (i_mon i) c' p = c_taint (i_names i) (i_mon i) c p"
    if "c_taint (i_names i) (i_mon i) c p \<subseteq> L"
    using ylow_dom(1,2)[OF low, of p] that
    unfolding c_caps_see[OF x(1)] c_caps_see[OF x'(1)] c_rel_taint[OF x(1)] c_rel_taint[OF x'(1)] x(2) x'(2) by simp
qed

lemma twins_quiet: "twins L v v' c k c' k' \<Longrightarrow> (\<And>prog. (k, h) \<in> k_quiet (kern prog)) \<Longrightarrow> twins L v v' c h c' k'"
  unfolding twins_def using led_quiet by blast

context
  assumes tight: "tight_config (config_of i)"
begin

lemma open_san: "open_sanitisers (config_of i)" using tight by (simp add: tight_config_def)

text \<open>A domain above \<open>L\<close> does something in one run. The other run does not have to do anything.\<close>

lemma twins_high:
  assumes t: "twins L v v' c k c' k'" and high: "\<not> c_taint (i_names i) (i_mon i) c p \<subseteq> L" and a: "a \<noteq> DIdle" "\<And>n R. a = DCopy n R \<Longrightarrow> R = {}"
    and san: "\<And>n d h y. a = DCall n d h \<Longrightarrow> c_caps (i_names i) (i_mon i) c p n = Some y \<Longrightarrow> g_kind (config_of i) (k_obj y) \<noteq> Some Sanitiser"
    and acts: "\<And>prog. c_outside (config_of i) (i_names i) (i_mon i) prog (Go p) c (c_does p a c) \<Longrightarrow> (k, h) \<in> k_acts (kern prog) (Go p, c)"
  shows "twins L v v' (c_does p a c) h c' k'"
proof -
  obtain y y' where l: "led i kern pool v c k y" "led i kern pool v' c' k' y'" and low: "ylow (config_of i) L y y'" using t unfolding twins_def by blast
  obtain x where x: "rel_of c x" "see_run x = y" using led_state[OF l(1)] by metis
  note ok = led_boot[OF l(1) open_san]
  have caps: "y_caps y p = c_caps (i_names i) (i_mon i) c p" using c_caps_see[OF x(1), of p] unfolding x(2) by simp
  have none: "release (config_of i) (\<lambda>_ _ _ _. a) (Go p) y = None"
    using san unfolding release_def sys_event.case caps by (auto split: dom_action.splits option.splits)
  have "ylow (config_of i) L y (ystep (config_of i) (\<lambda>_ _ _ _. a) (Go p) y)"
    by (rule high_silent[OF ok tight]) (use high none in \<open>simp_all add: c_rel_taint[OF x(1)] x(2) visible_def\<close>)
  then have "ylow (config_of i) L (dom_step (config_of i) p a y) y'" using low ylow_sym ylow_trans unfolding ystep.simps by blast
  moreover have "led i kern pool v (c_does p a c) h (dom_step (config_of i) p a y)"
    by (rule led_go[OF l(1) a(1)], erule a(2), erule acts)
  ultimately show ?thesis using l(2) unfolding twins_def by blast
qed

text \<open>A domain within \<open>L\<close> does the same in both.\<close>

lemma twins_both:
  assumes t: "twins L v v' c k c' k'" and low: "c_taint (i_names i) (i_mon i) c p \<subseteq> L" and a: "a \<noteq> DIdle" "\<And>n R. a = DCopy n R \<Longrightarrow> R = {}"
    and acts: "\<And>prog. c_outside (config_of i) (i_names i) (i_mon i) prog (Go p) c (c_does p a c) \<Longrightarrow> (k, h) \<in> k_acts (kern prog) (Go p, c)"
      "\<And>prog. c_outside (config_of i) (i_names i) (i_mon i) prog (Go p) c' (c_does p a c') \<Longrightarrow> (k', h') \<in> k_acts (kern prog) (Go p, c')"
  shows "twins L v v' (c_does p a c) h (c_does p a c') h'"
proof -
  obtain y y' where l: "led i kern pool v c k y" "led i kern pool v' c' k' y'" and eq: "ylow (config_of i) L y y'" using t unfolding twins_def by blast
  obtain x where x: "rel_of c x" "see_run x = y" using led_state[OF l(1)] by metis
  note ok = led_boot[OF l(1) open_san] and ok' = led_boot(1)[OF l(2) open_san]
  have p: "y_taint y p \<subseteq> L" using low unfolding c_rel_taint[OF x(1)] x(2) .
  have "ylow (config_of i) L (dom_step (config_of i) p a y) (dom_step (config_of i) p a y')"
    by (rule dom_leave_consistent[OF eq ok(1) ok' ok(2) tight low_consistent[OF eq ok(1) ok' callers_waiting[OF ok(2)] tight p]])
  moreover have "led i kern pool v (c_does p a c) h (dom_step (config_of i) p a y)" "led i kern pool v' (c_does p a c') h' (dom_step (config_of i) p a y')"
    by (rule led_go[OF l(1) a(1)], erule a(2), erule acts(1), rule led_go[OF l(2) a(1)], erule a(2), erule acts(2))
  ultimately show ?thesis unfolding twins_def by blast
qed

lemma twins_serve_high:
  assumes t: "twins L v v' c k c' k'" and high: "\<not> g_label (config_of i) x \<subseteq> L"
    and acts: "\<And>prog. c_outside (config_of i) (i_names i) (i_mon i) prog (Serve x (\<lambda>_. a)) c (serves x a c) \<Longrightarrow> (k, h) \<in> k_acts (kern prog) (Serve x (\<lambda>_. a), c)"
  shows "twins L v v' (serves x a c) h c' k'"
proof -
  obtain y y' where l: "led i kern pool v c k y" "led i kern pool v' c' k' y'" and low: "ylow (config_of i) L y y'" using t unfolding twins_def by blast
  have "ylow (config_of i) L y (ystep (config_of i) (\<lambda>_ _ _ _. DIdle) (Serve x (\<lambda>_. a)) y)" by (rule high_serve[OF led_boot[OF l(1) open_san] tight high])
  then have "ylow (config_of i) L (srv_step (config_of i) x a y) y'" using low ylow_sym ylow_trans unfolding ystep.simps by blast
  then show ?thesis using led_serve[OF l(1) acts] l(2) unfolding twins_def by blast
qed

lemma twins_serve_both:
  assumes t: "twins L v v' c k c' k'"
    and acts: "\<And>prog. c_outside (config_of i) (i_names i) (i_mon i) prog (Serve x (\<lambda>_. a)) c (serves x a c) \<Longrightarrow> (k, h) \<in> k_acts (kern prog) (Serve x (\<lambda>_. a), c)"
      "\<And>prog. c_outside (config_of i) (i_names i) (i_mon i) prog (Serve x (\<lambda>_. a)) c' (serves x a c') \<Longrightarrow> (k', h') \<in> k_acts (kern prog) (Serve x (\<lambda>_. a), c')"
  shows "twins L v v' (serves x a c) h (serves x a c') h'"
proof -
  obtain y y' where l: "led i kern pool v c k y" "led i kern pool v' c' k' y'" and low: "ylow (config_of i) L y y'" using t unfolding twins_def by blast
  note ok = led_boot[OF l(1) open_san] and ok' = led_boot(1)[OF l(2) open_san]
  have "ylow (config_of i) L (ystep (config_of i) (\<lambda>_ _ _ _. DIdle) (Serve x (\<lambda>_. a)) y) (ystep (config_of i) (\<lambda>_ _ _ _. DIdle) (Serve x (\<lambda>_. a)) y')"
    by (rule serve_consistent[OF low ok(1) ok' ok(2) tight])
  then show ?thesis using led_serve[OF l(1) acts(1)] led_serve[OF l(2) acts(2)] unfolding twins_def ystep.simps by blast
qed

lemma twins_ask:
  assumes t: "twins L v v' c k c' k'"
    and one: "\<And>prog. real_step i (kern prog) prog (Ask q) (c, k) (b, h)" "c_works (Ask q) c b" "\<And>prog s. rel_of c s \<Longrightarrow> fits (config_of i) (limits_of i pool) prog (Ask q) (see_run s)"
    and two: "\<And>prog. real_step i (kern prog) prog (Ask q) (c', k') (b', h')" "c_works (Ask q) c' b'" "\<And>prog s. rel_of c' s \<Longrightarrow> fits (config_of i) (limits_of i pool) prog (Ask q) (see_run s)"
  shows "twins L v v' b h b' h'"
proof -
  obtain y y' where l: "led i kern pool v c k y" "led i kern pool v' c' k' y'" and low: "ylow (config_of i) L y y'" using t unfolding twins_def by blast
  note ok = led_boot[OF l(1) open_san] and ok' = led_boot(1)[OF l(2) open_san]
  have "ylow (config_of i) L (sup_step (config_of i) q y) (sup_step (config_of i) q y')"
    by (rule sup_leave_consistent[OF low ok(1) ok' ok(2) tight sup_consistent[OF low ok(1) ok' callers_waiting[OF ok(2)] tight]])
  then show ?thesis using led_ask(1)[OF l(1) one] led_ask(1)[OF l(2) two] unfolding twins_def by blast
qed

end

end

end
