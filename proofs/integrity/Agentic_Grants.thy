(*
 * What seL4 does when the monitor gives, narrows or takes back a grant.
 *
 * THM-17 assumes what the functions of the platform that change a grant do (plat_install,
 * plat_revoke, plat_narrow and plat_cut_off in proofs/refinement/Agentic_C_Plat.thy), also when a
 * kernel call fails. This theory proves that of seL4's abstract specification, for the lists of
 * calls in Agentic_Kernel_Calls.thy. For issue 119.
 *)

theory Agentic_Grants
  imports Agentic_Suspend
begin

section \<open>What one request does to the slots\<close>

text \<open>
  A view of the slots has three parts: the capability in each slot, what each was derived from
  (\<open>links\<close>), and which objects are threads. \<open>inserted\<close> is the view after a copy or a mint, and
  \<open>cleared\<close> the view after a deletion.
\<close>

definition inserted :: "cap \<Rightarrow> cslot_ptr \<Rightarrow> cslot_ptr \<Rightarrow> slots_view \<Rightarrow> slots_view" where
  "inserted c src dest = (\<lambda>(caps, m, T). (caps(dest \<mapsto> c),
     m(dest := (if should_be_parent_of (the (caps src)) (snd (m src)) c (is_cap_revocable c (the (caps src)))
                then Some src else fst (m src), is_cap_revocable c (the (caps src)))), T))"

definition cleared :: "cslot_ptr \<Rightarrow> slots_view \<Rightarrow> slots_view" where
  "cleared slot = (\<lambda>(caps, m, T). (caps(slot \<mapsto> NullCap), emptied slot m, T))"

lemma insert_view:
  assumes old: "\<not> is_untyped_cap old"
  shows "\<lbrace>\<lambda>s. view s = v \<and> caps_of_state s src = Some old\<rbrace> cap_insert c src dest
     \<lbrace>\<lambda>_ s. fst v dest = Some NullCap \<and> view s = inserted c src dest v\<rbrace>"
proof -
  obtain caps m T where v: "v = (caps, m, T)" by (cases v)
  let ?o = "is_cap_revocable c old"
  let ?p = "if should_be_parent_of old (snd (m src)) c ?o then Some src else fst (m src)"
  let ?ok = "caps dest = Some NullCap \<and> caps src = Some old"
  let ?v = "(caps(dest \<mapsto> c), m, T)"
  have cdt: "\<lbrace>\<lambda>s. view s = ?v \<and> ?ok\<rbrace> update_cdt (\<lambda>f. f(dest := if should_be_parent_of old (snd (m src)) c ?o then Some src else f src))
      \<lbrace>\<lambda>_ s. (\<exists>b. view s = (caps(dest \<mapsto> c), m(dest := (?p, b)), T)) \<and> ?ok\<rbrace>"
    unfolding update_cdt_def
    apply (wp set_cdt_view[where Q="\<lambda>v'. (\<exists>b. v' = (caps(dest \<mapsto> c), m(dest := (?p, b)), T)) \<and> ?ok"])
    apply (clarsimp simp: view_def simp del: fun_upd_apply split del: if_split)
    apply (rule_tac x="is_original_cap s dest" in exI)
    apply (auto simp: links_def fun_eq_iff)
    done
  have original: "\<lbrace>\<lambda>s. (\<exists>b. view s = (caps(dest \<mapsto> c), m(dest := (?p, b)), T)) \<and> ?ok\<rbrace> set_original dest ?o
      \<lbrace>\<lambda>_ s. fst v dest = Some NullCap \<and> view s = inserted c src dest v\<rbrace>"
    apply (rule hoare_weaken_pre[OF set_original_view[where Q="\<lambda>v'. fst v dest = Some NullCap \<and> v' = inserted c src dest v"]])
    apply (clarsimp simp: view_def v inserted_def simp del: fun_upd_apply)
    apply (auto simp: links_def fun_eq_iff)
     apply (erule_tac x=a in allE, erule_tac x=a in allE, erule_tac x=ba in allE, erule_tac x=ba in allE, simp)+
    done
  show ?thesis
    unfolding cap_insert_def fun_app_def return_bind
    apply (rule bind_wp_fwd[where Q'="\<lambda>r s. view s = v \<and> r = old \<and> caps src = Some old"])
     apply (wp get_cap_wp, clarsimp simp: cte_wp_at_caps_of_state v view_def)
    apply (rename_tac r, case_tac "r \<noteq> old", simp, simp only: not_not simp_thms)
    apply (rule bind_wp_fwd[where Q'="\<lambda>r s. view s = v \<and> caps src = Some old \<and> caps dest = Some r"])
     apply (wp get_cap_wp, clarsimp simp: cte_wp_at_caps_of_state v view_def)
    apply ((simp only: K_bind_def)?, rule bind_wp_fwd[where Q'="\<lambda>_ s. view s = v \<and> ?ok"])
     apply (wpsimp)[1]
    apply ((simp only: K_bind_def)?, rule bind_wp_fwd[where Q'="\<lambda>_ s. view s = v \<and> ?ok"])
     apply (wpsimp simp: set_untyped_cap_as_full_def old)[1]
    apply ((simp only: K_bind_def)?, rule bind_wp_fwd[where Q'="\<lambda>_ s. view s = ?v \<and> ?ok"])
     apply (rule hoare_weaken_pre, rule set_cap_view[where Q="\<lambda>v'. v' = ?v \<and> ?ok"], clarsimp simp: v view_def)
    apply ((simp only: K_bind_def)?, rule bind_wp_fwd[where Q'="\<lambda>r s. view s = ?v \<and> ?ok \<and> r src = snd (m src)"])
     apply (wp, clarsimp simp: view_def links_def)
    apply (rename_tac r, case_tac "r src \<noteq> snd (m src)", simp, simp only: not_not simp_thms)
    apply ((simp only: K_bind_def)?, rule bind_wp_fwd[where Q'="\<lambda>_ s. view s = ?v \<and> ?ok"])
     apply (wpsimp)[1]
    apply ((simp only: K_bind_def)?, rule bind_wp_fwd[where Q'="\<lambda>_ s. view s = ?v \<and> ?ok"])
     apply (wpsimp)[1]
    apply ((simp only: K_bind_def)?, rule bind_wp_fwd, rule cdt)
    apply ((simp only: K_bind_def)?, rule bind_wp_fwd, rule extended_view[where Q="\<lambda>v'. (\<exists>b. v' = (caps(dest \<mapsto> c), m(dest := (?p, b)), T)) \<and> ?ok"])
    apply ((simp only: K_bind_def)?, rule original)
    done
qed

text \<open>
  While the kernel works on a request, the thread that made it is in the state \<open>Restart\<close>, and
  nothing changes its registers. So if the kernel stops halfway, the thread makes the same call
  again.
\<close>

definition asking :: "obj_ref \<Rightarrow> (register \<Rightarrow> machine_word) option \<Rightarrow> det_state \<Rightarrow> bool" where
  "asking t rg s \<longleftrightarrow> st_tcb_at ((=) Structures_A.Restart) t s \<and> registers_in t s = rg"

lemma asking_lift:
  assumes "f \<lbrace>st_tcb_at ((=) Structures_A.Restart) t\<rbrace>" "\<And>P. f \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  shows "f \<lbrace>asking t rg\<rbrace>"
  unfolding asking_def by (rule hoare_vcg_conj_lift[OF assms])

lemma set_object_ref_registers: "set_simple_ko C p (e :: 'k) \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
proof -
  have same: "registers_in t (s\<lparr>kheap := (kheap s)(p \<mapsto> k)\<rparr>) = registers_in t s"
    if "ko_at ko p s" "a_type k = a_type ko" "a_type ko = AEndpoint \<or> a_type ko = ANTFN" for s k ko
    using that by (auto simp: registers_in_def get_tcb_def obj_at_def a_type_def split: kernel_object.splits if_splits option.splits)
  show ?thesis
    unfolding set_simple_ko_def by (wpsimp wp: set_object_wp_strong get_object_wp) (auto simp: same obj_at_def)
qed

lemma bound_registers: "set_bound_notification r x \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding set_bound_notification_def by (wpsimp wp: set_object_registers) (simp add: registers_in_def)

lemma insert_ext_registers: "cap_insert_ext a b c d e \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding cap_insert_ext_def update_cdt_list_def set_cdt_list_def by (wpsimp simp: kept_registers)

lemma sched_registers:
  "tcb_sched_action a r \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>" "reschedule_required \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding tcb_sched_action_def reschedule_required_def set_scheduler_action_def set_tcb_queue_def
  by (wpsimp wp: hoare_drop_imps thread_get_wp' simp: kept_registers get_tcb_queue_def)+

lemma cancel_all_registers:
  "cancel_all_ipc ep \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>" "cancel_all_signals n \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  "unbind_maybe_notification n \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding cancel_all_ipc_def cancel_all_signals_def unbind_maybe_notification_def get_ep_queue_def
  by (wpsimp wp: mapM_x_wp' set_thread_state_registers sched_registers set_object_ref_registers bound_registers
        get_simple_ko_wp hoare_drop_imps)+

lemma empty_registers: "empty_slot slot NullCap \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
  unfolding empty_slot_def post_cap_deletion_def set_cdt_def set_original_def
  by (wpsimp wp: set_cap_registers extended_registers empty_slot_ext_registers get_cap_wp simp: kept_registers)

lemma cancel_all_asking:
  "cancel_all_ipc ep \<lbrace>asking t rg\<rbrace>" "cancel_all_signals n \<lbrace>asking t rg\<rbrace>" "unbind_maybe_notification n \<lbrace>asking t rg\<rbrace>"
proof -
  show "cancel_all_ipc ep \<lbrace>asking t rg\<rbrace>"
    by (rule asking_lift[OF _ cancel_all_registers(1)])
       (wpsimp simp: cancel_all_ipc_def get_ep_queue_def wp: mapM_x_wp' sts_st_tcb_at_cases get_simple_ko_wp)
  show "cancel_all_signals n \<lbrace>asking t rg\<rbrace>"
    by (rule asking_lift[OF _ cancel_all_registers(2)])
       (wpsimp simp: cancel_all_signals_def wp: mapM_x_wp' sts_st_tcb_at_cases get_simple_ko_wp)
  show "unbind_maybe_notification n \<lbrace>asking t rg\<rbrace>"
    by (rule asking_lift[OF _ cancel_all_registers(3)]) wp
qed

lemma empty_asking: "empty_slot slot NullCap \<lbrace>asking t rg\<rbrace>"
  by (rule asking_lift[OF _ empty_registers]) wp

lemma insert_asking: "cap_insert c src dest \<lbrace>asking t rg\<rbrace>"
proof (rule asking_lift)
  show "cap_insert c src dest \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>" for P
    unfolding cap_insert_def set_untyped_cap_as_full_def update_cdt_def set_cdt_def set_original_def
    by (wpsimp wp: set_cap_registers extended_registers insert_ext_registers get_cap_wp simp: kept_registers)
qed wp

lemma preemption_asking: "preemption_point \<lbrace>asking t rg\<rbrace>"
  unfolding asking_def by (wp preemption_point_inv' | simp add: kept_registers)+

text \<open>Deleting a capability to an endpoint or a notification is never interrupted.\<close>

lemma channel_slot_finalised_keeping:
  assumes "\<And>cap final. channel_cap cap \<Longrightarrow> \<lbrace>I\<rbrace> finalise_cap cap final \<lbrace>\<lambda>rv s. rv = (NullCap, NullCap) \<and> I s\<rbrace>"
  shows "\<lbrace>\<lambda>s. I s \<and> cte_wp_at channel_cap slot s\<rbrace> rec_del (FinaliseSlotCall slot exposed)
   \<lbrace>\<lambda>rv s. rv = (True, NullCap) \<and> I s\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
  apply (subst rec_del.simps[abs_def])
  apply (rule bindE_wp_fwd[where Q'="\<lambda>cap s. channel_cap cap \<and> I s"])
   apply (wp without_preemption_wp get_cap_wp)
   apply (clarsimp simp: cte_wp_at_caps_of_state)
  apply (rename_tac cap)
  apply (case_tac "\<not> channel_cap cap", simp)
  apply (case_tac "cap = NullCap")
   apply (simp, wp, simp)
  apply (simp split del: if_split)
  apply (rule bindE_wp_fwd[where Q'="\<lambda>_ s. I s"])
   apply (wp without_preemption_wp)
  apply (rule bindE_wp_fwd[where Q'="\<lambda>rv s. rv = (NullCap, NullCap) \<and> I s"])
   apply (simp only: liftE_validE)
   apply (rule assms, assumption)
  apply (case_tac "rv \<noteq> (NullCap, NullCap)", simp)
  apply (simp add: cap_removeable_def)
  apply (wp, simp)
  done

lemma finalise_asking:
  assumes "channel_cap cap"
  shows "\<lbrace>\<lambda>s. asking t rg s \<and> Q (view s)\<rbrace> finalise_cap cap final \<lbrace>\<lambda>rv s. rv = (NullCap, NullCap) \<and> asking t rg s \<and> Q (view s)\<rbrace>"
  using assms by (cases cap; cases final; simp add: liftM_def; wpsimp wp: cancel_all_asking)

lemma delete_view:
  "\<lbrace>\<lambda>s. asking t rg s \<and> Q (view s) \<and> Q (cleared slot (view s)) \<and> cte_wp_at channel_cap slot s\<rbrace>
   cap_delete slot \<lbrace>\<lambda>_ s. asking t rg s \<and> Q (view s) \<and> caps_of_state s slot = Some NullCap\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof -
  let ?Q = "\<lambda>v. Q v \<and> Q (cleared slot v)"
  have empty: "\<lbrace>\<lambda>s. asking t rg s \<and> ?Q (view s)\<rbrace> empty_slot slot NullCap
      \<lbrace>\<lambda>_ s. asking t rg s \<and> Q (view s) \<and> caps_of_state s slot = Some NullCap\<rbrace>"
  proof (rule validI, elim conjE)
    fix s r s' assume s: "asking t rg s" "Q (view s)" "Q (cleared slot (view s))" and step: "(r, s') \<in> fst (empty_slot slot NullCap s)"
    have "Q (view s')" by (rule use_valid[OF step empty_slot_view]) (use s in \<open>simp add: cleared_def view_def\<close>)
    moreover have "cte_wp_at (\<lambda>c. c = NullCap) slot s'" by (rule use_valid[OF step empty_slot_deletes]) simp
    ultimately show "asking t rg s' \<and> Q (view s') \<and> caps_of_state s' slot = Some NullCap"
      using use_valid[OF step empty_asking s(1)] by (simp add: cte_wp_at_caps_of_state)
  qed
  show ?thesis
    unfolding cap_delete_def
    apply (subst rec_del.simps[abs_def])
    apply (rule bindE_wp_fwd[where Q'="\<lambda>_ s. asking t rg s \<and> Q (view s) \<and> caps_of_state s slot = Some NullCap"])
     apply (rule bindE_wp_fwd)
      apply (rule hoare_weaken_preE, rule channel_slot_finalised_keeping[where I="\<lambda>s. asking t rg s \<and> ?Q (view s)"])
       apply (rule finalise_asking[where Q="?Q"], assumption)
      apply simp
     apply (case_tac "rv \<noteq> (True, NullCap)", simp)
     apply simp
     apply (rule bindE_wp_fwd[where Q'="\<lambda>_ s. asking t rg s \<and> Q (view s) \<and> caps_of_state s slot = Some NullCap"])
      apply (simp add: liftE_validE, rule empty)
     apply (simp add: validE_def valid_def returnOk_def return_def)
    apply (simp add: validE_def valid_def returnOk_def return_def)
    done
qed

section \<open>Revoking a slot\<close>

text \<open>
  \<open>revoked slot v v'\<close> relates the views before and after a revocation of \<open>slot\<close>, which may have
  stopped halfway. Each descendant is gone, or is as before. No other slot has changed.
\<close>

definition revoked :: "cslot_ptr \<Rightarrow> slots_view \<Rightarrow> slots_view \<Rightarrow> bool" where
  "revoked slot = (\<lambda>(caps, m, T) (caps', m', T'). T' = T
     \<and> (\<forall>p. p \<notin> descendants_of slot (parents m) \<longrightarrow> caps' p = caps p \<and> m' p = m p)
     \<and> (\<forall>p \<in> descendants_of slot (parents m). caps' p = Some NullCap
          \<or> caps' p = caps p \<and> p \<in> descendants_of slot (parents m')
            \<and> (parents m p = Some slot \<longrightarrow> m' p = m p))
     \<and> descendants_of slot (parents m') \<subseteq> descendants_of slot (parents m)
     \<and> (\<forall>N S. apart N S (parents m) \<longrightarrow> apart N S (parents m')))"

lemma revoked_refl: "revoked slot v v"
  by (cases v) (simp add: revoked_def)

lemma parents_emptied:
  "parents (emptied q m) c = (if c = q then None else if parents m c = Some q then parents m q else parents m c)"
  by (simp add: emptied_def parents_def)

lemma fewer_descendants: "descendants_of slot (parents (emptied q m)) \<subseteq> descendants_of slot (parents m)"
proof -
  have "(p, c) \<in> (cdt_parent_rel (parents m))\<^sup>+" if "(p, c) \<in> cdt_parent_rel (parents (emptied q m))" for p c
  proof (cases "parents m c = Some q")
    case True
    then have "parents m q = Some p" using that by (auto simp: parent_step parents_emptied split: if_splits)
    then show ?thesis using True by (meson parent_step trancl.simps)
  next
    case False
    then show ?thesis using that by (auto simp: parent_step parents_emptied split: if_splits)
  qed
  then have "(cdt_parent_rel (parents (emptied q m)))\<^sup>+ \<subseteq> ((cdt_parent_rel (parents m))\<^sup>+)\<^sup>+"
    by (intro trancl_mono_subset) auto
  then show ?thesis unfolding descendants_of_def by auto
qed

lemma other_descendants:
  assumes "p \<in> descendants_of slot (parents m)" "p \<noteq> q" "q \<noteq> slot"
  shows "p \<in> descendants_of slot (parents (emptied q m))"
proof -
  let ?up = "\<lambda>z. z = slot \<or> z \<in> descendants_of slot (parents (emptied q m))"
  have up: "z \<in> descendants_of slot (parents (emptied q m))" if "parents (emptied q m) z = Some r" "?up r" for z r
    using that unfolding descendants_of_def by (auto simp: parent_step intro: trancl.intros)
  from assms(1) have "(slot, p) \<in> (cdt_parent_rel (parents m))\<^sup>+" unfolding descendants_of_def by simp
  then have "(p \<noteq> q \<longrightarrow> p \<in> descendants_of slot (parents (emptied q m))) \<and> (p = q \<longrightarrow> (\<exists>r. parents m q = Some r \<and> r \<noteq> q \<and> ?up r))"
  proof (induct rule: trancl_induct)
    case (base p)
    then have p: "parents m p = Some slot" by (simp add: parent_step)
    then have "p \<noteq> q \<Longrightarrow> parents (emptied q m) p = Some slot" using assms(3) by (simp add: parents_emptied)
    then show ?case using up p assms(3) by blast
  next
    case (step r p)
    then have p: "parents m p = Some r" by (simp add: parent_step)
    show ?case
    proof (cases "r = q")
      case False
      then have "?up r" using step(3) by blast
      moreover have "p \<noteq> q \<Longrightarrow> parents (emptied q m) p = Some r" using p False by (simp add: parents_emptied)
      ultimately show ?thesis using up p False by blast
    next
      case True
      then obtain r' where r': "parents m q = Some r'" "r' \<noteq> q" "?up r'" using step(3) by blast
      then have "p \<noteq> q" using p True by auto
      then have "parents (emptied q m) p = Some r'" using p True r'(1) by (simp add: parents_emptied)
      then show ?thesis using up r'(3) \<open>p \<noteq> q\<close> by blast
    qed
  qed
  then show ?thesis using assms(2) by blast
qed

lemma revoked_cleared:
  assumes r: "revoked slot v (caps, m, T)" and p: "p \<in> descendants_of slot (parents m)" "p \<noteq> slot"
  shows "revoked slot v (cleared p (caps, m, T))"
proof -
  obtain caps0 m0 T0 where v: "v = (caps0, m0, T0)" by (cases v)
  let ?D = "descendants_of slot (parents m0)"
  note k = r[unfolded revoked_def v prod.case]
  have inD: "p \<in> ?D" using k p(1) by blast
  have same: "emptied p m q = m0 q" if q: "q \<notin> ?D" for q
  proof -
    have "q \<notin> descendants_of slot (parents m)" using k q by blast
    then have "parents m q \<noteq> Some p"
      using p(1) unfolding descendants_of_def by (auto simp: parent_step dest: trancl.trancl_into_trancl)
    moreover have "q \<noteq> p" using q inD by blast
    moreover have "m q = m0 q" using k q by blast
    ultimately show ?thesis by (simp add: emptied_def parents_def)
  qed
  have "apart N S (parents (emptied p m))" if "apart N S (parents m0)" for N S
    using k that apart_empty by blast
  moreover have "(caps(p \<mapsto> NullCap)) q = Some NullCap
      \<or> (caps(p \<mapsto> NullCap)) q = caps0 q \<and> q \<in> descendants_of slot (parents (emptied p m))
        \<and> (parents m0 q = Some slot \<longrightarrow> emptied p m q = m0 q)" if q: "q \<in> ?D" for q
  proof (cases "q = p \<or> caps q = Some NullCap")
    case False
    then have o: "caps q = caps0 q" "q \<in> descendants_of slot (parents m)" "parents m0 q = Some slot \<longrightarrow> m q = m0 q"
      using k q by blast+
    then have "parents m0 q = Some slot \<Longrightarrow> emptied p m q = m0 q"
      using p(2) False by (auto simp: emptied_def parents_def prod_eq_iff)
    then show ?thesis using o(1,2) False other_descendants[OF o(2) _ p(2)] by auto
  qed auto
  moreover have "descendants_of slot (parents (emptied p m)) \<subseteq> ?D" using k fewer_descendants by blast
  ultimately show ?thesis using k same inD unfolding revoked_def v cleared_def prod.case by auto
qed

lemma revoke_view:
  "\<lbrace>\<lambda>s. pas_refined (limits aag U C V u) s \<and> einvs s \<and> simple_sched_action s \<and> cte_wp_at channel_cap slot s
     \<and> asking t rg s \<and> view s = v\<rbrace>
   cap_revoke slot
   \<lbrace>\<lambda>_ s. asking t rg s \<and> revoked slot v (view s) \<and> descendants_of slot (cdt s) = {}\<rbrace>,
   \<lbrace>\<lambda>_ s. asking t rg s \<and> revoked slot v (view s)\<rbrace>"
proof -
  let ?mine = "\<lambda>s. asking t rg s \<and> revoked slot v (view s)"
  let ?ok = "\<lambda>s. revoking (limits aag U C V u) \<top> slot s \<and> ?mine s"
  have child: "cte_wp_at channel_cap p s \<and> p \<noteq> slot \<and> revoked slot v (cleared p (view s))"
    if ok: "?ok s" and p: "p \<in> descendants_of slot (cdt s)" for p s
  proof (intro conjI)
    show "cte_wp_at channel_cap p s"
      using that descendant_channel[of s slot _ p] by (auto simp: revoking_def cte_wp_at_caps_of_state)
    have "no_mloop (cdt s)" using ok by (auto simp: revoking_def valid_mdb_def dest!: invs_mdb)
    then show n: "p \<noteq> slot" using p unfolding no_mloop_def descendants_of_def by (cases slot) auto
    show "revoked slot v (cleared p (view s))"
      using revoked_cleared[of slot v "caps_of_state s" "links s" "\<lambda>p. tcb_at p s" p] ok p n by (simp add: view_def)
  qed
  have delete: "\<lbrace>\<lambda>s. ?ok s \<and> cte_wp_at channel_cap p s \<and> revoked slot v (cleared p (view s))\<rbrace> cap_delete p \<lbrace>\<lambda>_. ?ok\<rbrace>" for p
  proof (rule hoare_weaken_pre[OF hoare_vcg_conj_lift[OF delete_goes_on]])
    show "\<lbrace>\<lambda>s. ?mine s \<and> revoked slot v (cleared p (view s)) \<and> cte_wp_at channel_cap p s\<rbrace> cap_delete p \<lbrace>\<lambda>_. ?mine\<rbrace>"
      by (rule validE_valid, rule hoare_weaken_preE, rule hoare_strengthen_postE, rule delete_view[where Q="revoked slot v"]) auto
  qed auto
  have preempt: "\<lbrace>?ok\<rbrace> preemption_point \<lbrace>\<lambda>_. ?ok\<rbrace>"
    by (rule hoare_vcg_conj_lift[OF preemption_goes_on hoare_vcg_conj_lift[OF preemption_asking]])
       (wp preemption_point_inv' | simp)+
  have none: "descendants_of slot (cdt s) = {}" if "?ok s" "caps_of_state s slot = Some NullCap" for s
  proof (rule ccontr)
    assume "descendants_of slot (cdt s) \<noteq> {}"
    then obtain p where "(slot, p) \<in> (cdt_parent_rel (cdt s))\<^sup>+" unfolding descendants_of_def by auto
    then obtain q where q: "cdt s q = Some slot" by (auto dest!: tranclD simp: parent_step)
    have "valid_mdb s" using that(1) by (auto simp: revoking_def dest!: invs_mdb)
    then have "mdb_cte_at (swp (cte_wp_at ((\<noteq>) NullCap)) s) (cdt s)" by (simp add: valid_mdb_def)
    from mdb_cte_atD[OF q this] have "cte_wp_at ((\<noteq>) NullCap) slot s" by (simp add: swp_def)
    then show False using that(2) by (simp add: cte_wp_at_caps_of_state)
  qed
  have "s \<turnstile> \<lbrace>?ok\<rbrace> cap_revoke slot' \<lbrace>\<lambda>_ s. ?ok s \<and> descendants_of slot (cdt s) = {}\<rbrace>, \<lbrace>\<lambda>_. ?ok\<rbrace>" if "slot' = slot" for s slot'
    using that
  proof (induct rule: cap_revoke.induct[where ?a0.0=slot' and ?a1.0=s])
    case (1 slot'' s)
    show ?case
      apply (subst cap_revoke.simps)
      apply (rule hoare_pre_spec_validE)
       apply (wp "1.hyps"[OF _ _ _ _ _ _ _ _ _ "1.prems"])
              apply (wp preempt)[1]
             apply (wp select_ext_weak_wp delete get_cap_wp hoare_vcg_const_imp_lift | simp split del: if_split)+
      apply (clarsimp simp: "1.prems" cte_wp_at_caps_of_state)
      apply (rename_tac cap)
      apply (rule conjI)
       apply (intro impI ballI allI)
       apply (frule child[rotated], blast)
       apply (clarsimp simp: cte_wp_at_caps_of_state)
      apply (intro impI)
      apply (rule none)
       apply blast
      apply simp
      done
  qed
  from use_spec(2)[OF this[OF refl]] show ?thesis
    by (rule hoare_weaken_preE[OF hoare_strengthen_postE]) (auto simp: revoking_def revoked_refl)
qed

section \<open>The answer, or an interrupted call\<close>

lemma one_answer: "answered t w s \<Longrightarrow> answered t w' s \<Longrightarrow> w = w'"
  by (auto simp: answered_def)

text \<open>An error has a number from 1 to 10, so the answer to a refused call is never zero.\<close>

lemma refusal_word: "message_info_to_data (MI n 0 0 (fst (msg_from_syscall_error e))) \<noteq> 0"
  by (cases e) (simp_all add: or_eq_0_iff)

lemma refusal_answers: "\<lbrace>\<top>\<rbrace> reply_from_kernel t (msg_from_syscall_error e) \<lbrace>\<lambda>_ s. \<not> answered t 0 s\<rbrace>"
proof -
  obtain l m where e: "msg_from_syscall_error e = (l, m)" by (cases "msg_from_syscall_error e")
  have "\<lbrace>\<top>\<rbrace> set_message_info t (MI n 0 0 l) \<lbrace>\<lambda>_ s. \<not> answered t 0 s\<rbrace>" for n
    by (rule hoare_strengthen_post[OF set_info_answers]) (use refusal_word[of n e] e one_answer in fastforce)
  then show ?thesis
    unfolding reply_from_kernel_def e
    apply (simp add: split_def)
    apply (rule bind_wp_fwd[where Q'="\<top>\<top>"], wp)
    apply (rule bind_wp_fwd[where Q'="\<top>\<top>"], wp)
    apply (rule bind_wp_fwd[where Q'="\<top>\<top>"], wp)
    apply assumption
    done
qed

lemma reply_view: "reply_from_kernel t x \<lbrace>\<lambda>s. Q (view s)\<rbrace>"
  unfolding reply_from_kernel_def by (wpsimp simp: split_def)

text \<open>An interrupt may wake a thread that waits for a notification. The thread that asks does not wait.\<close>

lemma cancel_registers: "cancel_ipc r \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>"
proof -
  have finalise: "fast_finalise cap final \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>" for cap final
    by (cases cap; wpsimp wp: cancel_all_registers)
  have delete: "cap_delete_one slot \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>" for slot
    unfolding cap_delete_one_def is_final_cap_def by (wpsimp wp: empty_registers finalise hoare_drop_imps)
  show ?thesis
    unfolding cancel_ipc_def blocked_cancel_ipc_def cancel_signal_def reply_cancel_ipc_def get_blocking_object_def get_ep_queue_def
    by (wpsimp wp: set_thread_state_registers set_object_ref_registers thread_set_registers delete hoare_drop_imps)
qed

lemma asking_not_waiting:
  assumes "asking t rg s" "invs s" "ko_at (kernel_object.Notification n) np s" "ntfn_obj n = WaitingNtfn q"
  shows "t \<notin> set q"
proof -
  have objs: "valid_objs s" "sym_refs (state_refs_of s)" using assms(2) by (auto simp: invs_def valid_state_def valid_pspace_def)
  have "\<not> st_tcb_at (\<lambda>y. y \<noteq> Structures_A.Restart) t s" using assms(1) by (auto simp: asking_def st_tcb_at_def obj_at_def)
  then show ?thesis using ntfn_queued_st_tcb_at[OF assms(3) _ objs, where P="\<lambda>y. y \<noteq> Structures_A.Restart"] assms(4) by auto
qed

lemma wake_asking:
  assumes "r \<noteq> t"
  shows "set_thread_state r x \<lbrace>asking t rg\<rbrace>" "as_user r f \<lbrace>asking t rg\<rbrace>" "possible_switch_to r \<lbrace>asking t rg\<rbrace>"
proof -
  show "set_thread_state r x \<lbrace>asking t rg\<rbrace>"
    by (rule asking_lift[OF _ set_thread_state_registers]) (wpsimp wp: sts_st_tcb_at_cases simp: assms)
  show "as_user r f \<lbrace>asking t rg\<rbrace>"
    by (rule asking_lift[OF _ as_user_registers]) (use assms in \<open>wpsimp+\<close>)
  show "possible_switch_to r \<lbrace>asking t rg\<rbrace>" by (rule asking_lift[OF _ schedule_registers(1)]) wp
qed

lemma signal_asking: "\<lbrace>\<lambda>s. asking t rg s \<and> invs s\<rbrace> send_signal n b \<lbrace>\<lambda>_. asking t rg\<rbrace>"
proof -
  have set: "set_simple_ko C p (e :: 'k) \<lbrace>asking t rg\<rbrace>" for C p e
    by (rule asking_lift[OF _ set_object_ref_registers]) wp
  have cancel: "\<lbrace>\<lambda>s. asking t rg s \<and> invs s \<and> tcb_at r s\<rbrace> cancel_ipc r \<lbrace>\<lambda>_. asking t rg\<rbrace>" if "r \<noteq> t" for r
  proof -
    have "\<lbrace>\<lambda>s. states s t = Some Structures_A.Restart \<and> invs s \<and> tcb_at r s\<rbrace> cancel_ipc r \<lbrace>\<lambda>_ s. states s t = Some Structures_A.Restart\<rbrace>"
      by (rule hoare_weaken_pre, rule cancel_states[where P="\<lambda>f. f t = Some Structures_A.Restart"]) (use that in simp)
    from hoare_vcg_conj_lift[OF this cancel_registers[where t=t and P="\<lambda>x. x = rg"]] show ?thesis
      by (rule hoare_strengthen_post[OF hoare_weaken_pre]) (auto simp: asking_def states_st)
  qed
  show ?thesis
    unfolding send_signal_def
    apply (rule bind_wp[OF _ get_simple_ko_sp])
    apply (rename_tac e, case_tac "ntfn_obj e"; simp)
      apply (case_tac "ntfn_bound_tcb e"; simp)
       apply (wpsimp wp: set)
      apply (rename_tac r)
      apply (rule bind_wp[OF _ gts_sp])
      apply (rename_tac y, case_tac "receive_blocked y"; simp)
       apply (rule_tac S="r \<noteq> t" in hoare_gen_asm_spec)
        apply (auto simp: asking_def st_tcb_at_def obj_at_def receive_blocked_def)[1]
       apply (wpsimp wp: wake_asking cancel)
       apply (auto simp: st_tcb_at_def obj_at_def is_tcb)[1]
      apply (wpsimp wp: set)
     apply (rename_tac q, rule_tac S="t \<notin> set q" in hoare_gen_asm_spec, fastforce dest: asking_not_waiting)
     apply (simp add: update_waiting_ntfn_def)
     apply (rule bind_wp[OF _ assert_sp])
     apply (rule_tac S="hd q \<noteq> t" in hoare_gen_asm_spec, fastforce)
     apply (wpsimp wp: wake_asking set)
    apply (wpsimp wp: set)
    done
qed

lemma tick_asking: "timer_tick \<lbrace>asking t rg\<rbrace>"
proof (rule asking_lift)
  show "timer_tick \<lbrace>st_tcb_at ((=) Structures_A.Restart) t\<rbrace>"
    unfolding timer_tick_def thread_set_time_slice_def dec_domain_time_def
    by (wpsimp wp: thread_set_no_change_tcb_state thread_get_wp' gts_wp split_del: if_split)
  show "timer_tick \<lbrace>\<lambda>s. P (registers_in t s)\<rbrace>" for P
    unfolding timer_tick_def thread_set_time_slice_def dec_domain_time_def
    by (wpsimp wp: thread_set_registers sched_registers hoare_drop_imps gts_wp thread_get_wp' simp: kept_registers split_del: if_split)
qed

lemma interrupt_asking:
  "\<lbrace>\<lambda>s. asking t rg s \<and> invs s \<and> no_vcpu_active (arch_state s)\<rbrace> maybe_handle_interrupt \<lbrace>\<lambda>_. asking t rg\<rbrace>"
proof -
  let ?P = "\<lambda>s. asking t rg s \<and> invs s \<and> no_vcpu_active (arch_state s)"
  have machine: "do_machine_op f \<lbrace>asking t rg\<rbrace>" for f by (rule asking_lift[OF _ memory_registers]) wp
  have "\<lbrace>?P\<rbrace> handle_interrupt irq \<lbrace>\<lambda>_. asking t rg\<rbrace>" for irq
    unfolding handle_interrupt_def AARCH64_A.arch_mask_irq_signal_def
    by (wpsimp wp: signal_asking tick_asking machine Arch.reserved_no_change[where P="asking t rg"] get_cap_wp
          simp: get_irq_slot_def get_irq_state_def)
  moreover have "\<lbrace>?P\<rbrace> do_machine_op getActiveIRQ \<lbrace>\<lambda>_. ?P\<rbrace>" by (wpsimp wp: machine)
  ultimately show ?thesis
    unfolding maybe_handle_interrupt_def AARCH64_A.handle_spurious_irq_def
    apply -
    apply (rule bind_wp_fwd, assumption)
    apply (rename_tac found, case_tac found; simp)
    apply wpsimp
    done
qed

text \<open>When the thread runs again, only its program counter has changed.\<close>

context Arch begin

lemma answer_not_pc: "X1 \<noteq> NextIP"
  by simp

lemma restart_pc_inv: "getRestartPC \<lbrace>P\<rbrace>"
  unfolding getRestartPC_def getRegister_def by wp

end

lemma next_pc_answered: "as_user r (AARCH64.setNextPC pc) \<lbrace>answered t w\<rbrace>"
  unfolding as_user_def answered_def AARCH64.setNextPC_def
  apply (wpsimp wp: set_object_wp simp: split_def)
  apply (auto simp: registers_in_def get_tcb_def AARCH64.setRegister_def AARCH64_A.arch_tcb_get_registers_def
      AARCH64_A.arch_tcb_context_set_def AARCH64_A.arch_tcb_context_get_def select_f_def in_monad
      AARCH64_A.msg_info_register_def AARCH64.msgInfoRegister_def
      modify_def get_def put_def bind_def AARCH64.user_context.sel Arch.answer_not_pc
      split: AARCH64.user_context.splits option.splits kernel_object.splits if_splits)
  done

lemma activate_answered: "activate_thread \<lbrace>answered t w\<rbrace>"
  unfolding activate_thread_def
  apply (rule bind_wp[OF _ gets_sp])
  apply (rule bind_wp[OF _ gts_sp])
  apply (rule hoare_weaken_pre[where P'="answered t w"])
   apply (rename_tac r x, case_tac x; simp)
          apply (wpsimp wp: next_pc_answered as_user_inv[OF Arch.restart_pc_inv] answer_lift[OF set_thread_state_registers]
              simp: AARCH64_A.arch_activate_idle_thread_def)+
  done

lemma activate_running:
  "\<lbrace>\<lambda>s. P (registers_in t s) \<and> states s t = Some Structures_A.Running\<rbrace> activate_thread \<lbrace>\<lambda>_ s. P (registers_in t s)\<rbrace>"
  unfolding activate_thread_def
  apply (rule bind_wp[OF _ gets_sp])
  apply (rule bind_wp[OF _ gts_sp])
  apply (rename_tac r x)
  apply (rule_tac S="r = t \<longrightarrow> x = Structures_A.Running" in hoare_gen_asm_spec)
   apply (auto simp: states_st)[1]
  apply (case_tac x; simp)
         apply (wp as_user_registers set_thread_state_registers Arch.arch_activate_idle_thread_its_registers | simp)+
  done

section \<open>One request, from the message to the answer\<close>

text \<open>
  \<open>i\<close> is the request that the kernel finds in the message. \<open>Eff\<close> says what it does to the slots,
  \<open>Part\<close> what it may have done if it is interrupted, and \<open>refusable\<close> whether the kernel can
  answer with an error.
\<close>

lemma call_handled:
  fixes Eff Part :: "slots_view \<Rightarrow> bool" and st :: det_state
  defines "t \<equiv> cur_thread st" and "rg \<equiv> registers_in (cur_thread st) st"
  assumes finds: "finds_capabilities st"
    and only: "\<And>j. asks st j \<Longrightarrow> j = i"
    and refuses: "\<And>info ptr found. \<not> refusable \<Longrightarrow> message info ptr st \<Longrightarrow> (Inr found, st) \<in> fst (look_up t info ptr st)
      \<Longrightarrow> \<lbrace>\<lambda>s. s = st\<rbrace> decode t info ptr found \<lbrace>\<lambda>_ _. True\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    and perform: "\<And>s. einvs s \<Longrightarrow> simple_sched_action s \<Longrightarrow> valid_invocation i s \<Longrightarrow> pas_refined (limits aag U C V u) s
      \<Longrightarrow> view s = view st \<Longrightarrow> asking t rg s
      \<Longrightarrow> \<lbrace>\<lambda>s'. s' = s\<rbrace> perform_invocation True True i
            \<lbrace>\<lambda>r s. r = [] \<and> asking t rg s \<and> Eff (view s)\<rbrace>, \<lbrace>\<lambda>_ s. asking t rg s \<and> Part (view s)\<rbrace>"
    and st: "einvs st" "ct_running st" "schact_is_rct st" "pas_refined (limits aag U C V u) st"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event (SyscallEvent SysCall)
    \<lbrace>\<lambda>_ s. states s t = Some Structures_A.Running
       \<and> (answered t 0 s \<and> Eff (view s) \<or> refusable \<and> \<not> answered t 0 s \<and> view s = view st)\<rbrace>,
    \<lbrace>\<lambda>_ s. asking t rg s \<and> Part (view s)\<rbrace>"
proof -
  let ?Done = "\<lambda>s. states s t = Some Structures_A.Running
       \<and> (answered t 0 s \<and> Eff (view s) \<or> refusable \<and> \<not> answered t 0 s \<and> view s = view st)"
  let ?Half = "\<lambda>s. asking t rg s \<and> Part (view s)"
  have active: "ct_active st" by (rule active_from_running[OF st(2)])
  have running: "states st t = Some Structures_A.Running" using st(2) by (auto simp: ct_in_state_def states_st t_def)
  have refuse: "\<lbrace>\<lambda>s. s = st \<and> refusable\<rbrace> reply_from_kernel t (msg_from_syscall_error err) \<lbrace>\<lambda>_. ?Done\<rbrace>" for err
    by (rule hoare_strengthen_post[OF hoare_weaken_pre[OF hoare_vcg_conj_lift[OF refusal_answers
          hoare_vcg_conj_lift[OF reply_view[where Q="\<lambda>v. v = view st \<and> refusable"] reply_states[where P="\<lambda>f. f t = Some Structures_A.Running"]]]]])
       (use running in auto)
  have ready: "\<lbrace>\<lambda>s. s = st \<and> valid_invocation i st\<rbrace> set_thread_state t Structures_A.Restart
      \<lbrace>\<lambda>_ s. einvs s \<and> simple_sched_action s \<and> valid_invocation i s \<and> pas_refined (limits aag U C V u) s
        \<and> view s = view st \<and> asking t rg s\<rbrace>"
  proof -
    have a: "\<lbrace>\<lambda>s. s = st \<and> valid_invocation i st\<rbrace> set_thread_state t Structures_A.Restart
        \<lbrace>\<lambda>_ s. pas_refined (limits aag U C V u) s \<and> einvs s \<and> simple_sched_action s \<and> valid_invocation i s\<rbrace>"
      unfolding t_def
      apply (wpsimp wp: set_thread_state_pas_refined sts_invs_minor2 set_thread_state_runnable_valid_sched)
      using st(1,3,4) active
      apply (auto simp: ct_in_state_def schact_is_rct_def simple_sched_action_def elim!: pred_tcb_weakenE st_tcb_ex_cap
              dest: st_tcb_at_idle_thread simp: st_tcb_at_tcb_at runnable_eq_active)
      done
    have b: "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state t Structures_A.Restart \<lbrace>\<lambda>_ s. view s = view st\<rbrace>" by wpsimp
    have c: "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state t Structures_A.Restart \<lbrace>\<lambda>_ s. asking t rg s\<rbrace>"
      unfolding asking_def
      by (rule hoare_weaken_pre, rule hoare_vcg_conj_lift[OF sts_st_tcb_at_cases set_thread_state_registers])
         (use running in \<open>auto simp: rg_def t_def\<close>)
    show ?thesis
      by (rule hoare_strengthen_post[OF hoare_weaken_pre[OF hoare_vcg_conj_lift[OF a hoare_vcg_conj_lift[OF b c]]]]) auto
  qed
  have finished: "\<lbrace>\<lambda>s. asking t rg s \<and> Eff (view s)\<rbrace>
      do state \<leftarrow> get_thread_state t;
         case state of
               Structures_A.Restart \<Rightarrow> do
                   when True $ reply_from_kernel t (0, []);
                   set_thread_state t Structures_A.Running
               od
             | _ \<Rightarrow> return ()
      od \<lbrace>\<lambda>_. ?Done\<rbrace>"
  proof -
    have tell: "\<lbrace>\<lambda>s. Eff (view s)\<rbrace> reply_from_kernel t (0, []) \<lbrace>\<lambda>_ s. answered t 0 s \<and> Eff (view s)\<rbrace>"
      by (rule hoare_weaken_pre[OF hoare_vcg_conj_lift[OF reply_answers reply_view[where Q=Eff]]]) simp
    have go: "\<lbrace>\<lambda>s. answered t 0 s \<and> Eff (view s)\<rbrace> set_thread_state t Structures_A.Running \<lbrace>\<lambda>_. ?Done\<rbrace>"
      by (rule hoare_strengthen_post[OF hoare_weaken_pre[OF hoare_vcg_conj_lift[OF answer_lift[OF set_thread_state_registers]
            hoare_vcg_conj_lift[OF steady(1)[where Q=Eff] set_state[where P="\<lambda>f. f t = Some Structures_A.Running"]]]]]) auto
    show ?thesis
      apply (rule bind_wp[OF _ gts_sp])
      apply (rename_tac y, case_tac "y = Structures_A.Restart")
       prefer 2
       apply (rule hoare_pre_cont[THEN hoare_weaken_pre], clarsimp simp: asking_def st_tcb_at_def obj_at_def)
      apply (simp add: when_def)
      apply (rule hoare_weaken_pre, rule bind_wp_fwd[OF tell], (simp only: K_bind_def)?, rule go, simp)
      done
  qed
  have carry_out: "\<lbrace>\<lambda>s. s = st \<and> valid_invocation i st\<rbrace>
      doE without_preemption $ set_thread_state t Restart;
            reply \<leftarrow> perform_invocation True True i;
            without_preemption $ do
                state \<leftarrow> get_thread_state t;
                case state of
                      Restart \<Rightarrow> do
                          when True $ reply_from_kernel t (0, reply);
                          set_thread_state t Running
                      od
                    | _ \<Rightarrow> return ()
            od
       odE \<lbrace>\<lambda>_. ?Done\<rbrace>, \<lbrace>\<lambda>_. ?Half\<rbrace>"
  proof -
    have p: "\<lbrace>\<lambda>s. einvs s \<and> simple_sched_action s \<and> valid_invocation i s \<and> pas_refined (limits aag U C V u) s
        \<and> view s = view st \<and> asking t rg s\<rbrace> perform_invocation True True i
        \<lbrace>\<lambda>r s. r = [] \<and> asking t rg s \<and> Eff (view s)\<rbrace>, \<lbrace>\<lambda>_. ?Half\<rbrace>"
      unfolding validE_def by (rule pointwise, unfold validE_def[symmetric], elim conjE, rule perform; (assumption | intro conjI))
    show ?thesis
      apply (rule bindE_wp_fwd, subst fun_app_def, rule without_preemption_wp, rule ready)
      apply (simp only: K_bind_def)
      apply (rule bindE_wp_fwd, rule p)
      apply (rename_tac reply, case_tac "reply \<noteq> []", simp)
      apply (simp only: not_not simp_thms)
      apply (simp only: fun_app_def)
      apply (rule without_preemption_wp)
      apply (rule finished[unfolded fun_app_def K_bind_def])
      done
  qed
  have body: "\<lbrace>\<lambda>s. s = st\<rbrace> syscall (look_up t info ptr)
      (\<lambda>fault. when True $ handle_fault t fault)
      (decode t info ptr)
      (\<lambda>err. when True $ reply_from_kernel t $ msg_from_syscall_error err)
      (\<lambda>i. doE without_preemption $ set_thread_state t Restart;
            reply \<leftarrow> perform_invocation True True i;
            without_preemption $ do
                state \<leftarrow> get_thread_state t;
                case state of
                      Restart \<Rightarrow> do
                          when True $ reply_from_kernel t (0, reply);
                          set_thread_state t Running
                      od
                    | _ \<Rightarrow> return ()
            od
       odE) \<lbrace>\<lambda>_. ?Done\<rbrace>, \<lbrace>\<lambda>_. ?Half\<rbrace>"
    if m: "message info ptr st" for info ptr
  proof (rule syscall_valid[where P_flt="\<lambda>_ _. False" and P_err="\<lambda>_ s. s = st \<and> refusable"
          and P_no_err="\<lambda>j s. (s = st \<and> valid_invocation i st) \<and> j = i"
          and P_no_flt="\<lambda>found s. s = st \<and> (Inr found, st) \<in> fst (look_up t info ptr st) \<and> decodable found st"])
    show "\<lbrace>\<lambda>s. s = st \<and> refusable\<rbrace> when True $ reply_from_kernel t $ msg_from_syscall_error err \<lbrace>\<lambda>_. ?Done\<rbrace>" for err
      by (simp only: when_def if_True fun_app_def, rule refuse)
    show "\<lbrace>\<lambda>s. s = st \<and> (Inr found, st) \<in> fst (look_up t info ptr st) \<and> decodable found st\<rbrace>
        decode t info ptr found \<lbrace>\<lambda>j s. (s = st \<and> valid_invocation i st) \<and> j = i\<rbrace>, \<lbrace>\<lambda>_ s. s = st \<and> refusable\<rbrace>" for found
    proof (rule known(2), elim conjE)
      assume f: "(Inr found, st) \<in> fst (look_up t info ptr st)" and d: "decodable found st"
      have a: "\<lbrace>\<lambda>s. s = st\<rbrace> decode t info ptr found
          \<lbrace>\<lambda>j s. (j, s) \<in> {(j, s). s = st \<and> valid_invocation j st \<and> asks st j}\<rbrace>, \<lbrace>\<lambda>_ s. s = st\<rbrace>"
        by (rule hoare_strengthen_postE[OF hoare_weaken_preE[OF remember_both[where st=st, OF decode_inv decode_valid]]])
           (use m f d in \<open>unfold asks_def t_def, blast+\<close>)
      show "\<lbrace>\<lambda>s. s = st\<rbrace> decode t info ptr found \<lbrace>\<lambda>j s. (s = st \<and> valid_invocation i st) \<and> j = i\<rbrace>, \<lbrace>\<lambda>_ s. s = st \<and> refusable\<rbrace>"
      proof (cases refusable)
        case True
        then show ?thesis by (intro hoare_strengthen_postE[OF a]) (use only in auto)
      next
        case False
        show ?thesis
          by (rule hoare_strengthen_postE[OF hoare_weaken_preE[OF both_outcomes[OF a refuses[OF False m f]]]]) (use only in auto)
      qed
    qed
    show "\<lbrace>\<lambda>s. s = st\<rbrace> look_up t info ptr
        \<lbrace>\<lambda>found s. s = st \<and> (Inr found, st) \<in> fst (look_up t info ptr st) \<and> decodable found st\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
      by (rule hoare_weaken_preE[OF hoare_strengthen_postE[OF remember_both[OF look_up_inv look_up_decodable]]])
         (use m finds st(1) in \<open>auto simp: finds_capabilities_def t_def\<close>)
    show "\<lbrace>\<lambda>s. (s = st \<and> valid_invocation i st) \<and> j = i\<rbrace>
      doE without_preemption $ set_thread_state t Restart;
            reply \<leftarrow> perform_invocation True True j;
            without_preemption $ do
                state \<leftarrow> get_thread_state t;
                case state of
                      Restart \<Rightarrow> do
                          when True $ reply_from_kernel t (0, reply);
                          set_thread_state t Running
                      od
                    | _ \<Rightarrow> return ()
            od
       odE \<lbrace>\<lambda>_. ?Done\<rbrace>, \<lbrace>\<lambda>_. ?Half\<rbrace>" for j
      by (cases "j = i", simp only: simp_thms, rule carry_out, simp)
  qed wpsimp
  show ?thesis
    unfolding handle_event.simps syscall.case handle_call_def handle_invocation_alt
    apply (rule bindE_wp_fwd[where Q'="\<lambda>t' s. s = st \<and> t' = t"], wpsimp simp: t_def)
    apply (rename_tac t', case_tac "t' \<noteq> t", simp, simp only: not_not simp_thms)
    apply (rule bindE_wp_fwd[where Q'="\<lambda>info s. s = st \<and> (info, st) \<in> fst (get_message_info t st)"])
     apply (subst fun_app_def, rule without_preemption_wp, rule hoare_weaken_pre, rule remember, rule get_mi_inv, simp)
    apply (rename_tac info)
    apply (rule_tac Q'="\<lambda>ptr s. s = st \<and> message info ptr st" in bindE_wp_fwd)
     apply (subst fun_app_def, rule without_preemption_wp)
     apply (rule hoare_strengthen_post, rule hoare_vcg_conj_lift[OF remember hoare_vcg_prop], wpsimp)
     apply (simp add: message_def t_def)
    apply (rename_tac ptr, case_tac "\<not> message info ptr st", simp)
    apply (simp only: not_not simp_thms, rule body, assumption)
    done
qed

text \<open>
  Then the kernel chooses the next thread. If the call was interrupted, the registers still hold
  the word \<open>w\<close> about the message, and the interrupt has left the slots in \<open>N\<close> alone.
\<close>

lemma call_done:
  fixes st :: det_state
  assumes handled: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev
      \<lbrace>\<lambda>_ s. states s t = Some Structures_A.Running
         \<and> (answered t 0 s \<and> Eff (view s) \<or> refusable \<and> \<not> answered t 0 s \<and> view s = view st)\<rbrace>,
      \<lbrace>\<lambda>_ s. asking t rg s \<and> Part (view s)\<rbrace>"
    and vcpu: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_ _. True\<rbrace>, \<lbrace>\<lambda>_ s. no_vcpu_active (arch_state s)\<rbrace>"
    and rg: "rg = Some regs" "regs AARCH64_A.msg_info_register = w"
    and part: "\<And>v. Part v \<Longrightarrow> kept_view aag C {} N S v v"
    and st: "invs st" "ct_active st"
    and step: "(r, s) \<in> fst (call_kernel ev st)"
  shows "answered t 0 s \<and> Eff (view s) \<or> refusable \<and> \<not> answered t 0 s \<and> view s = view st
    \<or> answered t w s \<and> (\<exists>v. Part v \<and> kept_view aag C {} N S v (view s))"
proof -
  let ?Fin = "\<lambda>r v. (\<exists>f. r = Some f \<and> f AARCH64_A.msg_info_register = 0) \<and> Eff v
      \<or> refusable \<and> \<not> (\<exists>f. r = Some f \<and> f AARCH64_A.msg_info_register = 0) \<and> v = view st"
  let ?Done = "\<lambda>s. states s t = Some Structures_A.Running \<and> ?Fin (registers_in t s) (view s)"
  let ?Half = "\<lambda>s. asking t rg s \<and> (\<exists>v. Part v \<and> kept_view aag C {} N S v (view s))"
  let ?End = "\<lambda>s. ?Fin (registers_in t s) (view s) \<or> answered t w s \<and> (\<exists>v. Part v \<and> kept_view aag C {} N S v (view s))"
  have i: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<top>\<top>\<rbrace>, \<lbrace>\<lambda>_. invs\<rbrace>"
    by (rule hoare_weaken_preE, rule hoare_strengthen_postE, rule valid_validE, rule he_invs) (use st in auto)
  have stop: "\<lbrace>\<lambda>s. (asking t rg s \<and> Part (view s)) \<and> no_vcpu_active (arch_state s) \<and> invs s\<rbrace> maybe_handle_interrupt \<lbrace>\<lambda>_. ?Half\<rbrace>"
  proof (rule pointwise, elim conjE)
    fix s0 assume s0: "asking t rg s0" "Part (view s0)" "no_vcpu_active (arch_state s0)" "invs s0"
    show "\<lbrace>\<lambda>s. s = s0\<rbrace> maybe_handle_interrupt \<lbrace>\<lambda>_. ?Half\<rbrace>"
      by (rule hoare_strengthen_post[OF hoare_weaken_pre[OF hoare_vcg_conj_lift[OF interrupt_asking
            interrupt_kept[where aag=aag and C=C and M="{}" and N=N and S=S and ?st0.0=s0]]]])
         (use s0 part[OF s0(2)] in \<open>auto simp del: split_paired_Ex split_paired_All intro!: exI[where x="view s0"]\<close>)
  qed
  have choose: "\<lbrace>\<lambda>s. ?Done s \<or> ?Half s\<rbrace> Schedule_A.schedule \<lbrace>\<lambda>_ s. ?Done s \<or> ?Half s\<rbrace>"
  proof (rule validI)
    fix s r s' assume p: "?Done s \<or> ?Half s" and step: "(r, s') \<in> fst (Schedule_A.schedule s)"
    have "states s' = states s" by (rule use_valid[OF step schedule_states refl])
    moreover have "registers_in t s' = registers_in t s" by (rule use_valid[OF step schedule_its_registers refl])
    moreover have "view s' = view s" by (rule use_valid[OF step schedule_view refl])
    ultimately show "?Done s' \<or> ?Half s'" using p by (simp add: asking_def states_st)
  qed
  have run: "\<lbrace>\<lambda>s. ?Done s \<or> ?Half s\<rbrace> activate_thread \<lbrace>\<lambda>_. ?End\<rbrace>"
  proof (rule validI)
    fix s r s' assume p: "?Done s \<or> ?Half s" and step: "(r, s') \<in> fst (activate_thread s)"
    have v: "view s' = view s" by (rule use_valid[OF step activate_view refl])
    from p show "?End s'"
    proof
      assume d: "?Done s"
      have "registers_in t s' = registers_in t s"
        by (rule use_valid[OF step activate_running[where P="\<lambda>x. x = registers_in t s" and t=t]]) (use d in simp)
      then show ?thesis using d v by simp
    next
      assume h: "?Half s"
      then have "answered t w s" using rg by (auto simp: asking_def answered_def)
      from use_valid[OF step activate_answered this] show ?thesis using h v by simp
    qed
  qed
  have "\<lbrace>\<lambda>s. s = st\<rbrace> call_kernel ev \<lbrace>\<lambda>_. ?End\<rbrace>"
    unfolding call_kernel_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. ?Done s \<or> ?Half s"])
     apply (rule validE_valid, rule handleE_wp[where F="\<lambda>_ s. (asking t rg s \<and> Part (view s)) \<and> no_vcpu_active (arch_state s) \<and> invs s"])
      apply (simp only: without_preemption_def liftE_validE)
      apply (rule hoare_strengthen_post, rule stop, simp)
     apply (rule hoare_strengthen_postE[OF hoare_weaken_preE[OF both_outcomes[OF handled both_outcomes[OF vcpu i]]]])
       apply simp
      apply (simp add: answered_def)
     apply simp
    apply (simp only: K_bind_def)
    apply (rule bind_wp_fwd, rule choose)
    apply (rule run)
    done
  from use_valid[OF step this refl] show ?thesis by (simp add: answered_def)
qed

section \<open>The request in each of the monitor's calls\<close>

text \<open>The kernel's reading of a message has only one outcome, up to refusal.\<close>

lemma asks_what_decodes:
  assumes plan: "follows_plan aag U C use cn bits st"
    and call: "listed use c" "carries c st" "has_message c" "c \<noteq> Yield" "tcb_at (cur_thread st) st"
    and cap: "caps_of_state st (cn, place bits (fst (sends c))) = Some cap"
    and dec: "decodes_to c cap (cn, place bits (fst (sends c))) (found_at st cn bits) st Good"
  shows "finds_capabilities st" and "asks st j \<Longrightarrow> Good j"
proof -
  obtain address kind caps args where c: "sends c = (address, kind, caps, args)" by (cases "sends c") auto
  note p = plan[unfolded slots_planned_def]
  have own: "caps_of_state st (cur_thread st, tcb_cnode_index 0) = Some (own_cspace cn bits)" "tcb_at (cur_thread st) st"
      "0 < bits" "bits < 64"
    using p call(5) by blast+
  have cnode: "own_cnode < 2 ^ bits" "caps_of_state st (cn, place bits own_cnode) = Some (own_cspace cn bits)"
    using p by blast+
  obtain me where thread: "own_thread < 2 ^ bits" "caps_of_state st (cn, place bits own_thread) = Some (ThreadCap me)"
    using p by blast
  note slot = used_slot[OF plan]
  have found: "p < 2 ^ bits \<and> caps_of_state st (cn, place bits p) \<noteq> None" if "p = address \<or> p \<in> set caps" for p
    using that call c cnode thread by (cases c) (auto elim: slot)
  note req = request_found[OF own call(2,3) c found]
  show "finds_capabilities st" by (rule req(1))
  assume "asks st j"
  then obtain args' extra ptr where
    disj: "args' = args \<or> args' = take 4 args" "extra = map (found_at st cn bits) caps \<or> extra = []"
    and j: "(Inr j, st) \<in> fst (decode_invocation kind args' ptr (cn, place bits address)
             (the (caps_of_state st (cn, place bits address))) extra st)"
    using req(2) by blast
  have "\<lbrace>\<lambda>s. s = st\<rbrace> decode_invocation kind args' ptr (cn, place bits address) cap extra \<lbrace>\<lambda>i _. Good i\<rbrace>, -"
    using dec disj unfolding c fst_conv snd_conv by blast
  from decoded[OF this] j show "Good j" using cap unfolding c by simp
qed

text \<open>A copy of an endpoint capability has the rights that were asked for, as far as the source has them.\<close>

lemma decode_exact:
  fixes st :: det_state
  assumes look: "look from = (own_cspace cn bits, own)" and bits: "0 < bits" "bits < 64"
    and src: "caps_of_state st (cn, place bits j) = Some (EndpointCap ep b R)"
    and root: "length g + n = unat depth" "0 < n"
  shows "decodes_to (Copy root i depth from j 64 rights) (CNodeCap x n g) slot look st
      (\<lambda>k. k = InvokeCNode (InsertCall (EndpointCap ep b (R \<inter> data_to_rights rights)) (cn, place bits j) (x, place n i)))"
    and "b = 0 \<Longrightarrow> decodes_to (Mint root i depth from j 64 rights badge) (CNodeCap x n g) slot look st
      (\<lambda>k. k = InvokeCNode (InsertCall (EndpointCap ep badge (R \<inter> data_to_rights rights)) (cn, place bits j) (x, place n i)))"
proof -
  have masked: "mask_cap (data_to_rights rights) (EndpointCap ep b R) = EndpointCap ep b (R \<inter> data_to_rights rights)"
    by (simp add: mask_cap_def cap_rights_update_def)
  have badged: "update_cap_data False badge (EndpointCap ep 0 Q) = EndpointCap ep badge Q" for Q
    by (simp add: update_cap_data_def badge_update_def AARCH64_A.badge_bits_def mask_eq_iff)
  have same: "derive_cap y (EndpointCap ep b' Q) = returnOk (EndpointCap ep b' Q)" for y b' Q
    by (simp add: derive_cap_def)
  have d: "length g + n = unat (ucast depth :: machine_word)" using root(1) by (simp add: unat_ucast_up_simp)
  note req = insert_request[OF bits src _ d root(2)]
  show "decodes_to (Copy root i depth from j 64 rights) (CNodeCap x n g) slot look st
      (\<lambda>k. k = InvokeCNode (InsertCall (EndpointCap ep b (R \<inter> data_to_rights rights)) (cn, place bits j) (x, place n i)))"
    apply (intro allI impI)
    apply (elim conjE disjE; simp add: decode_simps look)
       apply (rule req; simp add: masked same)
      apply (intro no_result throwError_R')+
    done
  assume b: "b = 0"
  show "decodes_to (Mint root i depth from j 64 rights badge) (CNodeCap x n g) slot look st
      (\<lambda>k. k = InvokeCNode (InsertCall (EndpointCap ep badge (R \<inter> data_to_rights rights)) (cn, place bits j) (x, place n i)))"
    apply (intro allI impI)
    apply (elim conjE disjE; simp add: decode_simps look)
       apply (rule req; simp add: masked[unfolded b] same badged b)
      apply (intro no_result throwError_R')+
    done
qed

text \<open>Nothing in a call to delete or revoke can be refused, whatever the slot holds.\<close>

lemma one_slot_never_refused:
  assumes own: "caps_of_state st (cur_thread st, tcb_cnode_index 0) = Some (own_cspace cn bits)"
    and bits: "tcb_at (cur_thread st) st" "0 < bits" "bits < 64" "p < 2 ^ bits"
    and cap: "caps_of_state st (cn, place bits p) = Some (CNodeCap x n g)"
    and size: "length g + n = unat depth" "0 < n" "unat depth \<le> 64" "g = replicate (length g) False" "i < 2 ^ n \<or> g = []"
    and c: "carries c st" "c = Delete p i depth \<or> c = Revoke p i depth"
    and m: "message info ptr st" and f: "(Inr found, st) \<in> fst (look_up (cur_thread st) info ptr st)"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> decode (cur_thread st) info ptr found \<lbrace>\<lambda>_ _. True\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof -
  let ?args = "[i, ucast depth] :: machine_word list"
  obtain kind where kind: "sends c = (p, kind, [], ?args)" "has_message c" "kind = 17 \<or> kind = 18"
    using c(2) by (cases c) (auto simp: has_message_def)
  have regs: "register_of st AARCH64_A.cap_register = p"
      "register_of st AARCH64_A.msg_info_register = message_word kind [] ?args"
      "\<And>k. k < length ?args \<Longrightarrow> k < 4 \<Longrightarrow> register_of st (AARCH64_A.msg_registers ! k) = ?args ! k"
    using c(1) kind(2) unfolding carries_def has_message_def kind(1) by auto
  have info: "mi_label info = kind" "ptr = to_bl p" "unat (mi_length info) = length ?args"
    using message_read[OF m] regs word_about_message[OF kind(1)] by simp_all
  obtain slot extra buf where found: "found = (slot, CNodeCap x n g, extra, buf)"
    using use_validE_R[OF f thread_look_up[OF own bits cap, of info, folded info(2)] refl] by (cases found) auto
  have depth: "unat (ucast depth :: machine_word) = unat depth" by (simp add: unat_ucast_up_simp)
  have size': "length g + n \<le> 64" "length g + n = unat depth" using size by simp_all
  have guard: "take (length g) (drop (64 - unat depth) (to_bl i)) = g"
  proof (cases "g = []")
    case False
    then have i: "i < 2 ^ n" using size(5) by blast
    have n: "n < 64" using False size'(1) by (cases g) auto
    have "take (64 - n) (to_bl i) = replicate (64 - n) False" by (rule address_split[OF i n])
    then have "drop (64 - unat depth) (take (64 - n) (to_bl i)) = replicate (length g) False"
      using size' by simp
    moreover have "unat depth - n = length g" using size' by simp
    then have "drop (64 - unat depth) (take (64 - n) (to_bl i)) = take (length g) (drop (64 - unat depth) (to_bl i))"
      using size' by (simp add: drop_take)
    ultimately show ?thesis using size(4) by simp
  qed simp
  have slot: "\<lbrace>\<top>\<rbrace> lookup_slot_for_cnode_op False (CNodeCap x n g) (to_bl i) (unat depth) \<lbrace>\<lambda>_ _. True\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
  proof -
    have l: "length g + n = length (drop (64 - unat depth) (to_bl i))" using size' by simp
    have d: "unat depth \<noteq> 0" "\<not> word_bits < unat depth" using size' size(2) by (simp_all add: word_bits_def)
    have r: "\<lbrace>\<top>\<rbrace> resolve_address_bits (CNodeCap x n g, drop (64 - unat depth) (to_bl i))
        \<lbrace>\<lambda>r _. snd r = []\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
      by (rule hoare_weaken_preE[OF resolves(2)[OF l size(2) guard]]) simp
    show ?thesis
      unfolding lookup_slot_for_cnode_op_def lookup_error_on_failure_def
      apply (simp add: whenE_def d)
      apply (rule handleE'_wp[where F="\<lambda>_ _. False"])
       apply (simp add: validE_def)
      apply (rule bindE_wp_fwd, rule r)
      apply (rename_tac y, case_tac y)
      apply (auto simp: validE_def valid_def returnOk_def return_def split: list.splits)
      done
  qed
  have read: "\<lbrace>\<lambda>s. s = st\<rbrace> get_mrs (cur_thread st) buf info \<lbrace>\<lambda>r s. r = ?args\<rbrace>"
    by (rule hoare_strengthen_post, rule arguments_read[where args="?args"]) (use info(3) regs(3) in \<open>auto simp: msg_max_length_def\<close>)
  show ?thesis
    unfolding decode_def found prod.case info(1)
    apply (rule bindE_wp_fwd[where Q'="\<lambda>r _. r = ?args"])
     apply (simp only: fun_app_def liftE_validE, rule read)
    apply (rename_tac r, case_tac "r \<noteq> ?args", simp, simp only: not_not simp_thms)
    using kind(3)
    apply (elim disjE; simp add: decode_simps depth)
     apply (wpsimp wp: slot)+
    done
qed

section \<open>One call\<close>

context
  fixes aag :: "'a PAS" and U :: "'a set" and use :: "cptr \<Rightarrow> slot_use" and cn :: obj_ref and bits :: nat
    and mt :: obj_ref and st :: det_state and c :: kernel_call and r s and u
  assumes u: "u \<in> U" and run: "may_run aag U st" and plan: "on_plan aag U use cn bits mt st"
    and step: "(r, s) \<in> fst (call_kernel (call_event c) st)" and running: "ct_running st" "cur_thread st = mt"
    and vcpu: "no_vcpu_active (arch_state st)" and call: "listed use c" "carries c st"
begin

private abbreviation (input) "C \<equiv> channels aag U st"

lemma entry_facts:
  "einvs st" "invs st" "schact_is_rct st" "ct_active st" "pas_refined (limits aag U C {} u) st"
  "follows_plan aag U C use cn bits st" "tcb_at (cur_thread st) st" "0 < bits" "bits < 64"
  "caps_of_state st (cur_thread st, tcb_cnode_index 0) = Some (own_cspace cn bits)"
  "own_cnode < 2 ^ bits" "caps_of_state st (cn, place bits own_cnode) = Some (own_cspace cn bits)"
proof -
  show f: "einvs st" "schact_is_rct st" using run by (auto simp: may_run_def)
  then show i: "invs st" by simp
  show "ct_active st" by (rule active_from_running[OF running(1)])
  show "pas_refined (limits aag U C {} u) st" by (rule may_run_limits[OF run u])
  show follows: "follows_plan aag U C use cn bits st" using plan running(2) unfolding on_plan_def by blast
  show "tcb_at (cur_thread st) st" using i by (simp add: tcb_at_invs)
  show "0 < bits" "bits < 64" "caps_of_state st (cur_thread st, tcb_cnode_index 0) = Some (own_cspace cn bits)"
    "own_cnode < 2 ^ bits" "caps_of_state st (cn, place bits own_cnode) = Some (own_cspace cn bits)"
    using follows unfolding slots_planned_def by blast+
qed

text \<open>The four calls to copy, mint, delete and revoke have one shape.\<close>

lemma slot_call:
  assumes ev: "call_event c = SyscallEvent SysCall"
    and finds: "finds_capabilities st" and only: "\<And>j. asks st j \<Longrightarrow> j = i"
    and refuses: "\<And>info ptr found. \<not> refusable \<Longrightarrow> message info ptr st
      \<Longrightarrow> (Inr found, st) \<in> fst (look_up (cur_thread st) info ptr st)
      \<Longrightarrow> \<lbrace>\<lambda>s. s = st\<rbrace> decode (cur_thread st) info ptr found \<lbrace>\<lambda>_ _. True\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    and perform: "\<And>s t rg. einvs s \<Longrightarrow> simple_sched_action s \<Longrightarrow> valid_invocation i s \<Longrightarrow> pas_refined (limits aag U C {} u) s
      \<Longrightarrow> view s = view st \<Longrightarrow> asking t rg s
      \<Longrightarrow> \<lbrace>\<lambda>s'. s' = s\<rbrace> perform_invocation True True i
            \<lbrace>\<lambda>r s. r = [] \<and> asking t rg s \<and> Eff (view s)\<rbrace>, \<lbrace>\<lambda>_ s. asking t rg s \<and> Part (view s)\<rbrace>"
    and part: "\<And>v. Part v \<Longrightarrow> kept_view aag C {} N S v v"
  shows "answered mt 0 s \<and> Eff (view s) \<or> refusable \<and> \<not> answered mt 0 s \<and> view s = view st
    \<or> answered mt (register_of st AARCH64_A.msg_info_register) s \<and> (\<exists>v. Part v \<and> kept_view aag C {} N S v (view s))"
proof -
  note handled = call_handled[where i=i and refusable=refusable and Eff=Eff and Part=Part,
      OF finds only refuses perform entry_facts(1) running(1) entry_facts(3,5)]
  have alone: "alone aag st" using plan running(2) unfolding on_plan_def alone_def one_thread_def by metis
  have may: "may_do aag U C (call_event c) st"
    by (rule listed_call_allowed[OF _ run running(1) alone entry_facts(6) call]) (use u in blast)
  have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event (call_event c) \<lbrace>\<lambda>_. pas_refined (limits aag U C {} u)\<rbrace>,
      \<lbrace>\<lambda>_ s. pas_refined (limits aag U C {} u) s \<and> no_vcpu_active (arch_state s)\<rbrace>"
    by (rule event_keeps_limits[OF u _ nothing_twice entry_facts(5,1) _ entry_facts(3) vcpu may])
       (use entry_facts(4) in \<open>auto simp: channels_def\<close>)
  then have novcpu: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event (SyscallEvent SysCall) \<lbrace>\<lambda>_ _. True\<rbrace>, \<lbrace>\<lambda>_ s. no_vcpu_active (arch_state s)\<rbrace>"
    unfolding ev by (rule hoare_strengthen_postE) auto
  obtain tcb where tcb: "get_tcb (cur_thread st) st = Some tcb" using entry_facts(7) by (auto simp: tcb_at_def)
  then obtain regs where regs: "registers_in (cur_thread st) st = Some regs"
      "regs AARCH64_A.msg_info_register = register_of st AARCH64_A.msg_info_register"
    by (auto simp: registers_in_def register_of_def)
  show ?thesis
    using call_done[where refusable=refusable and Eff=Eff and Part=Part and aag=aag and C=C and N=N and S=S
        and rg="registers_in (cur_thread st) st" and w="register_of st AARCH64_A.msg_info_register",
        OF handled novcpu regs part entry_facts(2,4) step[unfolded ev]]
    unfolding running(2) .
qed

lemma insert_call:
  assumes c: "call_event c = SyscallEvent SysCall" and finds: "finds_capabilities st"
    and only: "\<And>j. asks st j \<Longrightarrow> j = InvokeCNode (InsertCall new src dest)"
    and old: "caps_of_state st src = Some (EndpointCap ep b R)"
  shows "if answered mt 0 s then caps_of_state st dest = Some NullCap \<and> view s = inserted new src dest (view st)
    else view s = view st"
proof -
  have "answered mt 0 s \<and> (fst (view st) dest = Some NullCap \<and> view s = inserted new src dest (view st))
      \<or> True \<and> \<not> answered mt 0 s \<and> view s = view st
      \<or> answered mt (register_of st AARCH64_A.msg_info_register) s \<and> (\<exists>v. False \<and> kept_view aag C {} {} {} v (view s))"
  proof (rule slot_call[OF c finds only, where Eff="\<lambda>v. fst (view st) dest = Some NullCap \<and> v = inserted new src dest (view st)"
        and Part="\<lambda>_. False"])
    fix s t rg assume s: "view s = view st" "asking t rg s"
    have "\<lbrace>\<lambda>s'. s' = s\<rbrace> cap_insert new src dest \<lbrace>\<lambda>_ s. asking t rg s
        \<and> fst (view st) dest = Some NullCap \<and> view s = inserted new src dest (view st)\<rbrace>"
      by (rule hoare_weaken_pre[OF hoare_vcg_conj_lift[OF insert_asking insert_view[where old="EndpointCap ep b R"]]])
         (use s old in \<open>auto simp: view_def\<close>)
    then show "\<lbrace>\<lambda>s'. s' = s\<rbrace> perform_invocation True True (InvokeCNode (InsertCall new src dest))
        \<lbrace>\<lambda>r s. r = [] \<and> asking t rg s \<and> fst (view st) dest = Some NullCap \<and> view s = inserted new src dest (view st)\<rbrace>,
        \<lbrace>\<lambda>_ s. asking t rg s \<and> False\<rbrace>"
      by (simp add: invoke_cnode_def) (wpsimp wp: without_preemption_wp)
  qed auto
  then show ?thesis by (auto simp: view_def)
qed

lemma delete_call:
  assumes c: "c = Delete p i depth" and finds: "finds_capabilities st"
    and only: "\<And>j. asks st j \<Longrightarrow> j = InvokeCNode (DeleteCall slot)"
    and refuses: "\<And>info ptr found. message info ptr st \<Longrightarrow> (Inr found, st) \<in> fst (look_up (cur_thread st) info ptr st)
      \<Longrightarrow> \<lbrace>\<lambda>s. s = st\<rbrace> decode (cur_thread st) info ptr found \<lbrace>\<lambda>_ _. True\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    and slot: "cte_wp_at channel_cap slot st"
  shows "answered mt 0 s" and "view s = view st \<or> view s = cleared slot (view st)"
    and "caps_of_state s slot = Some NullCap"
proof -
  let ?Eff = "\<lambda>v. (v = view st \<or> v = cleared slot (view st)) \<and> fst v slot = Some NullCap"
  have "answered mt 0 s \<and> ?Eff (view s) \<or> False \<and> \<not> answered mt 0 s \<and> view s = view st
      \<or> answered mt (register_of st AARCH64_A.msg_info_register) s \<and> (\<exists>v. False \<and> kept_view aag C {} {} {} v (view s))"
  proof (rule slot_call[OF _ finds only refuses, where Eff="?Eff" and Part="\<lambda>_. False"])
    fix s t rg assume s: "view s = view st" "asking t rg s"
    have "cte_wp_at channel_cap slot s" using slot s(1) by (simp add: cte_wp_at_caps_of_state view_def)
    then have "\<lbrace>\<lambda>s'. s' = s\<rbrace> cap_delete slot \<lbrace>\<lambda>_ s. asking t rg s \<and> ?Eff (view s)\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
      by (intro hoare_strengthen_postE[OF hoare_weaken_preE[OF delete_view[where Q="\<lambda>v. v = view st \<or> v = cleared slot (view st)"]]])
         (use s in \<open>auto simp: view_def\<close>)
    then show "\<lbrace>\<lambda>s'. s' = s\<rbrace> perform_invocation True True (InvokeCNode (DeleteCall slot))
        \<lbrace>\<lambda>r s. r = [] \<and> asking t rg s \<and> ?Eff (view s)\<rbrace>, \<lbrace>\<lambda>_ s. asking t rg s \<and> False\<rbrace>"
      apply (simp add: invoke_cnode_def)
      apply (rule bindE_wp_fwd, assumption)
      apply (simp add: validE_def valid_def returnOk_def return_def)
      done
  qed (auto simp: c)
  then show "answered mt 0 s" "view s = view st \<or> view s = cleared slot (view st)" "caps_of_state s slot = Some NullCap"
    by (auto simp: view_def)
qed

text \<open>
  A revocation can be interrupted. Then the thread's registers still hold the message, whose word
  is not zero, and it makes the call again.
\<close>

lemma revoke_call:
  assumes c: "c = Revoke p i depth" and finds: "finds_capabilities st"
    and only: "\<And>j. asks st j \<Longrightarrow> j = InvokeCNode (RevokeCall slot)"
    and refuses: "\<And>info ptr found. message info ptr st \<Longrightarrow> (Inr found, st) \<in> fst (look_up (cur_thread st) info ptr st)
      \<Longrightarrow> \<lbrace>\<lambda>s. s = st\<rbrace> decode (cur_thread st) info ptr found \<lbrace>\<lambda>_ _. True\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    and slot: "cte_wp_at channel_cap slot st"
    and kept: "kept aag C {} N S st st"
  shows "if answered mt 0 s then revoked slot (view st) (view s) \<and> descendants_of slot (cdt s) = {}
    else answered mt (message_word 17 [] [i, ucast depth]) s
       \<and> (\<exists>v. revoked slot (view st) v \<and> kept_view aag C {} N S v (view s))"
proof -
  let ?Eff = "\<lambda>v. revoked slot (view st) v \<and> descendants_of slot (parents (fst (snd v))) = {}"
  have word: "register_of st AARCH64_A.msg_info_register = message_word 17 [] [i, ucast depth]"
    using call(2) unfolding c carries_def by simp
  have "(17 :: machine_word) < 2 ^ 6" "(0 :: machine_word) < 2 ^ 2" "(2 :: machine_word) < 2 ^ 3" by simp_all
  from message_fields(1)[OF this] have not_zero: "message_word 17 [] [i, ucast depth] \<noteq> 0"
    by (auto simp: message_word_def)
  have part: "kept_view aag C {} N S v v" if "revoked slot (view st) v" for v
    using that kept by (cases v) (auto simp: revoked_def kept_view_def view_def may_become_def)
  have "answered mt 0 s \<and> ?Eff (view s) \<or> False \<and> \<not> answered mt 0 s \<and> view s = view st
      \<or> answered mt (register_of st AARCH64_A.msg_info_register) s
        \<and> (\<exists>v. revoked slot (view st) v \<and> kept_view aag C {} N S v (view s))"
  proof (rule slot_call[OF _ finds only refuses, where Eff="?Eff" and Part="revoked slot (view st)"])
    fix s t rg assume s: "einvs s" "simple_sched_action s" "pas_refined (limits aag U C {} u) s" "view s = view st" "asking t rg s"
    have "cte_wp_at channel_cap slot s" using slot s(4) by (simp add: cte_wp_at_caps_of_state view_def)
    then have "\<lbrace>\<lambda>s'. s' = s\<rbrace> cap_revoke slot \<lbrace>\<lambda>_ s. asking t rg s \<and> ?Eff (view s)\<rbrace>,
        \<lbrace>\<lambda>_ s. asking t rg s \<and> revoked slot (view st) (view s)\<rbrace>"
      by (intro hoare_strengthen_postE[OF hoare_weaken_preE[OF revoke_view[where aag=aag and U=U and C=C and V="{}" and u=u]]])
         (use s in \<open>auto simp: view_def\<close>)
    then show "\<lbrace>\<lambda>s'. s' = s\<rbrace> perform_invocation True True (InvokeCNode (RevokeCall slot))
        \<lbrace>\<lambda>r s. r = [] \<and> asking t rg s \<and> ?Eff (view s)\<rbrace>, \<lbrace>\<lambda>_ s. asking t rg s \<and> revoked slot (view st) (view s)\<rbrace>"
      by (simp add: invoke_cnode_def) wpsimp
  qed (auto simp: c part)
  then show ?thesis using not_zero one_answer unfolding word by (auto simp: view_def)
qed

end

section \<open>The slots for grants stay as they are between the calls\<close>

text \<open>
  \<open>grant_slots\<close> are the slots that the monitor fills and empties: its spare ones, and those for
  grants in a domain's CNode. \<open>grants_apart\<close> says that neither they nor the slots that the plan needs
  were derived from any other slot of a thread or an untrusted party.
\<close>

definition grant_slots :: "(cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> nat \<Rightarrow> det_state \<Rightarrow> cslot_ptr set" where
  "grant_slots use cn bits s = {slot. changing_slot use cn bits s slot}"

definition grants_apart :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> nat \<Rightarrow> det_state \<Rightarrow> bool" where
  "grants_apart aag U use cn bits s \<longleftrightarrow>
     apart (needed use cn bits \<union> grant_slots use cn bits s) (taken aag U use cn bits s - grant_slots use cn bits s) (cdt s)"

text \<open>\<open>same_grants st s\<close>: from \<open>st\<close> to \<open>s\<close> these slots have not changed, and are still apart from the others.\<close>

definition same_grants :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> nat \<Rightarrow> det_state \<Rightarrow> det_state \<Rightarrow> bool" where
  "same_grants aag U use cn bits st s \<longleftrightarrow>
     (\<forall>slot \<in> needed use cn bits \<union> grant_slots use cn bits st.
        caps_of_state s slot = caps_of_state st slot \<and> links s slot = links st slot)
   \<and> apart (needed use cn bits \<union> grant_slots use cn bits st) (taken aag U use cn bits st - grant_slots use cn bits st) (cdt s)
   \<and> taken aag U use cn bits s \<subseteq> taken aag U use cn bits st"

lemma kept_same:
  assumes "kept_view aag C {} N S (caps, m, T) (caps', m', T')" "slot \<in> N" "watched T slot"
    and "\<And>c. caps slot = Some c \<Longrightarrow> channel_cap c"
  shows "caps' slot = caps slot" "m' slot = m slot"
proof -
  have b: "may_become aag C {} N slot (caps slot) (caps' slot)" and "m' slot = m slot"
    using assms(1-3) by (cases slot, auto simp: kept_view_def)+
  then show "m' slot = m slot" by simp
  show "caps' slot = caps slot"
    using b assms(2,4) unfolding may_become_def by (auto simp: reply_cap_def same_frame_def)
qed

lemma grant_slot_owner:
  assumes plan: "on_plan aag U use cn bits mt s" and inv: "invs s"
    and slot: "slot \<in> needed use cn bits \<union> grant_slots use cn bits s"
  shows "\<exists>c. caps_of_state s slot = Some c \<and> channel_cap c" and "\<not> tcb_at (fst slot) s"
    and "fst slot = cn \<or> fst slot \<in> domain_cnodes use cn bits s"
proof -
  have p: "slots_planned aag U (channels aag U s) use cn bits mt s" using plan unfolding on_plan_def by blast
  have fits: "\<exists>cap. caps_of_state s (cn, place bits p) = Some cap \<and> fits aag U (channels aag U s) s (use p) cap" if "use p \<noteq> Other" for p
    using p that unfolding slots_planned_def slot_fits_def by blast
  show "\<exists>c. caps_of_state s slot = Some c \<and> channel_cap c"
  proof (cases "slot \<in> grant_slots use cn bits s")
    case True
    then show ?thesis using changing_holds_channel[OF p] by (simp add: grant_slots_def)
  next
    case False
    then obtain q where q: "slot = (cn, place bits q)" "use q \<in> {Endpoint, Notification, Control}"
      using slot unfolding needed_def by auto
    then show ?thesis using fits[of q] by auto
  qed
  show o: "fst slot = cn \<or> fst slot \<in> domain_cnodes use cn bits s"
    using slot unfolding needed_def grant_slots_def changing_slot_def domain_cnodes_def by fastforce
  have "\<not> tcb_at cn s"
    using p cnode_not_thread[OF inv, of "(mt, tcb_cnode_index 0)" cn] unfolding slots_planned_def own_cspace_def by blast
  then show "\<not> tcb_at (fst slot) s" using o cnode_not_thread[OF inv] unfolding domain_cnodes_def by auto
qed

lemma grants_kept:
  assumes plan: "on_plan aag U use cn bits mt s" and inv: "invs s" and "grants_apart aag U use cn bits s"
  shows "kept aag C {} (needed use cn bits \<union> grant_slots use cn bits s)
    (taken aag U use cn bits s - grant_slots use cn bits s) s s"
proof -
  have "(t, i) \<notin> grant_slots use cn bits s" if "tcb_at t s" for t i
    using grant_slot_owner(2)[OF plan inv, of "(t, i)"] that by auto
  then have "\<forall>t i. tcb_at t s \<longrightarrow> (t, i) \<in> taken aag U use cn bits s - grant_slots use cn bits s"
    by (auto simp: taken_def)
  then show ?thesis using assms(3) unfolding kept_view_def view_def grants_apart_def by (simp add: may_become_def)
qed

lemma same_threads_taken: "(\<lambda>p. tcb_at p s) = (\<lambda>p. tcb_at p st) \<Longrightarrow> taken aag U use cn bits s = taken aag U use cn bits st"
  unfolding taken_def by (simp add: fun_eq_iff)

lemma kept_same_grants:
  assumes plan: "on_plan aag U use cn bits mt st" and inv: "invs st"
    and kept: "kept aag C {} (needed use cn bits \<union> grant_slots use cn bits st)
      (taken aag U use cn bits st - grant_slots use cn bits st) st s"
  shows "same_grants aag U use cn bits st s"
proof -
  note k = kept[unfolded view_def]
  have same: "caps_of_state s slot = caps_of_state st slot \<and> links s slot = links st slot"
    if slot: "slot \<in> needed use cn bits \<union> grant_slots use cn bits st" for slot
  proof -
    note o = grant_slot_owner[OF plan inv slot]
    have w: "watched (\<lambda>p. tcb_at p st) slot" using o(2) by (simp add: watched_def)
    show ?thesis using kept_same[OF k slot w] o(1) by auto
  qed
  have "(\<lambda>p. tcb_at p s) = (\<lambda>p. tcb_at p st)" using k unfolding kept_view_def by simp
  from same_threads_taken[OF this] have "taken aag U use cn bits s = taken aag U use cn bits st" .
  moreover have "apart (needed use cn bits \<union> grant_slots use cn bits st) (taken aag U use cn bits st - grant_slots use cn bits st) (cdt s)"
    using k unfolding kept_view_def by simp
  ultimately show ?thesis unfolding same_grants_def using same by simp
qed

lemma view_same_grants:
  assumes "view s = view st" "grants_apart aag U use cn bits st"
  shows "same_grants aag U use cn bits st s"
proof -
  have v: "caps_of_state s = caps_of_state st" "links s = links st" "(\<lambda>p. tcb_at p s) = (\<lambda>p. tcb_at p st)"
    using assms(1) by (simp_all add: view_def)
  have "cdt s = cdt st" using v(2) by (metis parents_links)
  then show ?thesis using assms(2) v(1,2) unfolding same_grants_def grants_apart_def same_threads_taken[OF v(3)] by simp
qed

lemma integrity_same_grants:
  assumes plan: "on_plan aag U use cn bits mt st" and inv: "invs st" "invs s" and ap: "grants_apart aag U use cn bits st"
    and int: "integrity (for_state (running aag u) st) X st s"
    and u: "u \<in> U" "u \<notin> pasObjectAbs aag ` domain_cnodes use cn bits st"
  shows "same_grants aag U use cn bits st s"
proof -
  let ?N = "needed use cn bits \<union> grant_slots use cn bits st" and ?S = "taken aag U use cn bits st - grant_slots use cn bits st"
  let ?aag = "for_state (running aag u) st"
  have cn: "pasObjectAbs aag cn \<notin> U" using plan unfolding on_plan_def slots_planned_def by blast
  have apart: "apart ?N ?S (cdt st)" using ap unfolding grants_apart_def .
  have mine: "(q, i) \<in> ?S" if "is_subject ?aag q \<or> tcb_at q st" for q i
  proof -
    have "(q, i) \<notin> grant_slots use cn bits st"
    proof
      assume "(q, i) \<in> grant_slots use cn bits st"
      note o = grant_slot_owner(2,3)[OF plan inv(1) UnI2[OF this], unfolded fst_conv]
      from o(1) that have "pasObjectAbs aag q = u" by simp
      then show False using o(2) cn u by auto
    qed
    then show ?thesis using that u(1) by (auto simp: taken_def)
  qed
  have same: "caps_of_state s slot = caps_of_state st slot \<and> links s slot = links st slot" if slot: "slot \<in> ?N" for slot
  proof
    note o = grant_slot_owner[OF plan inv(1) slot]
    have "\<not> is_subject ?aag (fst slot)" using o(3) cn u by auto
    note k = objects_kept[OF int this]
    have w: "watched (\<lambda>p. tcb_at p st) (fst slot, snd slot)" using o(2) by (simp add: watched_def)
    have "may_become aag {} {} ?N (fst slot, snd slot) (caps_of_state st (fst slot, snd slot)) (caps_of_state s (fst slot, snd slot))"
      by (rule object_kept_caps[OF k w]) (use inv in \<open>auto simp: invs_valid_objs\<close>)
    then show "caps_of_state s slot = caps_of_state st slot"
      using o(1) slot unfolding may_become_def by (auto simp: reply_cap_def same_frame_def)
    show "links s slot = links st slot"
    proof (rule ccontr)
      assume "links s slot \<noteq> links st slot"
      then have "cdt_change_allowed ?aag {pasSubject ?aag} (cdt st) (tcb_states_of_state st) slot"
        using int unfolding integrity_subjects_def integrity_cdt_def links_def by (metis prod.inject)
      then obtain x where x: "(x, slot) \<in> (cdt_parent_rel (cdt st))\<^sup>*"
          "cdt_direct_change_allowed ?aag {pasSubject ?aag} (tcb_states_of_state st) x"
        unfolding cdt_change_allowed_def by blast
      from x(2) have "is_subject ?aag (fst x) \<or> tcb_at (fst x) st"
        by (cases rule: cdt_direct_change_allowed.cases) (auto simp: tcb_states_of_state_def tcb_at_def split: option.splits)
      then have "x \<in> ?S" using mine[of "fst x" "snd x"] by simp
      then show False using x(1) slot apart unfolding apart_def by blast
    qed
  qed
  have "apart ?N ?S (cdt s)" by (rule derivations_kept[OF int apart mine])
  moreover have "taken aag U use cn bits s \<subseteq> taken aag U use cn bits st"
  proof -
    have "tcb_at q s = tcb_at q st" if "pasObjectAbs aag q \<notin> U" for q
      by (rule object_kept_threads[OF objects_kept[OF int]]) (use that u(1) in auto)
    then show ?thesis unfolding taken_def by auto
  qed
  ultimately show ?thesis using same unfolding same_grants_def by blast
qed

text \<open>Only the calls to copy, mint, revoke and delete name a slot to change.\<close>

fun changes_slots :: "kernel_call \<Rightarrow> bool" where
  "changes_slots (Copy _ _ _ _ _ _ _) = True"
| "changes_slots (Mint _ _ _ _ _ _ _ _) = True"
| "changes_slots (Revoke _ _ _) = True"
| "changes_slots (Delete _ _ _) = True"
| "changes_slots _ = False"

lemma names_no_slot:
  assumes plan: "follows_plan aag U C use cn bits st"
    and call: "listed use c" "carries c st" "has_message c" "c \<noteq> Yield" "tcb_at (cur_thread st) st"
    and c: "\<not> changes_slots c" and asks: "asks st i"
  shows "request_slot i = None"
proof -
  note holds = planned[OF plan]
  note reads = asks_what_decodes(2)[OF plan call _ _ asks]
  obtain me where me: "caps_of_state st (cn, place bits own_thread) = Some (ThreadCap me)"
    using plan unfolding slots_planned_def by blast
  show ?thesis
  proof (cases c)
    case (Suspend p)
    then obtain x where "caps_of_state st (cn, place bits p) = Some (ThreadCap x)" using call(1) by (auto dest!: holds)
    then have "i = InvokeTCB (tcb_invocation.Suspend x)"
      by (intro reads[OF _ decode_thread(1)[of p, folded Suspend]]) (simp add: Suspend)
    then show ?thesis by (simp add: request_slot_def)
  next
    case (Resume p)
    then obtain x where "caps_of_state st (cn, place bits p) = Some (ThreadCap x)" using call(1) by (auto dest!: holds)
    then have "i = InvokeTCB (tcb_invocation.Resume x)"
      by (intro reads[OF _ decode_thread(2)[of p, folded Resume]]) (simp add: Resume)
    then show ?thesis by (simp add: request_slot_def)
  next
    case (SetPriority p a prio)
    have "caps_of_state st (cn, place bits (fst (sends c))) = Some (ThreadCap me)" using me call(1) SetPriority by simp
    from reads[OF this decode_thread(3)[of p a prio, folded SetPriority]] show ?thesis by (auto simp: request_slot_def)
  next
    case (ReadRegisters p susp n)
    then have z: "c = ReadRegisters p 0 n" "use p = Thread" using call(1) by simp_all
    then obtain x where "caps_of_state st (cn, place bits (fst (sends c))) = Some (ThreadCap x)" by (auto dest!: holds)
    from reads[OF this decode_thread(4)[of p n, folded z(1)]] show ?thesis by (auto simp: request_slot_def)
  next
    case (Signal p)
    then obtain x b R where "caps_of_state st (cn, place bits (fst (sends c))) = Some (NotificationCap x b R)"
      using call(1) by (auto dest!: holds)
    from reads[OF this decode_notification[of p, folded Signal]] show ?thesis by (auto simp: request_slot_def)
  next
    case (Map f a v r at)
    then obtain q R z d m where "caps_of_state st (cn, place bits (fst (sends c))) = Some (ArchObjectCap (AARCH64_A.FrameCap q R z d m))"
      using call(1) by (auto dest!: holds)
    from reads[OF this Arch.decode_page(1)[OF refl, of f a v r at, folded Map]] show ?thesis by (auto simp: request_slot_def)
  next
    case (Unmap f)
    then obtain q R z d m where "caps_of_state st (cn, place bits (fst (sends c))) = Some (ArchObjectCap (AARCH64_A.FrameCap q R z d m))"
      using call(1) by (auto dest!: holds)
    from reads[OF this Arch.decode_page(2)[OF refl, of f, folded Unmap]] show ?thesis by (auto simp: request_slot_def)
  qed (use c call(3,4) in \<open>simp_all add: has_message_def\<close>)
qed

text \<open>
  \<open>quiet_step\<close> is a step of the monitor as in \<open>planned_step\<close>, but without those four calls.
  \<open>other_step\<close> adds the steps of every untrusted party.
\<close>

definition quiet_step :: "'a PAS \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref
    \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "quiet_step aag use mt = {(((tc, s), m, e), g'). (\<exists>uop. (((tc, s), m, e), g') \<in> Step (ADT_A uop) ())
     \<and> (ct_running s \<longrightarrow> cur_thread s = mt)
     \<and> (\<forall>ev r s1. m = KernelMode \<and> e = Some ev \<and> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)
          \<longrightarrow> no_vcpu_active (arch_state s1)
            \<and> (ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1 \<and> \<not> changes_slots c)))}"

abbreviation other_step :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref
    \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "other_step aag U use mt \<equiv> untrusted_step aag U \<union> quiet_step aag use mt"

lemma quiet_step_planned: "quiet_step aag use mt \<subseteq> planned_step aag use mt"
  by (rule subsetI, simp only: quiet_step_def planned_step_def mem_Collect_eq split_beta) blast

lemma quiet_entry_kept:
  assumes u: "u \<in> U" and run: "may_run aag U st" and plan: "on_plan aag U use cn bits mt st"
    and step: "(r, s) \<in> fst (call_kernel ev st)" and running: "ev \<noteq> event.Interrupt \<longrightarrow> ct_running st"
    and start: "kept aag (channels aag U st) {} N S st st"
    and ct: "ct_running st \<Longrightarrow> cur_thread st = mt" and vcpu: "no_vcpu_active (arch_state st)"
    and ev: "ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c st \<and> \<not> changes_slots c)"
  shows "kept aag (channels aag U st) {} N S st s"
proof -
  let ?C = "channels aag U st"
  have inv: "invs st" using run by (simp add: may_run_def)
  show ?thesis
  proof (cases "ev = event.Interrupt")
    case True
    show ?thesis by (rule quiet_keeps[OF u run plan step running start True vcpu])
  next
    case False
    then obtain c where c: "ev = call_event c" "listed use c" "carries c st" "\<not> changes_slots c" using ev by blast
    have r: "ct_running st" using False running by blast
    note follows = plan_follows(1)[OF u run plan step running ct[OF r]]
    have tcb: "tcb_at (cur_thread st) st" using inv by (simp add: tcb_at_invs)
    have active: "ct_active st" by (rule active_from_running[OF r])
    note f = facts[OF u run plan step running]
    have alone: "alone aag st" by (rule plan_follows(2)[OF u run plan step running ct[OF r]])
    have may: "may_do aag U ?C (call_event c) st"
      by (rule listed_call_allowed[OF _ run r alone follows c(2,3)]) (use u in blast)
    have request: "planned_request aag U ?C use cn bits i st" if "has_message c" "c \<noteq> Yield" "asks st i" for i
      by (rule listed_request_planned(2)[OF follows c(2,3) that(1,2) tcb that(3)])
    have none: "request_slot i = None" if "has_message c" "c \<noteq> Yield" "asks st i" for i
      by (rule names_no_slot[OF follows c(2,3) that(1,2) tcb c(4) that(3)])
    have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. kept aag ?C {} N S st\<rbrace>, \<lbrace>\<lambda>_. kept aag ?C {} N S st\<rbrace>"
      unfolding c(1)
      by (rule listed_event_kept[OF start f(1) active f(3,6) may, where use=use and cn=cn and bits=bits])
         (use request none in force)+
    moreover have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. pas_refined (limits aag U ?C {} u)\<rbrace>,
        \<lbrace>\<lambda>_ s. pas_refined (limits aag U ?C {} u) s \<and> no_vcpu_active (arch_state s)\<rbrace>"
      by (rule event_keeps_limits[OF u _ nothing_twice f(6,1,4,3) vcpu])
         (use may c(1) in \<open>auto simp: channels_def\<close>)
    ultimately have "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev \<lbrace>\<lambda>_. kept aag ?C {} N S st\<rbrace>,
        \<lbrace>\<lambda>_ s. kept aag ?C {} N S st s \<and> no_vcpu_active (arch_state s)\<rbrace>"
      by (rule hoare_strengthen_postE[OF both_outcomes]) auto
    from call_kept[OF this f(2,4) step] show ?thesis .
  qed
qed

lemma quiet_entry_same_grants:
  assumes u: "u \<in> U" and run: "may_run aag U st" and plan: "on_plan aag U use cn bits mt st"
    and step: "(r, s) \<in> fst (call_kernel ev st)" and running: "ev \<noteq> event.Interrupt \<longrightarrow> ct_running st"
    and ap: "grants_apart aag U use cn bits st"
    and more: "ct_running st \<Longrightarrow> cur_thread st = mt" "no_vcpu_active (arch_state st)"
      "ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c st \<and> \<not> changes_slots c)"
  shows "same_grants aag U use cn bits st s"
proof -
  have inv: "invs st" using run by (simp add: may_run_def)
  show ?thesis
    by (rule kept_same_grants[OF plan inv quiet_entry_kept[OF u run plan step running grants_kept[OF plan inv ap] more]])
qed

lemma untrusted_entry_same_grants:
  assumes u: "u \<in> U" and run: "may_run aag U st" and plan: "on_plan aag U use cn bits mt st"
    and step: "(r, s) \<in> fst (call_kernel ev st)" and ap: "grants_apart aag U use cn bits st" and enters: "enters aag u ev st"
  shows "same_grants aag U use cn bits st s"
proof -
  have running: "ev \<noteq> event.Interrupt \<longrightarrow> ct_running st" using enters by (simp add: enters_def)
  have inv: "invs st" using run by (simp add: may_run_def)
  note start = grants_kept[OF plan inv ap]
  show ?thesis
  proof (cases "ct_running st")
    case False
    then have i: "ct_idle st" "ev = event.Interrupt" using run running by (auto simp: may_run_def)
    have "no_vcpu_active (arch_state st)"
      by (rule idle_no_vcpu[OF inv _ i(1)]) (use run in \<open>simp add: may_run_def\<close>)
    from quiet_keeps[OF u run plan step running start i(2) this] show ?thesis by (rule kept_same_grants[OF plan inv])
  next
    case True
    then have t: "pasObjectAbs aag (cur_thread st) = u" using enters by (simp add: enters_def)
    show ?thesis
    proof (cases "u \<in> pasObjectAbs aag ` domain_cnodes use cn bits st")
      case True
      then obtain x where "x \<in> domain_cnodes use cn bits st" "pasObjectAbs aag (cur_thread st) = pasObjectAbs aag x" using t by auto
      from domain_keeps[OF u run plan step running start this(1) \<open>ct_running st\<close> this(2)]
      show ?thesis by (rule kept_same_grants[OF plan inv])
    next
      case False
      note after = after_untrusted[OF u run plan step running enters]
      show ?thesis by (rule integrity_same_grants[OF plan inv after(1) ap after(3) u False])
    qed
  qed
qed

text \<open>Which slots are for grants depends only on the CNodes of the domains, and those stay.\<close>

lemma step_nodes:
  assumes step: "(g, g') \<in> untrusted_step aag U \<union> planned_step aag use mt" and go: "may_go_on aag U g"
    and plan: "on_plan aag U use cn bits mt (snd (fst g))" and some: "U \<noteq> {}"
  shows "grant_slots use cn bits (snd (fst g')) = grant_slots use cn bits (snd (fst g))"
    and "caps_of_state (snd (fst g)) (cn, i) = Some (CNodeCap x b h) \<Longrightarrow> caps_of_state (snd (fst g')) (cn, i) = Some (CNodeCap x b h)"
proof -
  let ?s = "snd (fst g)" and ?s' = "snd (fst g')"
  have next': "may_go_on aag U g' \<and> on_plan aag U use cn bits mt ?s'"
    by (rule planned_run_keeps_plan[OF _ go plan some]) (use step in blast)
  have inv: "invs ?s" using go by (cases "(aag, U, g)" rule: may_go_on.cases) (auto simp: may_run_def)
  have p: "slots_planned aag U (channels aag U ?s) use cn bits mt ?s" using plan unfolding on_plan_def by blast
  then have cn: "pasObjectAbs aag cn \<notin> U" "caps_of_state ?s (mt, tcb_cnode_index 0) = Some (own_cspace cn bits)"
    unfolding slots_planned_def by blast+
  have t: "\<not> tcb_at cn ?s" by (rule cnode_not_thread[OF inv cn(2)[unfolded own_cspace_def]])
  have slots: "may_become aag {} {} (needed use cn bits) (cn, j) (caps_of_state ?s (cn, j)) (caps_of_state ?s' (cn, j))"
    if "\<not> changing_slot use cn bits ?s (cn, j)" for j
    using step_slots(1)[OF step go plan subset_refl some cn(1) t that] unfolding may_become_def by blast
  have "changing_slot use cn bits ?s' slot = changing_slot use cn bits ?s slot" for slot
    by (rule same_changing[OF plan conjunct2[OF next'] slots])
  then show "grant_slots use cn bits ?s' = grant_slots use cn bits ?s" by (simp add: grant_slots_def)
  assume c: "caps_of_state ?s (cn, i) = Some (CNodeCap x b h)"
  then have "\<not> changing_slot use cn bits ?s (cn, i)" using changing_holds_channel[OF p] by fastforce
  from slots[OF this] c show "caps_of_state ?s' (cn, i) = Some (CNodeCap x b h)"
    unfolding may_become_def by (auto simp: reply_cap_def same_frame_def)
qed

lemma other_step_same_grants:
  assumes step: "(g, g') \<in> other_step aag U use mt" and go: "may_go_on aag U g"
    and plan: "on_plan aag U use cn bits mt (snd (fst g))" and some: "U \<noteq> {}"
    and ap: "grants_apart aag U use cn bits (snd (fst g))"
  shows "same_grants aag U use cn bits (snd (fst g)) (snd (fst g'))"
proof -
  obtain tc s m e tc' s' m' e' where g: "g = ((tc, s), m, e)" "g' = ((tc', s'), m', e')" by (metis prod.exhaust)
  have ok: "may_run aag U s" and plan': "on_plan aag U use cn bits mt s" and ap': "grants_apart aag U use cn bits s"
    using go plan ap g by simp_all
  have machine: "same_grants aag U use cn bits s s'" if "only_machine s s'"
    by (rule view_same_grants[OF machine_view_same[OF that] ap'])
  have saved: "same_grants aag U use cn bits s s'" "grants_apart aag U use cn bits s1"
    if v: "view s1 = view s" and "grants_apart aag U use cn bits s1 \<Longrightarrow> same_grants aag U use cn bits s1 s'" for s1
  proof -
    have e: "caps_of_state s1 = caps_of_state s" "links s1 = links s" "(\<lambda>p. tcb_at p s1) = (\<lambda>p. tcb_at p s)"
      using v by (simp_all add: view_def)
    have c: "cdt s1 = cdt s" using e(2) by (metis parents_links)
    have f: "grant_slots use cn bits s1 = grant_slots use cn bits s" by (simp add: grant_slots_def changing_slot_def e(1))
    note t = same_threads_taken[OF e(3), of aag U use cn bits]
    show a: "grants_apart aag U use cn bits s1" using ap' unfolding grants_apart_def c f t .
    show "same_grants aag U use cn bits s s'" using that(2)[OF a] unfolding same_grants_def e(1,2) f t .
  qed
  from step have "same_grants aag U use cn bits s s'"
  proof
    assume "(g, g') \<in> untrusted_step aag U"
    from this[unfolded g] go[unfolded g(1)] show ?thesis
    proof (cases rule: step_cases)
      case (enter u ev s1 r r1)
      show ?thesis
        by (rule saved(1)[OF saved_view[OF enter(2)]])
           (rule untrusted_entry_same_grants[OF enter(1,4) saved_on_plan[OF plan' ok enter(1,2)] enter(3) _ enter(5)])
    next
      case (compute u uop r)
      show ?thesis by (rule machine, rule use_valid[OF compute(4) program_only_machine]) (rule only_machine_refl)
    next
      case (interrupt r)
      show ?thesis by (rule machine, rule use_valid[OF interrupt(1) irq_only_machine]) (rule only_machine_refl)
    qed
  next
    assume "(g, g') \<in> quiet_step aag use mt"
    then obtain uop where uop: "(((tc, s), m, e), ((tc', s'), m', e')) \<in> Step (ADT_A uop) ()"
      and mt: "ct_running s \<Longrightarrow> cur_thread s = mt"
      and entry: "\<And>ev r s1. m = KernelMode \<Longrightarrow> e = Some ev \<Longrightarrow> (r, s1) \<in> fst (save_registers tc (cur_thread s) s)
            \<Longrightarrow> no_vcpu_active (arch_state s1)
              \<and> (ev = event.Interrupt \<or> (\<exists>c. ev = call_event c \<and> listed use c \<and> carries c s1 \<and> \<not> changes_slots c))"
      unfolding quiet_step_def g by auto
    obtain u where u: "u \<in> U" using some by blast
    from uop go[unfolded g(1)] show ?thesis
    proof (cases rule: step_shape)
      case (enter ev r1 s1 r)
      note now = entry[OF enter(1,2,4)]
      note s1 = saved_may_run[OF ok u enter(4)] saved_on_plan[OF plan' ok u enter(4)]
      have run: "may_run aag U s1" "ev \<noteq> event.Interrupt \<longrightarrow> ct_running s1" "ct_running s1 \<Longrightarrow> cur_thread s1 = mt"
        using enter(3) s1(1) mt by auto
      show ?thesis
        by (rule saved(1)[OF saved_view[OF enter(4)]])
           (rule quiet_entry_same_grants[OF u run(1) s1(2) enter(5) run(2) _ run(3) conjunct1[OF now] conjunct2[OF now]])
    next
      case machine': machine
      show ?thesis by (rule machine[OF machine'(1)])
    qed
  qed
  then show ?thesis by (simp add: g)
qed

text \<open>A slot is a pair, but the proofs below are about slots as a whole.\<close>

declare split_paired_All [simp del] split_paired_Ex [simp del] split_paired_all [simp del]

section \<open>What the slots say about the grants\<close>

text \<open>
  \<open>Agentic_C_Plat.thy\<close> describes what a holder has with \<open>plat_caps\<close>: for each slot nothing, or an
  object, rights and a badge. In seL4 such a grant is spread over three slots. The monitor's own
  copy in a spare slot, the middle one, has the endpoint and the badge. The two slots of the holder
  hold copies of that: one to call, if the rights include call, and one to send, if they include
  write. \<open>ep\<close> is the endpoint object of a number that the core uses.
\<close>

type_synonym grant = "32 word \<times> 32 word \<times> 32 word"

abbreviation (input) may_write :: "32 word \<Rightarrow> bool" where "may_write rights \<equiv> rights AND 2 \<noteq> 0"
abbreviation (input) may_call :: "32 word \<Rightarrow> bool" where "may_call rights \<equiv> rights AND 4 \<noteq> 0"

definition call_cap :: "(32 word \<Rightarrow> obj_ref) \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> cap" where
  "call_cap ep obj badge = EndpointCap (ep obj) (ucast badge) {AllowWrite, AllowGrantReply}"

definition send_cap :: "(32 word \<Rightarrow> obj_ref) \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> cap" where
  "send_cap ep obj badge = EndpointCap (ep obj) (ucast badge) {AllowWrite}"

text \<open>
  \<open>seat c middle here v\<close>: the holder's slot \<open>here\<close> has the capability \<open>c\<close> if \<open>full\<close>, as a child of the
  middle slot, and is empty otherwise.
\<close>

definition seat :: "cap \<Rightarrow> bool \<Rightarrow> cslot_ptr \<Rightarrow> cslot_ptr \<Rightarrow> slots_view \<Rightarrow> bool" where
  "seat c full middle here v \<longleftrightarrow> fst v here = Some (if full then c else NullCap)
     \<and> (full \<longrightarrow> fst (fst (snd v) here) = Some middle)"

text \<open>The middle slot is an original, so that the copies are its children. Nothing for a grant is its parent.\<close>

definition middle_slot :: "cslot_ptr set \<Rightarrow> cslot_ptr \<Rightarrow> cap \<Rightarrow> slots_view \<Rightarrow> bool" where
  "middle_slot need sl c v \<longleftrightarrow> fst v sl = Some c \<and> snd (fst (snd v) sl)
     \<and> (fst (fst (snd v) sl) = None
        \<or> (\<exists>e \<in> need. fst (fst (snd v) sl) = Some e \<or> fst (fst (snd v) sl) = fst (fst (snd v) e)))"

fun shows_grant :: "(32 word \<Rightarrow> obj_ref) \<Rightarrow> cslot_ptr set \<Rightarrow> cslot_ptr set \<Rightarrow> cslot_ptr option \<Rightarrow> cslot_ptr \<Rightarrow> cslot_ptr
    \<Rightarrow> slots_view \<Rightarrow> grant option \<Rightarrow> bool" where
  "shows_grant ep spare need None a b v None \<longleftrightarrow> fst v a = Some NullCap \<and> fst v b = Some NullCap"
| "shows_grant ep spare need (Some sl) a b v (Some (obj, rights, badge)) \<longleftrightarrow> sl \<in> spare \<and> badge \<noteq> 0
     \<and> middle_slot need sl (call_cap ep obj badge) v
     \<and> seat (call_cap ep obj badge) (may_call rights) sl a v
     \<and> seat (send_cap ep obj badge) (may_write rights) sl b v"
| "shows_grant ep spare need _ a b v _ \<longleftrightarrow> False"

text \<open>
  \<open>matches\<close> says this of every grant \<open>k\<close>, with its middle slot \<open>mid k\<close> and the holder's slots
  \<open>call_at k\<close> and \<open>send_at k\<close>. No two grants share a middle slot. \<open>caps\<close> is the part of \<open>plat_caps\<close> that is
  about endpoints.
\<close>

definition matches :: "(32 word \<Rightarrow> obj_ref) \<Rightarrow> cslot_ptr set \<Rightarrow> cslot_ptr set \<Rightarrow> 'g set \<Rightarrow> ('g \<Rightarrow> cslot_ptr) \<Rightarrow> ('g \<Rightarrow> cslot_ptr)
    \<Rightarrow> ('g \<Rightarrow> cslot_ptr option) \<Rightarrow> slots_view \<Rightarrow> ('g \<Rightarrow> grant option) \<Rightarrow> bool" where
  "matches ep spare need G call_at send_at mid v caps \<longleftrightarrow>
     (\<forall>k \<in> G. shows_grant ep spare need (mid k) (call_at k) (send_at k) v (caps k))
   \<and> (\<forall>k \<in> G. \<forall>h \<in> G. mid k \<noteq> None \<and> mid k = mid h \<longrightarrow> k = h)"

definition separate :: "cslot_ptr set \<Rightarrow> cslot_ptr set \<Rightarrow> 'g set \<Rightarrow> ('g \<Rightarrow> cslot_ptr) \<Rightarrow> ('g \<Rightarrow> cslot_ptr) \<Rightarrow> bool" where
  "separate spare need G call_at send_at \<longleftrightarrow> inj_on call_at G \<and> inj_on send_at G \<and> call_at ` G \<inter> send_at ` G = {}
     \<and> (call_at ` G \<union> send_at ` G) \<inter> (spare \<union> need) = {}"

lemma right_bits:
  "(w AND 2 = 0) = (\<not> semiring_bits_class.bit w 1)" "(w AND 4 = 0) = (\<not> semiring_bits_class.bit w 2)" for w :: "32 word"
proof -
  have "(w AND 2 ^ n = 0) = (\<not> semiring_bits_class.bit w n)" for n
    by (simp add: and_exp_eq_0_iff_not_bit)
  from this[of 1] this[of 2] show "(w AND 2 = 0) = (\<not> semiring_bits_class.bit w 1)" "(w AND 4 = 0) = (\<not> semiring_bits_class.bit w 2)" by simp_all
qed

lemma more_rights:
  "may_call (r OR 4)" "may_write (r OR 2)" "may_call (r OR 2) = may_call r" "may_write (r OR 4) = may_write r"
  "\<not> may_call (r AND NOT 4)" "\<not> may_write (r AND NOT 2)"
  "may_call (r AND NOT 2) = may_call r" "may_write (r AND NOT 4) = may_write r"
  for r :: "32 word"
proof -
  have b: "semiring_bits_class.bit (2 :: 32 word) n = (n = 1)" "semiring_bits_class.bit (4 :: 32 word) n = (n = 2)" for n
    using bit_exp_iff[where 'a="32 word", of 1 n] bit_exp_iff[where 'a="32 word", of 2 n] by auto
  show "may_call (r OR 4)" "may_write (r OR 2)" "may_call (r OR 2) = may_call r" "may_write (r OR 4) = may_write r"
    "\<not> may_call (r AND NOT 4)" "\<not> may_write (r AND NOT 2)"
    "may_call (r AND NOT 2) = may_call r" "may_write (r AND NOT 4) = may_write r"
    by (simp_all add: right_bits bit_or_iff bit_and_iff bit_not_iff b)
qed

text \<open>Only the call and write rights show in seL4.\<close>

lemma matches_same_rights:
  assumes "matches ep spare need G call_at send_at mid v (caps(k \<mapsto> (obj, r, badge)))"
    and "may_call r = may_call r'" "may_write r = may_write r'"
  shows "matches ep spare need G call_at send_at mid v (caps(k \<mapsto> (obj, r', badge)))"
  unfolding matches_def
proof (intro conjI ballI)
  fix h assume h: "h \<in> G"
  have "shows_grant ep spare need (mid h) (call_at h) (send_at h) v ((caps(k \<mapsto> (obj, r, badge))) h)"
    using assms(1) h unfolding matches_def by blast
  then show "shows_grant ep spare need (mid h) (call_at h) (send_at h) v ((caps(k \<mapsto> (obj, r', badge))) h)"
    using assms(2,3) by (cases "mid h"; cases "h = k") simp_all
qed (use assms(1) in \<open>auto simp: matches_def\<close>)

lemma grant_shown:
  assumes "matches ep spare need G call_at send_at mid v caps" "k \<in> G" "mid k = Some sl"
  obtains obj rights badge where "caps k = Some (obj, rights, badge)" "sl \<in> spare" "badge \<noteq> 0"
    "middle_slot need sl (call_cap ep obj badge) v" "seat (call_cap ep obj badge) (may_call rights) sl (call_at k) v"
    "seat (send_cap ep obj badge) (may_write rights) sl (send_at k) v"
proof -
  have s: "shows_grant ep spare need (Some sl) (call_at k) (send_at k) v (caps k)" using assms unfolding matches_def by metis
  show ?thesis using s that by (cases "caps k") auto
qed

lemma no_grant_shown:
  assumes "matches ep spare need G call_at send_at mid v caps" "k \<in> G" "mid k = None"
  shows "caps k = None" "fst v (call_at k) = Some NullCap" "fst v (send_at k) = Some NullCap"
proof -
  have s: "shows_grant ep spare need None (call_at k) (send_at k) v (caps k)" using assms unfolding matches_def by metis
  show "caps k = None" "fst v (call_at k) = Some NullCap" "fst v (send_at k) = Some NullCap"
    using s by (cases "caps k"; simp)+
qed

text \<open>The link of an empty slot does not matter.\<close>

definition unmoved :: "cslot_ptr set \<Rightarrow> slots_view \<Rightarrow> slots_view \<Rightarrow> cslot_ptr \<Rightarrow> bool" where
  "unmoved need v v' p \<longleftrightarrow> fst v' p = fst v p \<and> (p \<in> need \<or> fst v p \<noteq> Some NullCap \<longrightarrow> fst (snd v') p = fst (snd v) p)"

lemma same_shown:
  assumes "shows_grant ep spare need x a b v g"
    and "\<And>p. p \<in> need \<or> x = Some p \<or> p = a \<or> p = b \<Longrightarrow> unmoved need v v' p"
  shows "shows_grant ep spare need x a b v' g"
proof (cases x)
  case None
  have "unmoved need v v' a" "unmoved need v v' b" using assms(2) by blast+
  then show ?thesis using assms(1) None by (cases g) (auto simp: unmoved_def)
next
  case (Some sl)
  then obtain obj rights badge where g: "g = Some (obj, rights, badge)" using assms(1) by (cases g) auto
  have u: "unmoved need v v' sl" "unmoved need v v' a" "unmoved need v v' b" "\<And>e. e \<in> need \<Longrightarrow> unmoved need v v' e"
    using assms(2) Some by blast+
  have m: "middle_slot need sl (call_cap ep obj badge) v" using assms(1) unfolding Some g by simp
  then have "middle_slot need sl (call_cap ep obj badge) v'"
    using u(1,4) unfolding middle_slot_def unmoved_def by (auto simp: call_cap_def)
  moreover have "seat (EndpointCap x y z) f sl q v'" if "seat (EndpointCap x y z) f sl q v" "unmoved need v v' q" for x y z f q
    using that unfolding seat_def unmoved_def by (auto split: if_splits)
  ultimately show ?thesis using assms(1) u(2,3) unfolding Some g shows_grant.simps call_cap_def send_cap_def by blast
qed

lemma same_matches:
  assumes "matches ep spare need G call_at send_at mid v caps"
    and "\<And>p. p \<in> need \<union> spare \<union> call_at ` G \<union> send_at ` G \<Longrightarrow> unmoved need v v' p"
  shows "matches ep spare need G call_at send_at mid v' caps"
  unfolding matches_def
proof (intro conjI ballI)
  fix k assume k: "k \<in> G"
  have s: "shows_grant ep spare need (mid k) (call_at k) (send_at k) v (caps k)" using assms(1) k unfolding matches_def by blast
  have "sl \<in> spare" if "mid k = Some sl" for sl using grant_shown[OF assms(1) k that] by blast
  then show "shows_grant ep spare need (mid k) (call_at k) (send_at k) v' (caps k)"
    using same_shown[OF s] assms(2) k by blast
qed (use assms(1) in \<open>auto simp: matches_def\<close>)

section \<open>What each change of the slots does to the grants\<close>

text \<open>A new copy is a child of its source or of what that was derived from. So the slots stay apart.\<close>

lemma apart_hang:
  assumes "apart N S m" "dest \<in> N" "src \<in> N" "v = Some src \<or> v = m src"
  shows "apart N S (m(dest := v))"
proof -
  let ?A = "{z. \<forall>x \<in> S. (x, z) \<notin> (cdt_parent_rel m)\<^sup>*}"
  have N: "N \<subseteq> ?A" using assms(1) unfolding apart_def by blast
  have up: "p \<in> ?A" if "z \<in> ?A" "m z = Some p" for p z
    using that by (auto simp: parent_step intro: rtrancl_into_rtrancl)
  have "x \<in> ?A" if "(x, y) \<in> (cdt_parent_rel (m(dest := v)))\<^sup>*" "y \<in> N" for x y
    using that(1)
  proof (induct rule: converse_rtrancl_induct)
    case base
    then show ?case using that(2) N by blast
  next
    case (step p c)
    show ?case
    proof (cases "c = dest")
      case True
      then have "v = Some p" using step(1) by (simp add: parent_step)
      have "src \<in> ?A" using N assms(3) by (rule subsetD)
      from assms(4) show ?thesis
      proof
        assume "v = Some src"
        then show ?thesis using \<open>v = Some p\<close> \<open>src \<in> ?A\<close> by simp
      next
        assume "v = m src"
        then have "m src = Some p" using \<open>v = Some p\<close> by simp
        from up[OF \<open>src \<in> ?A\<close> this] show ?thesis .
      qed
    next
      case False
      then have "m c = Some p" using step(1) by (simp add: parent_step)
      then show ?thesis using up step(3) by blast
    qed
  qed
  then show ?thesis unfolding apart_def by blast
qed

context
  fixes ep :: "32 word \<Rightarrow> obj_ref" and spare need S :: "cslot_ptr set" and G :: "'g set" and call_at send_at :: "'g \<Rightarrow> cslot_ptr"
    and mid :: "'g \<Rightarrow> cslot_ptr option" and v :: slots_view and caps :: "'g \<Rightarrow> grant option"
  assumes places: "separate spare need G call_at send_at"
    and now: "matches ep spare need G call_at send_at mid v caps"
    and apart: "apart need S (parents (fst (snd v)))" and inside: "spare \<subseteq> S" "call_at ` G \<subseteq> S" "send_at ` G \<subseteq> S"
begin

lemma not_needed: "p \<in> S \<Longrightarrow> p \<notin> need"
  using apart unfolding apart_def by blast

lemma place_facts:
  assumes "k \<in> G" "h \<in> G"
  shows "call_at k = call_at h \<longleftrightarrow> k = h" "send_at k = send_at h \<longleftrightarrow> k = h" "call_at k \<noteq> send_at h" "send_at k \<noteq> call_at h"
    "sl \<in> spare \<Longrightarrow> call_at k \<noteq> sl" "sl \<in> spare \<Longrightarrow> send_at k \<noteq> sl"
  using places assms unfolding separate_def by (auto dest: inj_onD)

lemma one_middle: "k \<in> G \<Longrightarrow> h \<in> G \<Longrightarrow> mid k = Some sl \<Longrightarrow> mid h = Some sl \<Longrightarrow> h = k"
  using now unfolding matches_def by (metis option.distinct(1))

text \<open>A change is harmless to the other grants if it changes no link or capability of theirs.\<close>

lemma change_one:
  assumes k: "k \<in> G"
    and others: "\<And>p. p \<in> need \<or> (\<exists>h \<in> G. h \<noteq> k \<and> (mid h = Some p \<or> p = call_at h \<or> p = send_at h))
      \<Longrightarrow> unmoved need v v' p"
    and mine: "shows_grant ep spare need x (call_at k) (send_at k) v' y"
    and x: "\<And>h sl. h \<in> G \<Longrightarrow> h \<noteq> k \<Longrightarrow> x = Some sl \<Longrightarrow> mid h \<noteq> Some sl"
  shows "matches ep spare need G call_at send_at (mid(k := x)) v' (caps(k := y))"
  unfolding matches_def
proof (intro conjI ballI)
  fix h assume h: "h \<in> G"
  show "shows_grant ep spare need ((mid(k := x)) h) (call_at h) (send_at h) v' ((caps(k := y)) h)"
  proof (cases "h = k")
    case True
    then show ?thesis using mine by simp
  next
    case False
    have "shows_grant ep spare need (mid h) (call_at h) (send_at h) v (caps h)" using now h unfolding matches_def by blast
    from same_shown[OF this, of v'] show ?thesis using others h False by auto
  qed
next
  fix h j assume hj: "h \<in> G" "j \<in> G"
  then have old: "mid h = Some sl \<Longrightarrow> mid j = Some sl \<Longrightarrow> h = j" for sl using one_middle by blast
  show "(mid(k := x)) h \<noteq> None \<and> (mid(k := x)) h = (mid(k := x)) j \<longrightarrow> h = j"
  proof (intro impI, rule ccontr)
    assume e: "(mid(k := x)) h \<noteq> None \<and> (mid(k := x)) h = (mid(k := x)) j" and n: "h \<noteq> j"
    obtain sl where one: "(mid(k := x)) h = Some sl" using e by (cases "(mid(k := x)) h") blast+
    note sl = one HOL.trans[OF sym[OF conjunct2[OF e]] one]
    consider "h = k" "j \<noteq> k" | "j = k" "h \<noteq> k" | "h \<noteq> k" "j \<noteq> k" using n by blast
    then show False
      by cases (use sl x[OF hj(1), of sl] x[OF hj(2), of sl] old[of sl] n in simp_all)
  qed
qed

text \<open>First mint: it fills a spare slot with the endpoint and the badge.\<close>

lemma mint_matches:
  assumes k: "k \<in> G" "mid k = None" and sl: "sl \<in> spare" "fst v sl = Some NullCap"
    and e: "e \<in> need" "fst v e = Some (EndpointCap (ep obj) 0 R)" "{AllowWrite, AllowGrantReply} \<subseteq> R" and badge: "badge \<noteq> 0"
  shows "matches ep spare need G call_at send_at (mid(k \<mapsto> sl)) (inserted (call_cap ep obj badge) e sl v) (caps(k \<mapsto> (obj, 0, badge)))"
proof (rule change_one[OF k(1)])
  obtain c m T where v: "v = (c, m, T)" by (cases v)
  have badge': "(ucast badge :: machine_word) \<noteq> 0"
  proof
    assume "(ucast badge :: machine_word) = 0"
    then have "unat (ucast badge :: machine_word) = 0" by simp
    then have "unat badge = 0" by (simp add: unat_ucast_up_simp)
    then show False using badge by (simp add: unat_eq_zero)
  qed
  have used: "mid h \<noteq> Some sl" if "h \<in> G" for h
    using grant_shown[OF now that, of sl] sl(2) by (auto simp: middle_slot_def call_cap_def)
  show "mid h \<noteq> Some sl'" if "h \<in> G" "h \<noteq> k" "Some sl = Some sl'" for h sl' using used[OF that(1)] that(3) by simp
  show "unmoved need v (inserted (call_cap ep obj badge) e sl v) p"
    if "p \<in> need \<or> (\<exists>h \<in> G. h \<noteq> k \<and> (mid h = Some p \<or> p = call_at h \<or> p = send_at h))" for p
  proof -
    have "p \<noteq> sl" using that not_needed[of sl] inside(1) sl(1) used place_facts(5,6)[OF _ k(1) sl(1)] by auto
    then show ?thesis by (simp add: v inserted_def unmoved_def)
  qed
  have "e \<noteq> sl" using e(1) not_needed[of sl] inside(1) sl(1) by auto
  moreover have "is_cap_revocable (call_cap ep obj badge) (EndpointCap (ep obj) 0 R)"
    using badge' by (simp add: is_cap_revocable_def call_cap_def)
  ultimately have "middle_slot need sl (call_cap ep obj badge) (inserted (call_cap ep obj badge) e sl v)"
    using e(1,2) unfolding middle_slot_def v inserted_def by auto
  moreover have "call_at k \<noteq> sl" "send_at k \<noteq> sl" using place_facts(5,6)[OF k(1) k(1) sl(1)] by blast+
  ultimately show "shows_grant ep spare need (Some sl) (call_at k) (send_at k) (inserted (call_cap ep obj badge) e sl v) (Some (obj, 0, badge))"
    using sl(1) badge no_grant_shown(2,3)[OF now k] by (simp add: seat_def v inserted_def)
qed

text \<open>Then the copies from the middle slot, each a child of it.\<close>

lemma copy_hangs:
  assumes "fst v sl = Some (EndpointCap x b R)" "snd (fst (snd v) sl)"
  shows "fst (fst (snd (inserted (EndpointCap x b Q) sl dest v)) dest) = Some sl"
  using assms by (cases v) (simp add: inserted_def should_be_parent_of_def is_cap_revocable_def)

lemma copy_matches:
  assumes k: "k \<in> G" "mid k = Some sl" "caps k = Some (obj, rights, badge)"
  shows "fst v (call_at k) = Some NullCap
      \<Longrightarrow> matches ep spare need G call_at send_at mid (inserted (call_cap ep obj badge) sl (call_at k) v) (caps(k \<mapsto> (obj, rights OR 4, badge)))"
    and "fst v (send_at k) = Some NullCap
      \<Longrightarrow> matches ep spare need G call_at send_at mid (inserted (send_cap ep obj badge) sl (send_at k) v) (caps(k \<mapsto> (obj, rights OR 2, badge)))"
proof -
  obtain c m T where v: "v = (c, m, T)" by (cases v)
  have g: "sl \<in> spare" "badge \<noteq> 0" "middle_slot need sl (call_cap ep obj badge) v"
    "seat (call_cap ep obj badge) (may_call rights) sl (call_at k) v" "seat (send_cap ep obj badge) (may_write rights) sl (send_at k) v"
    using grant_shown[OF now k(1,2)] k(3) by auto
  have same: "mid = mid(k \<mapsto> sl)" using k(2) by auto
  have other: "p \<noteq> dest" if "dest = call_at k \<or> dest = send_at k"
      "p \<in> need \<or> (\<exists>h \<in> G. h \<noteq> k \<and> (mid h = Some p \<or> p = call_at h \<or> p = send_at h))" for p dest
  proof -
    have d: "dest \<in> S" "dest \<notin> spare" using that(1) inside k(1) places unfolding separate_def by auto
    have "p \<in> spare" if "h \<in> G" "mid h = Some p" for h using grant_shown[OF now that] by blast
    then show ?thesis using that d not_needed place_facts[OF _ k(1)] by blast
  qed
  have kept: "p \<noteq> dest \<Longrightarrow> unmoved need v (inserted new sl dest v) p" for new dest p
    by (simp add: v inserted_def unmoved_def)
  have stays: "p \<noteq> dest \<Longrightarrow> fst (inserted new sl dest v) p = fst v p \<and> fst (snd (inserted new sl dest v)) p = fst (snd v) p" for new dest p
    by (simp add: v inserted_def)
  have filled: "fst (inserted new sl dest v) dest = Some new" for new dest by (simp add: v inserted_def)
  have mid_c: "fst v sl = Some (call_cap ep obj badge)" "snd (fst (snd v) sl)" using g(3) by (simp_all add: middle_slot_def)
  note hangs = copy_hangs[OF mid_c(1)[unfolded call_cap_def] mid_c(2)]
  have middle: "middle_slot need sl (call_cap ep obj badge) (inserted new sl dest v)" if "dest = call_at k \<or> dest = send_at k" for new dest
  proof -
    have "sl \<noteq> dest" using that place_facts(5,6)[OF k(1) k(1) g(1)] by auto
    moreover have "e \<noteq> dest" if "e \<in> need" for e using other[OF \<open>dest = call_at k \<or> dest = send_at k\<close>] that by blast
    ultimately show ?thesis using g(3) stays[of _ dest new] unfolding middle_slot_def by auto
  qed
  note p = place_facts(3,4)[OF k(1) k(1)]
  show "matches ep spare need G call_at send_at mid (inserted (call_cap ep obj badge) sl (call_at k) v) (caps(k \<mapsto> (obj, rights OR 4, badge)))"
    if "fst v (call_at k) = Some NullCap"
    apply (subst same, rule change_one[OF k(1)])
      apply (rule kept, rule other, simp, assumption)
     apply (simp only: shows_grant.simps more_rights g(1,2) simp_thms)
     apply (intro conjI middle, simp)
      apply (simp add: seat_def filled hangs call_cap_def)
     using g(5) stays[of "send_at k" "call_at k"] p apply (simp add: seat_def)
    using one_middle[OF k(1) _ k(2)] by auto
  show "matches ep spare need G call_at send_at mid (inserted (send_cap ep obj badge) sl (send_at k) v) (caps(k \<mapsto> (obj, rights OR 2, badge)))"
    if "fst v (send_at k) = Some NullCap"
    apply (subst same, rule change_one[OF k(1)])
      apply (rule kept, rule other, simp, assumption)
     apply (simp only: shows_grant.simps more_rights g(1,2) simp_thms)
     apply (intro conjI middle, simp)
      using g(4) stays[of "call_at k" "send_at k"] p apply (simp add: seat_def)
     apply (simp add: seat_def filled hangs send_cap_def)
    using one_middle[OF k(1) _ k(2)] by auto
qed

text \<open>No slot for a grant is above the middle slot of another grant.\<close>

lemma above_middle:
  assumes h: "h \<in> G" "mid h = Some sl" and q: "q \<in> S" "(q, sl) \<in> (cdt_parent_rel (parents (fst (snd v))))\<^sup>+"
  shows False
proof -
  let ?m = "parents (fst (snd v))"
  obtain r where r: "(q, r) \<in> (cdt_parent_rel ?m)\<^sup>*" "?m sl = Some r" using tranclD2[OF q(2)] by (auto simp: parent_step)
  have "?m sl = None \<or> (\<exists>e \<in> need. ?m sl = Some e \<or> ?m sl = ?m e)"
    using grant_shown[OF now h] by (auto simp: middle_slot_def parents_def)
  then obtain e where e: "e \<in> need" "r = e \<or> ?m e = Some r" using r(2) by auto
  then have "(q, e) \<in> (cdt_parent_rel ?m)\<^sup>*" using r(1) by (auto simp: parent_step intro: rtrancl_into_rtrancl)
  then show False using apart q(1) e(1) unfolding apart_def by blast
qed

lemma parent_not:
  assumes "h \<in> G" "p = call_at h \<or> p = send_at h" "fst v p \<noteq> Some NullCap" "parents (fst (snd v)) p = Some q" shows "mid h = Some q"
proof (cases "mid h")
  case None
  then show ?thesis using no_grant_shown[OF now assms(1)] assms(2,3) by auto
next
  case (Some sl)
  obtain obj rights badge where s: "seat (call_cap ep obj badge) (may_call rights) sl (call_at h) v"
      "seat (send_cap ep obj badge) (may_write rights) sl (send_at h) v"
    using grant_shown[OF now assms(1) Some] by blast
  have "parents (fst (snd v)) p = Some sl" using assms(2)
  proof
    assume p: "p = call_at h"
    show ?thesis using s(1) assms(3) unfolding p seat_def parents_def by (simp split: if_splits)
  next
    assume p: "p = send_at h"
    show ?thesis using s(2) assms(3) unfolding p seat_def parents_def by (simp split: if_splits)
  qed
  then show ?thesis using assms(4) Some by simp
qed

text \<open>A revocation of the middle slot empties the holder's slots, and leaves every other grant alone.\<close>

lemma revoke_matches:
  assumes k: "k \<in> G" "mid k = Some sl" "caps k = Some (obj, rights, badge)" and revoked: "revoked sl v v'"
  shows "\<exists>r. r AND NOT rights = 0
      \<and> (descendants_of sl (parents (fst (snd v'))) = {} \<longrightarrow> \<not> may_call r \<and> \<not> may_write r)
      \<and> matches ep spare need G call_at send_at mid v' (caps(k \<mapsto> (obj, r, badge)))"
proof -
  obtain c m T where v: "v = (c, m, T)" by (cases v)
  obtain c' m' T' where v': "v' = (c', m', T')" by (cases v')
  let ?D = "descendants_of sl (parents m)"
  note d = revoked[unfolded revoked_def v v' prod.case]
  have g: "sl \<in> spare" "badge \<noteq> 0" "middle_slot need sl (call_cap ep obj badge) v"
    "seat (call_cap ep obj badge) (may_call rights) sl (call_at k) v" "seat (send_cap ep obj badge) (may_write rights) sl (send_at k) v"
    using grant_shown[OF now k(1,2)] k(3) by auto
  have sl: "sl \<in> S" using g(1) inside(1) by blast
  have middles: "p \<notin> ?D" if "h \<in> G" "mid h = Some p" for h p
    using above_middle[OF that sl] unfolding v descendants_of_def by auto
  have needs: "p \<notin> ?D" if "p \<in> need" for p
    using apart that sl unfolding apart_def v descendants_of_def by (auto dest: trancl_into_rtrancl)
  have others: "unmoved need v v' p" if p: "p \<in> need \<or> (\<exists>h \<in> G. h \<noteq> k \<and> (mid h = Some p \<or> p = call_at h \<or> p = send_at h))" for p
  proof (cases "p \<in> ?D")
    case False
    then have "c' p = c p \<and> m' p = m p" using d by blast
    then show ?thesis by (simp add: unmoved_def v v')
  next
    case True
    then obtain h where h: "h \<in> G" "h \<noteq> k" "p = call_at h \<or> p = send_at h" "p \<notin> need" using p middles needs by blast
    have "c p = Some NullCap"
    proof (rule ccontr)
      assume n: "c p \<noteq> Some NullCap"
      have "(sl, p) \<in> (cdt_parent_rel (parents m))\<^sup>+" using True unfolding descendants_of_def by simp
      then obtain q where q: "(sl, q) \<in> (cdt_parent_rel (parents m))\<^sup>*" "parents m p = Some q"
        by (auto dest!: tranclD2 simp: parent_step)
      have hq: "mid h = Some q" by (rule parent_not[OF h(1,3)]) (use n q(2) in \<open>simp_all add: v\<close>)
      show False
      proof (cases "sl = q")
        case True
        then show False using one_middle[OF k(1) h(1) k(2)] hq h(2) by simp
      next
        case False
        then have "(sl, q) \<in> (cdt_parent_rel (parents m))\<^sup>+" using q(1) by (simp add: rtrancl_eq_or_trancl)
        then show False using above_middle[OF h(1) hq sl] by (simp add: v)
      qed
    qed
    then have "c' p = c p" using d True by auto
    then show ?thesis using h(4) \<open>c p = Some NullCap\<close> by (simp add: unmoved_def v v')
  qed
  let ?a = "c' (call_at k) \<noteq> Some NullCap" and ?b = "c' (send_at k) \<noteq> Some NullCap"
  let ?r = "(if ?a then rights AND 4 else 0) OR (if ?b then rights AND 2 else 0)"
  have b: "semiring_bits_class.bit (2 :: 32 word) n = (n = 1)" "semiring_bits_class.bit (4 :: 32 word) n = (n = 2)" for n
    using bit_exp_iff[where 'a="32 word", of 1 n] bit_exp_iff[where 'a="32 word", of 2 n] by auto
  have r: "may_call ?r = (?a \<and> may_call rights)" "may_write ?r = (?b \<and> may_write rights)" "?r AND NOT rights = 0"
    by (auto simp: right_bits bit_simps b intro!: bit_word_eqI split: if_splits)
  have left: "seat (EndpointCap x y z) (c' p \<noteq> Some NullCap \<and> full) sl p v' \<and> (p \<in> descendants_of sl (parents m') \<or> c' p = Some NullCap)"
    if s: "seat (EndpointCap x y z) full sl p v" for x y z full p
  proof (cases full)
    case True
    then have l: "c p = Some (EndpointCap x y z)" "parents m p = Some sl" using s by (simp_all add: seat_def v parents_def)
    then have "p \<in> ?D" unfolding descendants_of_def by (auto simp: parent_step)
    then have "c' p = Some NullCap \<or> c' p = c p \<and> p \<in> descendants_of sl (parents m') \<and> m' p = m p" using d l(2) by blast
    then show ?thesis using l True by (auto simp: seat_def v' parents_def)
  next
    case False
    then have "c p = Some NullCap" using s by (simp add: seat_def v)
    then have "c' p = Some NullCap" using d by (cases "p \<in> ?D") auto
    then show ?thesis using False by (simp add: seat_def v')
  qed
  have "middle_slot need sl (call_cap ep obj badge) v'"
  proof -
    have "c' sl = c sl \<and> m' sl = m sl" using d middles[OF k(1,2)] by blast
    moreover have "m' e = m e" if "e \<in> need" for e using d needs[OF that] by blast
    ultimately show ?thesis using g(3) unfolding middle_slot_def v v' by auto
  qed
  then have "shows_grant ep spare need (Some sl) (call_at k) (send_at k) v' (Some (obj, ?r, badge))"
    using left g unfolding shows_grant.simps call_cap_def send_cap_def r(1,2) by blast
  from change_one[OF k(1) others this] one_middle[OF k(1) _ k(2)]
  have "matches ep spare need G call_at send_at (mid(k \<mapsto> sl)) v' (caps(k \<mapsto> (obj, ?r, badge)))" by blast
  moreover have "mid(k \<mapsto> sl) = mid" using k(2) by auto
  moreover have "\<not> may_call ?r \<and> \<not> may_write ?r" if "descendants_of sl (parents m') = {}"
    using left g(4,5) that unfolding call_cap_def send_cap_def r(1,2) by blast
  ultimately show ?thesis using r(3) by (intro exI[of _ ?r]) (simp add: v')
qed

text \<open>A deletion empties one slot, and changes no link of the other grants.\<close>

lemma clear_others:
  assumes q: "q \<in> S" and v': "v' = v \<or> v' = cleared q v"
    and p: "p \<in> need \<or> (\<exists>h \<in> G. (mid h = Some p \<or> p = call_at h \<or> p = send_at h) \<and> mid h \<noteq> Some q \<and> p \<noteq> q)"
  shows "unmoved need v v' p"
proof -
  obtain c m T where v: "v = (c, m, T)" by (cases v)
  have "p \<noteq> q" using p not_needed[OF q] by blast
  moreover have "parents m p \<noteq> Some q" if n: "p \<in> need \<or> c p \<noteq> Some NullCap"
  proof
    assume e: "parents m p = Some q"
    then have r: "(q, p) \<in> (cdt_parent_rel (parents m))\<^sup>+" by (auto simp: parent_step)
    show False
    proof (cases "p \<in> need")
      case True
      then show False using r apart q unfolding apart_def v by (auto dest: trancl_into_rtrancl)
    next
      case False
      then obtain h where h: "h \<in> G" "mid h = Some p \<or> p = call_at h \<or> p = send_at h" "mid h \<noteq> Some q" using p by blast
      show False
      proof (cases "mid h = Some p")
        case True
        then show False using above_middle[OF h(1) _ q] r by (simp add: v)
      next
        case False
        then have "mid h = Some q" using parent_not[OF h(1)] h(2) n e \<open>p \<notin> need\<close> by (simp add: v)
        then show False using h(3) by simp
      qed
    qed
  qed
  ultimately show ?thesis using v' by (auto simp: unmoved_def v cleared_def emptied_def parents_def)
qed

lemma delete_matches:
  assumes k: "k \<in> G" "mid k = Some sl" "caps k = Some (obj, rights, badge)"
  shows "v' = v \<or> v' = cleared (call_at k) v \<Longrightarrow> fst v' (call_at k) = Some NullCap
      \<Longrightarrow> matches ep spare need G call_at send_at mid v' (caps(k \<mapsto> (obj, rights AND NOT 4, badge)))"
    and "v' = v \<or> v' = cleared (send_at k) v \<Longrightarrow> fst v' (send_at k) = Some NullCap
      \<Longrightarrow> matches ep spare need G call_at send_at mid v' (caps(k \<mapsto> (obj, rights AND NOT 2, badge)))"
proof -
  have g: "sl \<in> spare" "badge \<noteq> 0" "middle_slot need sl (call_cap ep obj badge) v"
    "seat (call_cap ep obj badge) (may_call rights) sl (call_at k) v" "seat (send_cap ep obj badge) (may_write rights) sl (send_at k) v"
    using grant_shown[OF now k(1,2)] k(3) by auto
  have same: "mid = mid(k \<mapsto> sl)" using k(2) by auto
  have spares: "p \<in> spare" if "h \<in> G" "mid h = Some p" for h p using grant_shown[OF now that] by blast
  have moved: "unmoved need v v' p"
    if q: "q = call_at k \<or> q = send_at k" and v': "v' = v \<or> v' = cleared q v"
      and p: "p \<in> need \<or> p \<noteq> q \<and> (\<exists>h \<in> G. mid h = Some p \<or> p = call_at h \<or> p = send_at h)" for p q
  proof (rule clear_others[OF _ v'])
    show "q \<in> S" using q k(1) inside by blast
    have "mid h \<noteq> Some q" if "h \<in> G" for h using q spares[OF that] place_facts(5,6)[OF k(1) k(1)] by blast
    then show "p \<in> need \<or> (\<exists>h \<in> G. (mid h = Some p \<or> p = call_at h \<or> p = send_at h) \<and> mid h \<noteq> Some q \<and> p \<noteq> q)" using p by blast
  qed
  have other: "p \<in> need \<or> p \<noteq> q \<and> (\<exists>h \<in> G. mid h = Some p \<or> p = call_at h \<or> p = send_at h)"
    if at: "q = call_at k \<or> q = send_at k" and place: "p \<in> need \<or> (\<exists>h \<in> G. h \<noteq> k \<and> (mid h = Some p \<or> p = call_at h \<or> p = send_at h))" for p q
  proof (cases "p \<in> need")
    case False
    then obtain h where h: "h \<in> G" "h \<noteq> k" "mid h = Some p \<or> p = call_at h \<or> p = send_at h" using place by blast
    have "p \<noteq> q" using h(3)
    proof (elim disjE)
      assume "mid h = Some p"
      then have "p \<in> spare" by (rule spares[OF h(1)])
      then show ?thesis using place_facts(5,6)[OF k(1) k(1), of p] at by auto
    next
      assume "p = call_at h"
      then show ?thesis using place_facts(1,3)[OF h(1) k(1)] h(2) at by auto
    next
      assume "p = send_at h"
      then show ?thesis using place_facts(2,4)[OF h(1) k(1)] h(2) at by auto
    qed
    then show ?thesis using h by blast
  qed simp
  have mine: "middle_slot need sl (call_cap ep obj badge) v'" "q' \<noteq> q \<Longrightarrow> seat (EndpointCap x y z) f sl q' v \<Longrightarrow> seat (EndpointCap x y z) f sl q' v'"
    if q: "q = call_at k \<or> q = send_at k" "v' = v \<or> v' = cleared q v" "q' = call_at k \<or> q' = send_at k" for q q' x y z f
  proof -
    have "sl \<noteq> q" using q(1) place_facts(5,6)[OF k(1) k(1) g(1)] by blast
    then have "unmoved need v v' sl" using moved[OF q(1,2)] k(1,2) by blast
    moreover have "unmoved need v v' e" if "e \<in> need" for e using moved[OF q(1,2)] that by blast
    ultimately show "middle_slot need sl (call_cap ep obj badge) v'"
      using g(3) unfolding middle_slot_def unmoved_def by (auto simp: call_cap_def)
    assume s: "q' \<noteq> q" "seat (EndpointCap x y z) f sl q' v"
    have "unmoved need v v' q'" using moved[OF q(1,2)] q(3) s(1) k(1) by blast
    then show "seat (EndpointCap x y z) f sl q' v'"
      using s(2) unfolding seat_def unmoved_def by (auto split: if_splits)
  qed
  note p = place_facts(3,4)[OF k(1) k(1)]
  show "matches ep spare need G call_at send_at mid v' (caps(k \<mapsto> (obj, rights AND NOT 4, badge)))"
    if v': "v' = v \<or> v' = cleared (call_at k) v" and e: "fst v' (call_at k) = Some NullCap"
  proof (subst same, rule change_one[OF k(1)])
    show "unmoved need v v' p" if "p \<in> need \<or> (\<exists>h \<in> G. h \<noteq> k \<and> (mid h = Some p \<or> p = call_at h \<or> p = send_at h))" for p
      by (rule moved[OF _ v' other[OF _ that]]) simp_all
    have z: "((rights AND NOT 4) AND 4 \<noteq> 0) = False" "((rights AND NOT 4) AND 2 \<noteq> 0) = (rights AND 2 \<noteq> 0)"
      using more_rights[of rights] by blast+
    have a: "seat (call_cap ep obj badge) False sl (call_at k) v'" using e by (simp add: seat_def)
    have b: "seat (send_cap ep obj badge) (may_write rights) sl (send_at k) v'"
      unfolding send_cap_def by (rule mine(2)[OF _ v']) (use g(5) p in \<open>simp_all add: send_cap_def\<close>)
    have c: "middle_slot need sl (call_cap ep obj badge) v'" by (rule mine(1)[OF _ v', of "call_at k"]) simp_all
    show "shows_grant ep spare need (Some sl) (call_at k) (send_at k) v' (Some (obj, rights AND NOT 4, badge))"
      unfolding shows_grant.simps z using g(1,2) a b c by blast
  qed (use one_middle[OF k(1) _ k(2)] in auto)
  show "matches ep spare need G call_at send_at mid v' (caps(k \<mapsto> (obj, rights AND NOT 2, badge)))"
    if v': "v' = v \<or> v' = cleared (send_at k) v" and e: "fst v' (send_at k) = Some NullCap"
  proof (subst same, rule change_one[OF k(1)])
    show "unmoved need v v' p" if "p \<in> need \<or> (\<exists>h \<in> G. h \<noteq> k \<and> (mid h = Some p \<or> p = call_at h \<or> p = send_at h))" for p
      by (rule moved[OF _ v' other[OF _ that]]) simp_all
    have z: "((rights AND NOT 2) AND 2 \<noteq> 0) = False" "((rights AND NOT 2) AND 4 \<noteq> 0) = (rights AND 4 \<noteq> 0)"
      using more_rights[of rights] by blast+
    have a: "seat (send_cap ep obj badge) False sl (send_at k) v'" using e by (simp add: seat_def)
    have b: "seat (call_cap ep obj badge) (may_call rights) sl (call_at k) v'"
      unfolding call_cap_def by (rule mine(2)[OF _ v']) (use g(4) p in \<open>simp_all add: call_cap_def\<close>)
    have c: "middle_slot need sl (call_cap ep obj badge) v'" by (rule mine(1)[OF _ v', of "send_at k"]) simp_all
    show "shows_grant ep spare need (Some sl) (call_at k) (send_at k) v' (Some (obj, rights AND NOT 2, badge))"
      unfolding shows_grant.simps z using g(1,2) a b c by blast
  qed (use one_middle[OF k(1) _ k(2)] in auto)
qed

text \<open>When the holder's slots are empty, deleting the middle slot ends the grant.\<close>

lemma delete_middle_matches:
  assumes k: "k \<in> G" "mid k = Some sl" "caps k = Some (obj, rights, badge)" "\<not> may_call rights" "\<not> may_write rights"
    and v': "v' = v \<or> v' = cleared sl v"
  shows "matches ep spare need G call_at send_at (mid(k := None)) v' (caps(k := None))"
proof (rule change_one[OF k(1)])
  have g: "sl \<in> spare" "seat (call_cap ep obj badge) False sl (call_at k) v" "seat (send_cap ep obj badge) False sl (send_at k) v"
    using grant_shown[OF now k(1,2)] k(3-5) by auto
  have sl: "sl \<in> S" using g(1) inside(1) by blast
  show "unmoved need v v' p" if p: "p \<in> need \<or> (\<exists>h \<in> G. h \<noteq> k \<and> (mid h = Some p \<or> p = call_at h \<or> p = send_at h))" for p
  proof (rule clear_others[OF sl v'])
    show "p \<in> need \<or> (\<exists>h \<in> G. (mid h = Some p \<or> p = call_at h \<or> p = send_at h) \<and> mid h \<noteq> Some sl \<and> p \<noteq> sl)"
      using p one_middle[OF k(1) _ k(2)] place_facts(5,6)[OF _ k(1) g(1)] by metis
  qed
  have "call_at k \<noteq> sl" "send_at k \<noteq> sl" using place_facts(5,6)[OF k(1) k(1) g(1)] by blast+
  then have "fst v' (call_at k) = Some NullCap" "fst v' (send_at k) = Some NullCap"
    using v' g(2,3) by (cases v; auto simp: seat_def cleared_def)+
  then show "shows_grant ep spare need None (call_at k) (send_at k) v' None" by simp
qed simp

end

section \<open>Calls one after another\<close>

text \<open>
  \<open>call_step c\<close> is a step of the monitor in which it enters the kernel with the call \<open>c\<close>. The other
  steps are as in \<open>other_step\<close>: the untrusted parties run, the monitor computes or makes calls that
  change no slot, and interrupts arrive.

  \<open>does c ok\<close> is all that happens from before the call until after its answer. The kernel may stop
  a call halfway, and then the thread makes the same call again. Its registers show that, since they
  still hold the word about the message, and not an answer. \<open>ok\<close> says whether the answer is zero,
  which is \<open>seL4_NoError\<close>. \<open>runs\<close> is the same for a list of calls with their outcomes.
\<close>

definition call_step :: "'a PAS \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> kernel_call
    \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "call_step aag use mt c = {(((tc, s), m, e), g'). (((tc, s), m, e), g') \<in> planned_step aag use mt
     \<and> m = KernelMode \<and> e = Some (call_event c) \<and> listed use c
     \<and> (\<forall>r s1. (r, s1) \<in> fst (save_registers tc (cur_thread s) s) \<longrightarrow> carries c s1)}"

definition asked_word :: "kernel_call \<Rightarrow> machine_word" where
  "asked_word c = (case sends c of (address, kind, caps, args) \<Rightarrow> message_word kind caps args)"

abbreviation answer_is :: "obj_ref \<Rightarrow> machine_word \<Rightarrow> det_state global_state \<Rightarrow> bool" where
  "answer_is mt w g \<equiv> answered mt w (snd (fst g))"

definition does :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> kernel_call \<Rightarrow> bool
    \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "does aag U use mt c ok =
     (other_step aag U use mt \<union> {(g, g') \<in> call_step aag use mt c. answer_is mt (asked_word c) g'})\<^sup>*
     O {(g, g') \<in> call_step aag use mt c. if ok then answer_is mt 0 g'
          else \<not> answer_is mt 0 g' \<and> \<not> answer_is mt (asked_word c) g'}
     O (other_step aag U use mt)\<^sup>*"

primrec runs :: "'a PAS \<Rightarrow> 'a set \<Rightarrow> (cptr \<Rightarrow> slot_use) \<Rightarrow> obj_ref \<Rightarrow> (kernel_call \<times> bool) list
    \<Rightarrow> (det_state global_state \<times> det_state global_state) set" where
  "runs aag U use mt [] = (other_step aag U use mt)\<^sup>*"
| "runs aag U use mt (x # xs) = does aag U use mt (fst x) (snd x) O runs aag U use mt xs"

abbreviation all_work :: "kernel_call list \<Rightarrow> (kernel_call \<times> bool) list" where
  "all_work \<equiv> map (\<lambda>c. (c, True))"

text \<open>What holds before a call and after each interrupted try, and what the answer then means.\<close>

lemma does_cases:
  assumes d: "(g, g') \<in> does aag U use mt c ok" and start: "P g" and word: "asked_word c \<noteq> 0"
    and other: "\<And>x y. (x, y) \<in> other_step aag U use mt \<Longrightarrow> P x \<Longrightarrow> P y"
      "\<And>x y. (x, y) \<in> other_step aag U use mt \<Longrightarrow> Q x \<Longrightarrow> Q y"
    and call: "\<And>x y. (x, y) \<in> call_step aag use mt c \<Longrightarrow> P x \<Longrightarrow> if answer_is mt 0 y then Q y else P y"
  shows "if ok then Q g' else P g'"
    and "(\<And>x y. (x, y) \<in> call_step aag use mt c \<Longrightarrow> P x \<Longrightarrow> answer_is mt 0 y \<or> answer_is mt (asked_word c) y) \<Longrightarrow> ok"
proof -
  obtain h h' where h: "(g, h) \<in> (other_step aag U use mt \<union> {(g, g') \<in> call_step aag use mt c. answer_is mt (asked_word c) g'})\<^sup>*"
      "(h, h') \<in> call_step aag use mt c" "if ok then answer_is mt 0 h' else \<not> answer_is mt 0 h' \<and> \<not> answer_is mt (asked_word c) h'"
      "(h', g') \<in> (other_step aag U use mt)\<^sup>*"
    using d unfolding does_def by auto
  from h(1) have p: "P h"
  proof (induct rule: rtrancl_induct)
    case (step x y)
    from step(2) show ?case
    proof
      assume "(x, y) \<in> {(g, g') \<in> call_step aag use mt c. answer_is mt (asked_word c) g'}"
      then have y: "(x, y) \<in> call_step aag use mt c" "answer_is mt (asked_word c) y" by auto
      then have "\<not> answer_is mt 0 y" using one_answer word by blast
      then show ?thesis using call[OF y(1) step(3)] by simp
    qed (rule other(1)[OF _ step(3)])
  qed (rule start)
  have after: "R g'" if "R h'" "\<And>x y. (x, y) \<in> other_step aag U use mt \<Longrightarrow> R x \<Longrightarrow> R y" for R
    using h(4) by (induct rule: rtrancl_induct) (use that in blast)+
  show "if ok then Q g' else P g'"
    using call[OF h(2) p] h(3) after[of Q] after[of P] other by (cases ok) simp_all
  assume "\<And>x y. (x, y) \<in> call_step aag use mt c \<Longrightarrow> P x \<Longrightarrow> answer_is mt 0 y \<or> answer_is mt (asked_word c) y"
  from this[OF h(2) p] show ok using h(3) by (cases ok) auto
qed

lemma word_not_zero:
  assumes "sends c = (address, kind, caps, args)" "kind \<in> {17, 18, 20, 21}" "length args \<le> 6" "length caps \<le> 1"
  shows "asked_word c \<noteq> 0"
proof -
  have "(kind :: machine_word) < 2 ^ 6" "(of_nat (length caps) :: machine_word) < 2 ^ 2" "(of_nat (length args) :: machine_word) < 2 ^ 3"
    using assms(2) by auto
      (use assms(3,4) in \<open>auto simp: word_less_nat_alt unat_of_nat intro!: le_less_trans[OF mod_less_eq_dividend]\<close>)
  from message_fields(1)[OF this] show ?thesis using assms(1,2) by (auto simp: asked_word_def message_word_def word_or_zero)
qed

section \<open>The monitor's grants in seL4\<close>

text \<open>
  A grant has a key: a domain and one of the core's slots. They are numbered from 1
  to \<open>most\<close>, which is 64 in the C code. With a smaller number a small example meets the assumptions.
  \<open>node d\<close> is where the
  monitor holds the CNode of the domain \<open>d\<close>, whose object is \<open>cnode d\<close>. The slots for grants start
  there at \<open>first d\<close>. \<open>tool obj\<close> is where the monitor holds its own capability to the endpoint of
  the object \<open>obj\<close>. These are \<open>cspaces\<close> and \<open>endpoints\<close> in \<open>platform_sel4.c\<close>.
\<close>

type_synonym 'd key = "'d \<times> 32 word"

locale grant_slots_planned =
  fixes aag :: "'a PAS" and U :: "'a set" and use :: "cptr \<Rightarrow> slot_use" and cn :: obj_ref and bits :: nat and mt :: obj_ref
    and node :: "'d \<Rightarrow> cptr" and cnode :: "'d \<Rightarrow> obj_ref" and first :: "'d \<Rightarrow> 64 word" and depth :: "'d \<Rightarrow> 8 word"
    and tool :: "32 word \<Rightarrow> cptr" and ep :: "32 word \<Rightarrow> obj_ref" and tools :: "32 word set" and most :: "64 word"
  assumes some: "U \<noteq> {}"
    and nodes: "\<And>d. use (node d) = DomainCNode (first d) (depth d)" and own_node: "inj cnode"
    and room: "\<And>d. unat (first d) + 2 * unat most < 2 ^ unat (depth d) \<and> unat (depth d) \<le> 64" and most: "most \<le> 64"
    and tool: "\<And>obj. obj \<in> tools \<Longrightarrow> use (tool obj) = Endpoint"
begin

definition keys :: "'d key set" where "keys = {(d, sl). 1 \<le> unat sl \<and> unat sl \<le> unat most}"

definition call_slot :: "'d key \<Rightarrow> cslot_ptr" where
  "call_slot = (\<lambda>(d, sl). (cnode d, place (unat (depth d)) (first d + ucast sl)))"

definition send_slot :: "'d key \<Rightarrow> cslot_ptr" where
  "send_slot = (\<lambda>(d, sl). (cnode d, place (unat (depth d)) (first d + most + ucast sl)))"

abbreviation own_slot :: "cptr \<Rightarrow> cslot_ptr" where "own_slot p \<equiv> (cn, place bits p)"

definition spares :: "cslot_ptr set" where "spares = own_slot ` {p. use p = Spare}"

text \<open>
  \<open>in_place g middle caps\<close> says that the machine's state \<open>g\<close> shows the grants \<open>caps\<close>. \<open>middle\<close> is
  \<open>intermediates\<close> in the C code: the monitor's spare slot that each grant uses.
\<close>

definition nodes_held :: "(cslot_ptr \<Rightarrow> cap option) \<Rightarrow> bool" where
  "nodes_held C \<longleftrightarrow> (\<forall>d. C (own_slot (node d)) = Some (CNodeCap (cnode d) (unat (depth d)) []))"

definition tools_held :: "(cslot_ptr \<Rightarrow> cap option) \<Rightarrow> bool" where
  "tools_held C \<longleftrightarrow> (\<forall>obj \<in> tools. \<exists>R. C (own_slot (tool obj)) = Some (EndpointCap (ep obj) 0 R) \<and> {AllowWrite, AllowGrantReply} \<subseteq> R)"

definition in_place :: "det_state global_state \<Rightarrow> ('d key \<Rightarrow> cptr option) \<Rightarrow> ('d key \<Rightarrow> grant option) \<Rightarrow> bool" where
  "in_place g middle caps \<longleftrightarrow> may_go_on aag U g \<and> on_plan aag U use cn bits mt (snd (fst g))
     \<and> grants_apart aag U use cn bits (snd (fst g))
     \<and> nodes_held (caps_of_state (snd (fst g))) \<and> tools_held (caps_of_state (snd (fst g)))
     \<and> (\<forall>k p. middle k = Some p \<longrightarrow> use p = Spare)
     \<and> matches ep spares (needed use cn bits) keys call_slot send_slot (\<lambda>k. map_option own_slot (middle k))
         (view (snd (fst g))) caps"

lemma slot_number:
  assumes "(d, sl) \<in> keys"
  shows "unat (first d + ucast sl) = unat (first d) + unat sl" "unat (first d + most + ucast sl) = unat (first d) + unat most + unat sl"
    and "for_grants (first d) (first d + ucast sl)" "for_grants (first d) (first d + most + ucast sl)"
    and "1 \<le> unat sl" "unat sl \<le> unat most"
proof -
  show s: "1 \<le> unat sl" "unat sl \<le> unat most" using assms by (auto simp: keys_def)
  have m: "unat most \<le> 64" using most by (simp add: word_le_nat_alt)
  have u: "unat (ucast sl :: machine_word) = unat sl" by (simp add: unat_ucast_up_simp)
  have small: "unat (first d) + 2 * unat most < 2 ^ 64"
    using room[of d] power_increasing[of "unat (depth d)" 64 "2 :: nat"] by linarith
  have p: "unat (most + ucast sl) = unat most + unat sl"
    using s u m by (simp add: unat_word_ariths)
  show "unat (first d + ucast sl) = unat (first d) + unat sl"
    using small s u by (simp add: unat_word_ariths)
  have "unat (first d + (most + ucast sl)) = unat (first d) + (unat most + unat sl)"
    using small s p by (simp only: unat_word_ariths p) simp
  then show "unat (first d + most + ucast sl) = unat (first d) + unat most + unat sl" by (simp add: add.assoc)
  show "for_grants (first d) (first d + ucast sl)" "for_grants (first d) (first d + most + ucast sl)"
    using s u p m by (simp_all add: for_grants_def word_le_nat_alt add.assoc)
qed

lemma same_place:
  assumes "place n p = place n q" "unat p < 2 ^ n" "unat q < 2 ^ n" "n \<le> 64" shows "p = q"
proof (cases "n = 64")
  case True
  then show ?thesis using assms(1) by (simp add: place_def)
next
  case False
  then have n: "n < 64" using assms(4) by simp
  have "x < 2 ^ n" if "unat x < 2 ^ n" for x :: machine_word using that n by (simp add: word_less_nat_alt)
  then show ?thesis using place_inj[OF _ _ n assms(1)] assms(2,3) by blast
qed

context
  fixes g middle caps
  assumes here: "in_place g middle caps"
begin

private abbreviation (input) "s \<equiv> snd (fst g)"
private abbreviation (input) "N \<equiv> needed use cn bits \<union> grant_slots use cn bits s"
private abbreviation (input) "S \<equiv> taken aag U use cn bits s"

lemma here_plan: "may_go_on aag U g" "on_plan aag U use cn bits mt s" "grants_apart aag U use cn bits s"
    "nodes_held (caps_of_state s)" "tools_held (caps_of_state s)" "middle k = Some p \<Longrightarrow> use p = Spare"
    "matches ep spares (needed use cn bits) keys call_slot send_slot (\<lambda>k. map_option own_slot (middle k)) (view s) caps"
  using here unfolding in_place_def by blast+

lemma here_sets: "spares \<subseteq> S" "call_slot ` keys \<subseteq> S" "send_slot ` keys \<subseteq> S"
    "apart (needed use cn bits) S (parents (fst (snd (view s))))"
    "spares \<subseteq> grant_slots use cn bits s" "call_slot ` keys \<subseteq> grant_slots use cn bits s" "send_slot ` keys \<subseteq> grant_slots use cn bits s"
    "obj \<in> tools \<Longrightarrow> own_slot (tool obj) \<in> needed use cn bits" "\<And>d. cnode d \<noteq> cn"
proof -
  have held: "caps_of_state s (own_slot (node d)) = Some (CNodeCap (cnode d) (unat (depth d)) [])" for d
    using here_plan(4) by (simp add: nodes_held_def)
  have dom: "cnode d \<in> domain_cnodes use cn bits s" for d
    unfolding domain_cnodes_def using held nodes by blast
  then have lab: "pasObjectAbs aag (cnode d) \<in> U" for d using here_plan(2) unfolding on_plan_def by blast
  have "pasObjectAbs aag cn \<notin> U" using here_plan(2) unfolding on_plan_def slots_planned_def by blast
  then show "\<And>d. cnode d \<noteq> cn" using lab by metis
  show "spares \<subseteq> S" by (auto simp: spares_def taken_def)
  show "call_slot ` keys \<subseteq> S" "send_slot ` keys \<subseteq> S" using lab by (auto simp: call_slot_def send_slot_def taken_def)
  show "apart (needed use cn bits) S (parents (fst (snd (view s))))" using here_plan(2) by (simp add: on_plan_def view_def)
  show "spares \<subseteq> grant_slots use cn bits s" by (auto simp: spares_def grant_slots_def changing_slot_def)
  show "call_slot ` keys \<subseteq> grant_slots use cn bits s" "send_slot ` keys \<subseteq> grant_slots use cn bits s"
    unfolding grant_slots_def changing_slot_def call_slot_def send_slot_def using held nodes slot_number(3,4) by fast+
  show "obj \<in> tools \<Longrightarrow> own_slot (tool obj) \<in> needed use cn bits" using tool by (auto simp: needed_def)
qed

lemma here_separate: "separate spares (needed use cn bits) keys call_slot send_slot"
proof -
  have eq: "d = d' \<and> x = y" if "(cnode d, place (unat (depth d)) x) = (cnode d', place (unat (depth d')) y)"
      "unat x \<le> unat (first d) + 2 * unat most" "unat y \<le> unat (first d') + 2 * unat most" for d d' x y
  proof -
    have d: "d = d'" using that(1) own_node by (auto dest: injD)
    then show ?thesis using same_place[of "unat (depth d)" x y] that room[of d] by auto
  qed
  have a: "d = d' \<and> sl = sl'" if k: "(d, sl) \<in> keys" "(d', sl') \<in> keys" and e: "call_slot (d, sl) = call_slot (d', sl')" for d d' sl sl'
  proof -
    note n = slot_number[OF k(1)] slot_number[OF k(2)]
    have "d = d' \<and> first d + ucast sl = first d' + ucast sl'"
      by (rule eq) (use e n in \<open>simp_all add: call_slot_def\<close>)
    then show ?thesis using n(1,7) by (metis add_left_cancel word_unat_eq_iff)
  qed
  have b: "d = d' \<and> sl = sl'" if k: "(d, sl) \<in> keys" "(d', sl') \<in> keys" and e: "send_slot (d, sl) = send_slot (d', sl')" for d d' sl sl'
  proof -
    note n = slot_number[OF k(1)] slot_number[OF k(2)]
    have "d = d' \<and> first d + most + ucast sl = first d' + most + ucast sl'"
      by (rule eq) (use e n in \<open>simp_all add: send_slot_def\<close>)
    then show ?thesis using n(2,8) by (metis add_left_cancel word_unat_eq_iff)
  qed
  have c: False if k: "(d, sl) \<in> keys" "(d', sl') \<in> keys" and e: "call_slot (d, sl) = send_slot (d', sl')" for d d' sl sl'
  proof -
    note n = slot_number[OF k(1)] slot_number[OF k(2)]
    have x: "d = d' \<and> first d + ucast sl = first d' + most + ucast sl'"
      by (rule eq) (use e n in \<open>simp_all add: send_slot_def call_slot_def\<close>)
    have "unat (first d + ucast sl) = unat (first d' + most + ucast sl')" by (rule arg_cong[where f=unat, OF conjunct2[OF x]])
    moreover have "d = d'" using x ..
    ultimately show False using n(1,6,8,11) by simp
  qed
  have "x \<notin> needed use cn bits" if "x \<in> S" for x using here_sets(4) that unfolding apart_def by blast
  moreover have "call_slot k \<notin> spares" "send_slot k \<notin> spares" for k
    using here_sets(9) by (auto simp: spares_def call_slot_def send_slot_def split: prod.splits)
  ultimately have "(call_slot ` keys \<union> send_slot ` keys) \<inter> (spares \<union> needed use cn bits) = {}" using here_sets(2,3) by blast
  moreover have "inj_on call_slot keys" "inj_on send_slot keys" by (rule inj_onI; use a b in force)+
  moreover have "call_slot ` keys \<inter> send_slot ` keys = {}" using c by force
  ultimately show ?thesis unfolding separate_def by blast
qed

lemmas here_view = here_separate here_plan(7) here_sets(4,1,2,3)

lemma one_step:
  "(g, g') \<in> call_step aag use mt c \<Longrightarrow> (g, g') \<in> untrusted_step aag U \<union> planned_step aag use mt"
  "(g, g') \<in> other_step aag U use mt \<Longrightarrow> (g, g') \<in> untrusted_step aag U \<union> planned_step aag use mt"
  using quiet_step_planned[of aag use mt] unfolding call_step_def by auto

lemma still_in_place:
  assumes step: "(g, g') \<in> untrusted_step aag U \<union> planned_step aag use mt"
    and apart: "apart N (S - grant_slots use cn bits s) (cdt (snd (fst g')))"
    and taken: "taken aag U use cn bits (snd (fst g')) \<subseteq> S"
    and tools: "\<And>p. p \<in> needed use cn bits \<Longrightarrow> caps_of_state (snd (fst g')) p = caps_of_state s p"
    and middle: "\<And>k p. middle' k = Some p \<Longrightarrow> use p = Spare"
    and shown: "matches ep spares (needed use cn bits) keys call_slot send_slot (\<lambda>k. map_option own_slot (middle' k)) (view (snd (fst g'))) caps'"
  shows "in_place g' middle' caps'"
proof -
  note n = step_nodes[OF step here_plan(1,2) some]
  have "may_go_on aag U g' \<and> on_plan aag U use cn bits mt (snd (fst g'))"
    by (rule planned_run_keeps_plan[OF _ here_plan(1,2) some]) (use step in blast)
  moreover have "grants_apart aag U use cn bits (snd (fst g'))"
    unfolding grants_apart_def n(1) by (rule apart_subset[OF apart]) (use taken in blast)
  moreover have "nodes_held (caps_of_state (snd (fst g')))" using here_plan(4) n(2) by (simp add: nodes_held_def)
  moreover have "tools_held (caps_of_state (snd (fst g')))"
    using here_plan(5) tools here_sets(8) by (simp add: tools_held_def)
  ultimately show ?thesis unfolding in_place_def using middle shown by blast
qed

lemma other_in_place:
  assumes step: "(g, g') \<in> other_step aag U use mt" shows "in_place g' middle caps"
proof -
  note same = other_step_same_grants[OF step here_plan(1,2) some here_plan(3), unfolded same_grants_def]
  show ?thesis
  proof (rule still_in_place[OF one_step(2)[OF step]])
    show "matches ep spares (needed use cn bits) keys call_slot send_slot (\<lambda>k. map_option own_slot (middle k)) (view (snd (fst g'))) caps"
      by (rule same_matches[OF here_plan(7)]) (use same here_sets(5-7) in \<open>auto simp: unmoved_def view_def\<close>)
  qed (use same here_plan(6) in blast)+
qed

lemma call_enters:
  assumes "(g, g') \<in> call_step aag use mt c"
  obtains s1 r u where "u \<in> U" "view s1 = view s" "may_run aag U s1" "on_plan aag U use cn bits mt s1"
    "(r, snd (fst g')) \<in> fst (call_kernel (call_event c) s1)" "ct_running s1" "cur_thread s1 = mt"
    "no_vcpu_active (arch_state s1)" "listed use c" "carries c s1"
proof -
  obtain tc s0 m e tc' s' m' e' where g: "g = ((tc, s0), m, e)" "g' = ((tc', s'), m', e')" by (metis prod.exhaust)
  obtain u where u: "u \<in> U" using some by blast
  have ok: "may_run aag U s0" and plan: "on_plan aag U use cn bits mt s0" using here_plan(1,2) g by simp_all
  have c: "m = KernelMode" "e = Some (call_event c)" "listed use c"
      "\<And>r s1. (r, s1) \<in> fst (save_registers tc (cur_thread s0) s0) \<Longrightarrow> carries c s1"
      "(((tc, s0), m, e), ((tc', s'), m', e')) \<in> planned_step aag use mt"
    using assms unfolding g call_step_def by auto
  obtain uop where uop: "(((tc, s0), m, e), ((tc', s'), m', e')) \<in> Step (ADT_A uop) ()"
    and mt: "ct_running s0 \<Longrightarrow> cur_thread s0 = mt"
    and entry: "\<And>r s1. (r, s1) \<in> fst (save_registers tc (cur_thread s0) s0) \<Longrightarrow> no_vcpu_active (arch_state s1)"
    using c(5) unfolding planned_step_def using c(1,2) by auto
  have event: "call_event c \<noteq> event.Interrupt" by (cases c) simp_all
  then have r: "ct_running s0" using here_plan(1) g c(1,2) by simp
  have "(tc', s') \<in> fst (kernel_entry (call_event c) tc s0)"
    using uop c(1,2) by (auto simp: ADT_A_def global_automaton_def kernel_call_A_def)
  from entry_split[OF this] obtain r1 s1 r2 where e: "(r1, s1) \<in> fst (save_registers tc (cur_thread s0) s0)"
      "(r2, s') \<in> fst (call_kernel (call_event c) s1)" by blast
  note saved = saved_may_run[OF ok u e(1)]
  show thesis
    by (rule that[OF u _ _ saved_on_plan[OF plan ok u e(1)] _ _ _ entry[OF e(1)] c(3) c(4)[OF e(1)]])
       (use saved_view[OF e(1)] saved e(2) r mt g in simp_all)
qed

text \<open>A call to copy or mint either fills an empty slot, or is refused and changes nothing.\<close>

lemma insert_step:
  assumes step: "(g, g') \<in> call_step aag use mt c" and c: "call_event c = SyscallEvent SysCall" "has_message c" "c \<noteq> Yield"
    and cap: "caps_of_state s (own_slot (fst (sends c))) = Some target"
    and dec: "\<And>st. caps_of_state st = caps_of_state s \<Longrightarrow> caps_of_state st (own_slot own_cnode) = Some (own_cspace cn bits)
      \<Longrightarrow> 0 < bits \<Longrightarrow> bits < 64
      \<Longrightarrow> decodes_to c target (own_slot (fst (sends c))) (found_at st cn bits) st (\<lambda>j. j = InvokeCNode (InsertCall new src dest))"
    and src: "caps_of_state s src = Some (EndpointCap x b R)" "src \<in> N" and dest: "dest \<in> grant_slots use cn bits s"
    and yes: "caps_of_state s dest = Some NullCap
      \<Longrightarrow> matches ep spares (needed use cn bits) keys call_slot send_slot (\<lambda>k. map_option own_slot (middle' k)) (inserted new src dest (view s)) caps'"
    and middle: "\<And>k p. middle' k = Some p \<Longrightarrow> use p = Spare"
  shows "if answer_is mt 0 g' then in_place g' middle' caps' else in_place g' middle caps"
proof -
  let ?s = "snd (fst g')"
  from call_enters[OF step] obtain s1 r u where e: "u \<in> U" "view s1 = view s" "may_run aag U s1" "on_plan aag U use cn bits mt s1"
    "(r, ?s) \<in> fst (call_kernel (call_event c) s1)" "ct_running s1" "cur_thread s1 = mt"
    "no_vcpu_active (arch_state s1)" "listed use c" "carries c s1" .
  have v: "caps_of_state s1 = caps_of_state s" "links s1 = links s" using e(2) by (simp_all add: view_def)
  note f = entry_facts[OF e(1,3,4,5,6,7,8,9,10)]
  note asks = asks_what_decodes[OF f(6) e(9,10) c(2,3) f(7) cap[folded v(1)] dec[OF v(1) f(12,8,9)]]
  note result = insert_call[OF e(1,3,4,5,6,7,8,9,10) c(1) asks src(1)[folded v(1)], unfolded v(1) e(2)]
  have dest': "dest \<notin> needed use cn bits" "dest \<in> N"
  proof -
    have o: "fst dest = cn \<or> fst dest \<in> domain_cnodes use cn bits s" "dest \<in> S"
      using dest here_plan(2) unfolding grant_slots_def changing_slot_def on_plan_def taken_def domain_cnodes_def by fastforce+
    show "dest \<notin> needed use cn bits" using here_sets(4) o(2) unfolding apart_def by blast
  qed (use dest in blast)
  have ap: "apart N (S - grant_slots use cn bits s) (cdt s)" using here_plan(3) unfolding grants_apart_def .
  show ?thesis
  proof (cases "answer_is mt 0 g'")
    case True
    then have w: "caps_of_state s dest = Some NullCap" "view ?s = inserted new src dest (view s)" using result by simp_all
    obtain w1 where l: "links ?s = (links s)(dest := w1)" "fst w1 = Some src \<or> fst w1 = cdt s src"
        "caps_of_state ?s = (caps_of_state s)(dest \<mapsto> new)" "(\<lambda>p. tcb_at p ?s) = (\<lambda>p. tcb_at p s)"
      using w(2) by (auto simp: view_def inserted_def links_def)
    have "cdt ?s = (cdt s)(dest := fst w1)" using arg_cong[OF l(1), of parents] by simp
    then have "apart N (S - grant_slots use cn bits s) (cdt ?s)" using apart_hang[OF ap dest'(2) src(2) l(2)] by simp
    then have "in_place g' middle' caps'"
      by (rule still_in_place[OF one_step(1)[OF step]])
         (use same_threads_taken[OF l(4), of aag U use cn bits] l(3) dest'(1) yes[OF w(1)] w(2) middle in auto)
    then show ?thesis using True by simp
  next
    case False
    then have w: "view ?s = view s" using result by simp
    then have l: "cdt ?s = cdt s" "caps_of_state ?s = caps_of_state s" "(\<lambda>p. tcb_at p ?s) = (\<lambda>p. tcb_at p s)"
      by (simp_all add: view_def) (metis parents_links)
    have "in_place g' middle caps"
      by (rule still_in_place[OF one_step(1)[OF step]])
         (use same_threads_taken[OF l(3), of aag U use cn bits] l(1,2) ap here_plan(6,7) w in auto)
    then show ?thesis using False by simp
  qed
qed

text \<open>A call to delete always answers zero, and empties the slot.\<close>

lemma delete_step:
  assumes step: "(g, g') \<in> call_step aag use mt c" and c: "c = Delete p i d"
    and cap: "caps_of_state s (own_slot p) = Some (CNodeCap x n h)" "p < 2 ^ bits"
    and size: "length h + n = unat d" "0 < n" "unat d \<le> 64" "h = replicate (length h) False" "i < 2 ^ n \<or> h = []"
    and slot: "slot = (x, place n i)" "slot \<in> grant_slots use cn bits s"
    and yes: "\<And>v'. v' = view s \<or> v' = cleared slot (view s) \<Longrightarrow> fst v' slot = Some NullCap
      \<Longrightarrow> matches ep spares (needed use cn bits) keys call_slot send_slot (\<lambda>k. map_option own_slot (middle' k)) v' caps'"
    and middle: "\<And>k p. middle' k = Some p \<Longrightarrow> use p = Spare"
  shows "answer_is mt 0 g'" "in_place g' middle' caps'"
proof -
  let ?s = "snd (fst g')"
  from call_enters[OF step] obtain s1 r u where e: "u \<in> U" "view s1 = view s" "may_run aag U s1" "on_plan aag U use cn bits mt s1"
    "(r, ?s) \<in> fst (call_kernel (call_event c) s1)" "ct_running s1" "cur_thread s1 = mt"
    "no_vcpu_active (arch_state s1)" "listed use c" "carries c s1" .
  have v: "caps_of_state s1 = caps_of_state s" "links s1 = links s" using e(2) by (simp_all add: view_def)
  note f = entry_facts[OF e(1,3,4,5,6,7,8,9,10)]
  have m: "has_message c" "c \<noteq> Yield" "fst (sends c) = p" by (simp_all add: c has_message_def)
  note asks = asks_what_decodes[OF f(6) e(9,10) m(1,2) f(7), unfolded m(3) v(1), OF cap(1) decode_cnode_one(2)[OF size(1,2), of p i, folded c]]
  note refuses = one_slot_never_refused[OF f(10,7,8,9) cap(2) cap(1)[folded v(1)] size e(10) disjI1[OF c]]
  have channel: "cte_wp_at channel_cap slot s1"
    using changing_holds_channel[of aag U _ use cn bits mt s slot] here_plan(2) slot(2) v(1)
    by (auto simp: on_plan_def grant_slots_def cte_wp_at_caps_of_state)
  note result = delete_call[OF e(1,3,4,5,6,7,8,9,10) c asks(1) asks(2)[folded slot(1)] refuses channel, unfolded e(2)]
  show "answer_is mt 0 g'" by (rule result(1))
  have ap: "apart N (S - grant_slots use cn bits s) (cdt s)" using here_plan(3) unfolding grants_apart_def .
  have "slot \<in> S" using slot(2) here_plan(2) unfolding grant_slots_def changing_slot_def on_plan_def taken_def domain_cnodes_def by fastforce
  then have need: "slot \<notin> needed use cn bits" using here_sets(4) unfolding apart_def by blast
  have T: "(\<lambda>p. tcb_at p ?s) = (\<lambda>p. tcb_at p s)" using result(2) by (auto simp: view_def cleared_def)
  have same: "caps_of_state ?s q = caps_of_state s q" if "q \<in> needed use cn bits" for q
    using result(2) need that by (auto simp: view_def cleared_def)
  have "apart N (S - grant_slots use cn bits s) (cdt ?s)"
    using result(2)
  proof
    assume "view ?s = view s"
    then have "cdt ?s = cdt s" by (simp add: view_def) (metis parents_links)
    then show ?thesis using ap by simp
  next
    assume "view ?s = cleared slot (view s)"
    then have "links ?s = emptied slot (links s)" by (simp add: view_def cleared_def)
    then have "cdt ?s = parents (emptied slot (links s))" by (metis parents_links)
    then show ?thesis using apart_empty[of N _ "links s" slot] ap by simp
  qed
  have empty: "fst (view ?s) slot = Some NullCap" using result(3) by (simp add: view_def)
  show "in_place g' middle' caps'"
    by (rule still_in_place[OF one_step(1)[OF step] \<open>apart N _ (cdt ?s)\<close> _ same middle yes[OF result(2) empty]])
       (simp_all add: same_threads_taken[OF T, of aag U use cn bits])
qed

end

text \<open>
  A try to revoke the middle slot leaves the holder with some of its rights. If the call answers,
  nothing that was derived from the middle slot is left.
\<close>

lemma revoke_step:
  assumes here: "in_place g middle caps" and k: "k \<in> keys" "middle k = Some p" "caps k = Some (obj, rights, badge)"
    and step: "(g, g') \<in> call_step aag use mt (Revoke own_cnode p 64)"
  shows "\<exists>r. r AND NOT rights = 0 \<and> in_place g' middle (caps(k \<mapsto> (obj, r, badge)))
      \<and> (answer_is mt 0 g' \<longrightarrow> \<not> may_call r \<and> \<not> may_write r)"
    and "answer_is mt 0 g' \<or> answer_is mt (asked_word (Revoke own_cnode p 64)) g'"
    and "answer_is mt 0 g' \<Longrightarrow> descendants_of (own_slot p) (cdt (snd (fst g'))) = {}
      \<and> (\<forall>q \<in> descendants_of (own_slot p) (cdt (snd (fst g))). caps_of_state (snd (fst g')) q = Some NullCap)"
proof -
  let ?c = "Revoke own_cnode p 64" and ?s = "snd (fst g')" and ?slot = "own_slot p"
  let ?N = "needed use cn bits \<union> grant_slots use cn bits (snd (fst g))"
  let ?S = "taken aag U use cn bits (snd (fst g)) - grant_slots use cn bits (snd (fst g))"
  note plan = here_plan[OF here] and sets = here_sets[OF here]
  from call_enters[OF here step] obtain s1 r u where e: "u \<in> U" "view s1 = view (snd (fst g))" "may_run aag U s1" "on_plan aag U use cn bits mt s1"
    "(r, ?s) \<in> fst (call_kernel (call_event ?c) s1)" "ct_running s1" "cur_thread s1 = mt"
    "no_vcpu_active (arch_state s1)" "listed use ?c" "carries ?c s1" .
  have v: "caps_of_state s1 = caps_of_state (snd (fst g))" "links s1 = links (snd (fst g))" using e(2) by (simp_all add: view_def)
  have T1: "(\<lambda>p. tcb_at p s1) = (\<lambda>p. tcb_at p (snd (fst g)))" using e(2) by (simp add: view_def)
  note f = entry_facts[OF e(1,3,4,5,6,7,8,9,10)]
  have use: "use p = Spare" by (rule plan(6)[OF k(2)])
  then have p: "p < 2 ^ bits" using used_slot[OF f(6)] by blast
  have m: "has_message ?c" "?c \<noteq> Yield" "fst (sends ?c) = own_cnode" by (simp_all add: has_message_def)
  have size: "length (replicate (64 - bits) False) + bits = unat (64 :: 8 word)" "0 < bits" "unat (64 :: 8 word) \<le> 64"
      "replicate (64 - bits) False = replicate (length (replicate (64 - bits) False)) False"
      "p < 2 ^ bits \<or> replicate (64 - bits) False = []"
    using f(8,9) p by simp_all
  note cap = f(12)[unfolded own_cspace_def]
  note asks = asks_what_decodes[OF f(6) e(9,10) m(1,2) f(7), unfolded m(3), OF cap decode_cnode_one(1)[OF size(1,2)]]
  note refuses = one_slot_never_refused[OF f(10,7,8,9,11) cap size e(10) disjI2[OF refl]]
  have spare: "?slot \<in> spares" using use by (simp add: spares_def)
  have channel: "cte_wp_at channel_cap ?slot s1"
    using changing_holds_channel[of aag U _ use cn bits mt "snd (fst g)" ?slot] plan(2) spare sets(5) v(1)
    by (auto simp: on_plan_def grant_slots_def cte_wp_at_caps_of_state)
  have inv: "invs (snd (fst g))" using plan(1) by (cases "(aag, U, g)" rule: may_go_on.cases) (auto simp: may_run_def)
  have kept: "kept aag (channels aag U s1) {} ?N ?S s1 s1"
    unfolding e(2) by (rule grants_kept[OF plan(2) inv plan(3)])
  note result = revoke_call[OF e(1,3,4,5,6,7,8,9,10) refl asks refuses channel kept, unfolded e(2)]
  show "answer_is mt 0 g' \<or> answer_is mt (asked_word ?c) g'"
    using result by (auto simp: asked_word_def split: if_splits)
  have "\<exists>w. revoked ?slot (view (snd (fst g))) w
      \<and> (answer_is mt 0 g' \<longrightarrow> descendants_of ?slot (parents (fst (snd w))) = {} \<and> w = view ?s)
      \<and> (\<forall>q \<in> ?N. fst (view ?s) q = fst w q \<and> fst (snd (view ?s)) q = fst (snd w) q)
      \<and> apart ?N ?S (cdt ?s) \<and> snd (snd (view ?s)) = snd (snd (view (snd (fst g))))"
  proof (cases "answer_is mt 0 g'")
    case True
    then have w: "revoked ?slot (view (snd (fst g))) (view ?s)" "descendants_of ?slot (cdt ?s) = {}" using result by simp_all
    have "apart ?N ?S (cdt ?s)" using w(1) plan(3) unfolding grants_apart_def revoked_def view_def by simp
    then show ?thesis using w by (intro exI[of _ "view ?s"]) (simp add: view_def revoked_def)
  next
    case False
    then obtain w where w: "revoked ?slot (view (snd (fst g))) w" "kept_view aag (channels aag U s1) {} ?N ?S w (view ?s)"
      using result by auto
    obtain C m T where w': "w = (C, m, T)" by (cases w)
    have T: "T = (\<lambda>p. tcb_at p (snd (fst g)))" using w(1) by (simp add: w' revoked_def view_def)
    have "caps_of_state ?s q = C q \<and> links ?s q = m q" if q: "q \<in> ?N" for q
    proof -
      note o = grant_slot_owner[OF plan(2) inv q]
      have "watched T q" using o(2) by (simp add: watched_def T)
      moreover have "channel_cap x" if "C q = Some x" for x
        using w(1) o(1) that unfolding w' revoked_def view_def prod.case
        by (cases q, cases "q \<in> descendants_of ?slot (parents (links (snd (fst g))))") auto
      ultimately show ?thesis using kept_same[OF w(2)[unfolded w' view_def] q] by blast
    qed
    then show ?thesis using w False T unfolding w' by (intro exI[of _ w]) (simp add: w' view_def kept_view_def)
  qed
  then obtain w where w: "revoked ?slot (view (snd (fst g))) w"
      "answer_is mt 0 g' \<Longrightarrow> descendants_of ?slot (parents (fst (snd w))) = {} \<and> w = view ?s"
      "\<And>q. q \<in> ?N \<Longrightarrow> fst (view ?s) q = fst w q \<and> fst (snd (view ?s)) q = fst (snd w) q"
      "apart ?N ?S (cdt ?s)" "snd (snd (view ?s)) = snd (snd (view (snd (fst g))))" by blast
  show "descendants_of ?slot (cdt ?s) = {} \<and> (\<forall>q \<in> descendants_of ?slot (cdt (snd (fst g))). caps_of_state ?s q = Some NullCap)"
    if "answer_is mt 0 g'"
    using w(1) w(2)[OF that] by (auto simp: revoked_def view_def)
  have mid: "map_option own_slot (middle k) = Some ?slot" using k(2) by simp
  obtain r where r: "r AND NOT rights = 0"
      "descendants_of ?slot (parents (fst (snd w))) = {} \<longrightarrow> \<not> may_call r \<and> \<not> may_write r"
      "matches ep spares (needed use cn bits) keys call_slot send_slot (\<lambda>k. map_option own_slot (middle k)) w (caps(k \<mapsto> (obj, r, badge)))"
    using revoke_matches[OF here_view[OF here] k(1) mid k(3) w(1)] by blast
  have shown: "matches ep spares (needed use cn bits) keys call_slot send_slot (\<lambda>k. map_option own_slot (middle k)) (view ?s) (caps(k \<mapsto> (obj, r, badge)))"
  proof (rule same_matches[OF r(3)])
    fix p assume "p \<in> needed use cn bits \<union> spares \<union> call_slot ` keys \<union> send_slot ` keys"
    then have "p \<in> ?N" using sets(5-7) by blast
    from w(3)[OF this] show "unmoved (needed use cn bits) w (view ?s) p" by (simp add: unmoved_def)
  qed
  have need: "caps_of_state ?s q = caps_of_state (snd (fst g)) q" if q: "q \<in> needed use cn bits" for q
  proof -
    have "q \<notin> descendants_of ?slot (parents (links (snd (fst g))))"
      using sets(1,4) spare q unfolding apart_def view_def descendants_of_def by (auto dest: trancl_into_rtrancl)
    then have "fst w q = caps_of_state (snd (fst g)) q" using w(1) by (cases q; cases w) (simp add: revoked_def view_def)
    then show ?thesis using w(3)[of q] q by (simp add: view_def)
  qed
  have "taken aag U use cn bits ?s \<subseteq> taken aag U use cn bits (snd (fst g))"
    using same_threads_taken[of ?s "snd (fst g)" aag U use cn bits] w(5) by (simp add: view_def)
  then have at: "in_place g' middle (caps(k \<mapsto> (obj, r, badge)))"
    by (rule still_in_place[OF here one_step(1)[OF here step] w(4) _ _ _ shown]) (fact need, fact plan(6))
  show "\<exists>r. r AND NOT rights = 0 \<and> in_place g' middle (caps(k \<mapsto> (obj, r, badge)))
      \<and> (answer_is mt 0 g' \<longrightarrow> \<not> may_call r \<and> \<not> may_write r)"
    using r(1,2) w(2) at by blast
qed

end

section \<open>Install, revoke, narrow and cut off\<close>

context grant_slots_planned begin

lemma others_in_place: "(x, y) \<in> other_step aag U use mt \<Longrightarrow> in_place x middle caps \<Longrightarrow> in_place y middle caps"
  using other_in_place by blast

lemma run_in_place: "(g, g') \<in> (other_step aag U use mt)\<^sup>* \<Longrightarrow> in_place g middle caps \<Longrightarrow> in_place g' middle caps"
  by (induct rule: rtrancl_induct) (use others_in_place in blast)+

lemma same_rights_in_place:
  assumes "in_place g middle (caps(k \<mapsto> (obj, r, badge)))" "may_call r = may_call r'" "may_write r = may_write r'"
  shows "in_place g middle (caps(k \<mapsto> (obj, r', badge)))"
  using assms(1) matches_same_rights[OF here_plan(7)[OF assms(1)] assms(2,3)] unfolding in_place_def by simp

lemma rights_of_calls: "data_to_rights 9 = {AllowWrite, AllowGrantReply}" "data_to_rights 1 = {AllowWrite}"
  by (simp_all add: data_to_rights_def Let_def AARCH64_A.data_to_16_def nth_ucast bit_iff_odd set_eq_iff split: rights.splits)

lemma own_look:
  "caps_of_state st (own_slot own_cnode) = Some (own_cspace cn bits)
     \<Longrightarrow> found_at st cn bits own_cnode = (own_cspace cn bits, own_slot own_cnode)"
  by (simp add: found_at_def)

lemma depth_facts:
  assumes "(d, sl) \<in> keys"
  shows "length ([] :: bool list) + unat (depth d) = unat (depth d)" "0 < unat (depth d)" "unat (depth d) \<le> 64"
proof -
  have "1 \<le> unat most" using assms unfolding keys_def by auto
  then have "\<not> unat (first d) + 2 * unat most < 2 ^ 0" by simp
  then show "0 < unat (depth d)" using room[of d] by (metis gr0I)
qed (use room[of d] in simp_all)

lemma own_node_held:
  assumes "in_place g middle caps"
  shows "caps_of_state (snd (fst g)) (own_slot own_cnode) = Some (own_cspace cn bits)" "own_cnode < 2 ^ bits" "0 < bits" "bits < 64"
    "caps_of_state (snd (fst g)) (own_slot (node d)) = Some (CNodeCap (cnode d) (unat (depth d)) [])" "node d < 2 ^ bits"
proof -
  have p: "slots_planned aag U (channels aag U (snd (fst g))) use cn bits mt (snd (fst g))"
    using here_plan(2)[OF assms] unfolding on_plan_def by blast
  then show "caps_of_state (snd (fst g)) (own_slot own_cnode) = Some (own_cspace cn bits)" "own_cnode < 2 ^ bits" "0 < bits" "bits < 64"
    unfolding slots_planned_def by blast+
  show "caps_of_state (snd (fst g)) (own_slot (node d)) = Some (CNodeCap (cnode d) (unat (depth d)) [])"
    using here_plan(4)[OF assms] by (simp add: nodes_held_def)
  show "node d < 2 ^ bits" using p nodes[of d] unfolding slots_planned_def slot_fits_def by (metis slot_use.distinct slot_use.simps)
qed

lemma middle_held:
  assumes "in_place g middle caps" "k \<in> keys" "middle k = Some p" "caps k = Some (obj, r, badge)"
  shows "caps_of_state (snd (fst g)) (own_slot p) = Some (call_cap ep obj badge)" "own_slot p \<in> grant_slots use cn bits (snd (fst g))"
proof -
  have "map_option own_slot (middle k) = Some (own_slot p)" using assms(3) by simp
  from grant_shown[OF here_plan(7)[OF assms(1)] assms(2) this] assms(4)
  show "caps_of_state (snd (fst g)) (own_slot p) = Some (call_cap ep obj badge)" by (auto simp: middle_slot_def view_def)
  show "own_slot p \<in> grant_slots use cn bits (snd (fst g))"
    using here_sets(5)[OF assms(1)] here_plan(6)[OF assms(1,3)] by (auto simp: spares_def)
qed

lemma no_middle:
  assumes "in_place g middle caps" "k \<in> keys" "caps k = None" shows "middle k = None"
proof (rule ccontr)
  assume "middle k \<noteq> None"
  then obtain p where "map_option own_slot (middle k) = Some (own_slot p)" by auto
  from grant_shown[OF here_plan(7)[OF assms(1)] assms(2) this] show False using assms(3) by auto
qed

lemma has_middle:
  assumes "in_place g middle caps" "k \<in> keys" "caps k = Some x" obtains p where "middle k = Some p"
  using no_grant_shown(1)[OF here_plan(7)[OF assms(1)] assms(2)] assms(3) by (cases "middle k") auto

subsection \<open>Each call\<close>

lemma mint_does:
  assumes d: "(g, g') \<in> does aag U use mt (grant_mint p (tool obj) (ucast badge)) ok" and here: "in_place g middle caps"
    and k: "k \<in> keys" "caps k = None" and p: "use p = Spare" and obj: "obj \<in> tools"
  shows "if ok then in_place g' (middle(k \<mapsto> p)) (caps(k \<mapsto> (obj, 0, badge))) else in_place g' middle caps"
proof (rule does_cases(1)[where P="\<lambda>g. in_place g middle caps"
      and Q="\<lambda>g. in_place g (middle(k \<mapsto> p)) (caps(k \<mapsto> (obj, 0, badge)))", OF d here _ others_in_place others_in_place])
  let ?c = "grant_mint p (tool obj) (ucast badge)"
  show "asked_word ?c \<noteq> 0" by (rule word_not_zero, simp add: grant_mint_def, simp_all)
  fix x y assume step: "(x, y) \<in> call_step aag use mt ?c" and x: "in_place x middle caps"
  have badge: "badge \<noteq> 0" using step by (auto simp: call_step_def grant_mint_def)
  obtain R where R: "caps_of_state (snd (fst x)) (own_slot (tool obj)) = Some (EndpointCap (ep obj) 0 R)" "{AllowWrite, AllowGrantReply} \<subseteq> R"
    using here_plan(5)[OF x] obj unfolding tools_held_def by blast
  have new: "EndpointCap (ep obj) (ucast badge) (R \<inter> data_to_rights 9) = call_cap ep obj badge"
    using R(2) by (auto simp: call_cap_def rights_of_calls)
  have spare: "own_slot p \<in> spares" using p by (simp add: spares_def)
  have none: "map_option own_slot (middle k) = None" using no_middle[OF x k] by simp
  have mid: "(\<lambda>h. map_option own_slot ((middle(k \<mapsto> p)) h)) = (\<lambda>h. map_option own_slot (middle h))(k \<mapsto> own_slot p)" by auto
  show "if answer_is mt 0 y then in_place y (middle(k \<mapsto> p)) (caps(k \<mapsto> (obj, 0, badge))) else in_place y middle caps"
  proof (rule insert_step[OF x step])
    show "caps_of_state (snd (fst x)) (own_slot (fst (sends ?c))) = Some (CNodeCap cn bits (replicate (64 - bits) False))"
      using own_node_held(1)[OF x] by (simp add: grant_mint_def own_cspace_def)
    show "caps_of_state (snd (fst x)) (own_slot (tool obj)) = Some (EndpointCap (ep obj) 0 R)" by (rule R(1))
    show "own_slot (tool obj) \<in> needed use cn bits \<union> grant_slots use cn bits (snd (fst x))" using here_sets(8)[OF x obj] by blast
    show "own_slot p \<in> grant_slots use cn bits (snd (fst x))" using here_sets(5)[OF x] spare by blast
    show "decodes_to ?c (CNodeCap cn bits (replicate (64 - bits) False)) (own_slot (fst (sends ?c))) (found_at st cn bits) st
        (\<lambda>j. j = InvokeCNode (InsertCall (call_cap ep obj badge) (own_slot (tool obj)) (own_slot p)))"
      if "caps_of_state st = caps_of_state (snd (fst x))" "caps_of_state st (own_slot own_cnode) = Some (own_cspace cn bits)" "0 < bits" "bits < 64" for st
      unfolding grant_mint_def new[symmetric]
      by (rule decode_exact(2)[where look="found_at st cn bits" and g="replicate (64 - bits) False" and n=bits, OF own_look[OF that(2)] that(3,4) _ _ that(3) refl]) (use R(1) that in simp_all)
    show "matches ep spares (needed use cn bits) keys call_slot send_slot (\<lambda>h. map_option own_slot ((middle(k \<mapsto> p)) h))
        (inserted (call_cap ep obj badge) (own_slot (tool obj)) (own_slot p) (view (snd (fst x)))) (caps(k \<mapsto> (obj, 0, badge)))"
      if "caps_of_state (snd (fst x)) (own_slot p) = Some NullCap"
      unfolding mid
      by (rule mint_matches[OF here_view[OF x] k(1) none spare _ here_sets(8)[OF x obj] _ R(2) badge]) (use that R(1) in \<open>simp_all add: view_def\<close>)
    show "use q = Spare" if "(middle(k \<mapsto> p)) h = Some q" for h q using that p here_plan(6)[OF x] by (auto split: if_splits)
  qed (simp_all add: grant_mint_def has_message_def)
qed

definition call_copy :: "'d key \<Rightarrow> cptr \<Rightarrow> kernel_call" where
  "call_copy = (\<lambda>(d, sl) p. Copy (node d) (first d + ucast sl) (depth d) own_cnode p 64 9)"

definition send_copy :: "'d key \<Rightarrow> cptr \<Rightarrow> kernel_call" where
  "send_copy = (\<lambda>(d, sl) p. Copy (node d) (first d + most + ucast sl) (depth d) own_cnode p 64 1)"

lemma copy_does:
  assumes here: "in_place g middle caps" and k: "k \<in> keys" "middle k = Some p" "caps k = Some (obj, r, badge)"
  shows "(g, g') \<in> does aag U use mt (call_copy k p) ok
      \<Longrightarrow> if ok then in_place g' middle (caps(k \<mapsto> (obj, r OR 4, badge))) else in_place g' middle caps"
    and "(g, g') \<in> does aag U use mt (send_copy k p) ok
      \<Longrightarrow> if ok then in_place g' middle (caps(k \<mapsto> (obj, r OR 2, badge))) else in_place g' middle caps"
proof -
  obtain d sl where dk: "k = (d, sl)" by (cases k)
  have mid: "map_option own_slot (middle k) = Some (own_slot p)" using k(2) by simp
  have copy: "if answer_is mt 0 y then in_place y middle (caps(k \<mapsto> (obj, r', badge))) else in_place y middle caps"
    if step: "(x, y) \<in> call_step aag use mt (Copy (node d) i (depth d) own_cnode p 64 rights)" and x: "in_place x middle caps"
      and dest: "(cnode d, place (unat (depth d)) i) \<in> grant_slots use cn bits (snd (fst x))"
      and new: "EndpointCap (ep obj) (ucast badge) ({AllowWrite, AllowGrantReply} \<inter> data_to_rights rights) = new"
      and yes: "caps_of_state (snd (fst x)) (cnode d, place (unat (depth d)) i) = Some NullCap
        \<Longrightarrow> matches ep spares (needed use cn bits) keys call_slot send_slot (\<lambda>h. map_option own_slot (middle h))
          (inserted new (own_slot p) (cnode d, place (unat (depth d)) i) (view (snd (fst x)))) (caps(k \<mapsto> (obj, r', badge)))"
    for x y i rights new r'
  proof (rule insert_step[OF x step _ _ _ _ _ _ _ dest yes here_plan(6)[OF x]])
    note src = middle_held[OF x k]
    show "caps_of_state (snd (fst x)) (own_slot p) = Some (EndpointCap (ep obj) (ucast badge) {AllowWrite, AllowGrantReply})"
      using src(1) by (simp add: call_cap_def)
    show "own_slot p \<in> needed use cn bits \<union> grant_slots use cn bits (snd (fst x))" using src(2) by blast
    show "caps_of_state (snd (fst x)) (own_slot (fst (sends (Copy (node d) i (depth d) own_cnode p 64 rights)))) = Some (CNodeCap (cnode d) (unat (depth d)) [])"
      using own_node_held(5)[OF x] by simp
    show "decodes_to (Copy (node d) i (depth d) own_cnode p 64 rights) (CNodeCap (cnode d) (unat (depth d)) [])
        (own_slot (fst (sends (Copy (node d) i (depth d) own_cnode p 64 rights)))) (found_at st cn bits) st
        (\<lambda>j. j = InvokeCNode (InsertCall new (own_slot p) (cnode d, place (unat (depth d)) i)))"
      if "caps_of_state st = caps_of_state (snd (fst x))" "caps_of_state st (own_slot own_cnode) = Some (own_cspace cn bits)" "0 < bits" "bits < 64" for st
      unfolding new[symmetric]
      by (rule decode_exact(1)[where look="found_at st cn bits" and g="[]" and n="unat (depth d)", OF own_look[OF that(2)] that(3,4) _ depth_facts(1,2)[OF k(1)[unfolded dk]]]) (use src(1) that in \<open>simp add: call_cap_def\<close>)
  qed (simp_all add: has_message_def)
  have slots: "call_slot k = (cnode d, place (unat (depth d)) (first d + ucast sl))"
      "send_slot k = (cnode d, place (unat (depth d)) (first d + most + ucast sl))"
    by (simp_all add: dk call_slot_def send_slot_def)
  show "if ok then in_place g' middle (caps(k \<mapsto> (obj, r OR 4, badge))) else in_place g' middle caps"
    if "(g, g') \<in> does aag U use mt (call_copy k p) ok"
  proof (rule does_cases(1)[where P="\<lambda>g. in_place g middle caps"
        and Q="\<lambda>g. in_place g middle (caps(k \<mapsto> (obj, r OR 4, badge)))", OF that here _ others_in_place others_in_place])
    show "asked_word (call_copy k p) \<noteq> 0" by (rule word_not_zero, simp add: call_copy_def dk, simp_all)
    fix x y assume step: "(x, y) \<in> call_step aag use mt (call_copy k p)" and x: "in_place x middle caps"
    show "if answer_is mt 0 y then in_place y middle (caps(k \<mapsto> (obj, r OR 4, badge))) else in_place y middle caps"
      by (rule copy[OF step[unfolded call_copy_def dk prod.case] x, folded slots])
         (use here_sets(6)[OF x] k(1) copy_matches(1)[OF here_view[OF x] k(1) mid k(3)]
           in \<open>auto simp: call_cap_def rights_of_calls view_def\<close>)
  qed
  show "if ok then in_place g' middle (caps(k \<mapsto> (obj, r OR 2, badge))) else in_place g' middle caps"
    if "(g, g') \<in> does aag U use mt (send_copy k p) ok"
  proof (rule does_cases(1)[where P="\<lambda>g. in_place g middle caps"
        and Q="\<lambda>g. in_place g middle (caps(k \<mapsto> (obj, r OR 2, badge)))", OF that here _ others_in_place others_in_place])
    show "asked_word (send_copy k p) \<noteq> 0" by (rule word_not_zero, simp add: send_copy_def dk, simp_all)
    fix x y assume step: "(x, y) \<in> call_step aag use mt (send_copy k p)" and x: "in_place x middle caps"
    show "if answer_is mt 0 y then in_place y middle (caps(k \<mapsto> (obj, r OR 2, badge))) else in_place y middle caps"
      by (rule copy[OF step[unfolded send_copy_def dk prod.case] x, folded slots])
         (use here_sets(7)[OF x] k(1) copy_matches(2)[OF here_view[OF x] k(1) mid k(3)]
           in \<open>auto simp: send_cap_def rights_of_calls view_def\<close>)
  qed
qed

lemma revoke_does:
  assumes d: "(g, g') \<in> does aag U use mt (Revoke own_cnode p 64) ok" and here: "in_place g middle caps"
    and k: "k \<in> keys" "middle k = Some p" "caps k = Some (obj, rights, badge)"
  shows "ok" "in_place g' middle (caps(k \<mapsto> (obj, 0, badge)))"
proof -
  let ?P = "\<lambda>g. \<exists>r. r AND NOT rights = 0 \<and> in_place g middle (caps(k \<mapsto> (obj, r, badge)))"
  let ?Q = "\<lambda>g. in_place g middle (caps(k \<mapsto> (obj, 0, badge)))"
  have start: "?P g" using here k(3) by (intro exI[of _ rights]) (simp add: fun_upd_idem)
  have word: "asked_word (Revoke own_cnode p 64) \<noteq> 0" by (rule word_not_zero, simp, simp_all)
  have other: "?P y" if "(x, y) \<in> other_step aag U use mt" "?P x" for x y using others_in_place that by blast
  have call: "(if answer_is mt 0 y then ?Q y else ?P y) \<and> (answer_is mt 0 y \<or> answer_is mt (asked_word (Revoke own_cnode p 64)) y)"
    if step: "(x, y) \<in> call_step aag use mt (Revoke own_cnode p 64)" and x: "?P x" for x y
  proof -
    obtain r where r: "r AND NOT rights = 0" "in_place x middle (caps(k \<mapsto> (obj, r, badge)))" using x by blast
    note s = revoke_step[where caps="caps(k \<mapsto> (obj, r, badge))", OF r(2) k(1,2) fun_upd_same step]
    obtain r' where r': "r' AND NOT r = 0" "in_place y middle (caps(k \<mapsto> (obj, r', badge)))"
        "answer_is mt 0 y \<Longrightarrow> \<not> may_call r' \<and> \<not> may_write r'"
      using s(1) by auto
    have "r' AND NOT rights = 0"
    proof (rule bit_word_eqI)
      fix n
      show "semiring_bits_class.bit (r' AND NOT rights) n = semiring_bits_class.bit (0 :: 32 word) n"
        using arg_cong[OF r(1), of "\<lambda>w. semiring_bits_class.bit w n"] arg_cong[OF r'(1), of "\<lambda>w. semiring_bits_class.bit w n"] by (auto simp: bit_simps)
    qed
    moreover have "?Q y" if "answer_is mt 0 y" by (rule same_rights_in_place[OF r'(2)]) (use r'(3)[OF that] in simp_all)
    ultimately show ?thesis using r'(2) s(2) by auto
  qed
  note result = does_cases[where P="?P" and Q="?Q", OF d start word other others_in_place conjunct1[OF call]]
  show ok by (rule result(2)) (use call in blast)+
  then show "?Q g'" using result(1) by simp
qed

lemma delete_never_refused:
  assumes d: "(g, g') \<in> does aag U use mt c ok" and here: "in_place g middle caps" and word: "asked_word c \<noteq> 0"
    and call: "\<And>x y. (x, y) \<in> call_step aag use mt c \<Longrightarrow> in_place x middle caps \<Longrightarrow> answer_is mt 0 y \<and> in_place y middle' caps'"
  shows "ok" "in_place g' middle' caps'"
proof -
  note result = does_cases[where P="\<lambda>g. in_place g middle caps" and Q="\<lambda>g. in_place g middle' caps'", OF d here word others_in_place others_in_place]
  show ok by (rule result(2)) (use call in auto)
  then show "in_place g' middle' caps'" using result(1) call by auto
qed

lemma delete_middle_does:
  assumes d: "(g, g') \<in> does aag U use mt (Delete own_cnode p 64) ok" and here: "in_place g middle caps"
    and k: "k \<in> keys" "middle k = Some p" "caps k = Some (obj, r, badge)" "\<not> may_call r" "\<not> may_write r"
  shows "ok" "in_place g' (middle(k := None)) (caps(k := None))"
proof -
  let ?c = "Delete own_cnode p 64"
  have mid: "map_option own_slot (middle k) = Some (own_slot p)"
      "(\<lambda>h. map_option own_slot ((middle(k := None)) h)) = (\<lambda>h. map_option own_slot (middle h))(k := None)" using k(2) by auto
  have word: "asked_word ?c \<noteq> 0" by (rule word_not_zero, simp, simp_all)
  have call: "answer_is mt 0 y \<and> in_place y (middle(k := None)) (caps(k := None))"
    if step: "(x, y) \<in> call_step aag use mt ?c" and x: "in_place x middle caps" for x y
  proof -
    note own = own_node_held[OF x]
    have "slots_planned aag U (channels aag U (snd (fst x))) use cn bits mt (snd (fst x))"
      using here_plan(2)[OF x] unfolding on_plan_def by blast
    then have p: "p < 2 ^ bits" using here_plan(6)[OF x k(2)] unfolding slots_planned_def slot_fits_def by (metis slot_use.distinct)
    have size: "length (replicate (64 - bits) False) + bits = unat (64 :: 8 word)" "0 < bits" "unat (64 :: 8 word) \<le> 64"
        "replicate (64 - bits) False = replicate (length (replicate (64 - bits) False)) False"
        "p < 2 ^ bits \<or> replicate (64 - bits) False = []"
      using own(3,4) p by simp_all
    have spare: "use q = Spare" if "(middle(k := None)) h = Some q" for h q
      using that here_plan(6)[OF x] by (cases "h = k") auto
    note s = delete_step[OF x step refl own(1)[unfolded own_cspace_def] own(2) size refl middle_held(2)[OF x k(1-3)],
        where middle'="middle(k := None)" and caps'="caps(k := None)", unfolded mid(2),
        OF delete_middle_matches[OF here_view[OF x] k(1) mid(1) k(3-5)] spare]
    show ?thesis by (rule conjI) (rule s; assumption)+
  qed
  show ok "in_place g' (middle(k := None)) (caps(k := None))" by (rule delete_never_refused[OF d here word call]; assumption)+
qed

lemma delete_holder_does:
  assumes here: "in_place g middle caps" and k: "(d, sl) \<in> keys" "middle (d, sl) = Some p" "caps (d, sl) = Some (obj, r, badge)"
  shows "(g, g') \<in> does aag U use mt (Delete (node d) (first d + ucast sl) (depth d)) ok
      \<Longrightarrow> ok \<and> in_place g' middle (caps((d, sl) \<mapsto> (obj, r AND NOT 4, badge)))"
    and "(g, g') \<in> does aag U use mt (Delete (node d) (first d + most + ucast sl) (depth d)) ok
      \<Longrightarrow> ok \<and> in_place g' middle (caps((d, sl) \<mapsto> (obj, r AND NOT 2, badge)))"
proof -
  have mid: "map_option own_slot (middle (d, sl)) = Some (own_slot p)" using k(2) by simp
  have word: "asked_word (Delete (node d) i (depth d)) \<noteq> 0" for i by (rule word_not_zero, simp, simp_all)
  have slots: "(cnode d, place (unat (depth d)) (first d + ucast sl)) = call_slot (d, sl)"
      "(cnode d, place (unat (depth d)) (first d + most + ucast sl)) = send_slot (d, sl)"
    by (simp_all add: call_slot_def send_slot_def)
  have size: "[] = replicate (length []) False" "i < 2 ^ unat (depth d) \<or> [] = []" for i :: machine_word by simp_all
  have one: "answer_is mt 0 y \<and> in_place y middle (caps((d, sl) \<mapsto> (obj, r AND NOT 4, badge)))"
    if step: "(x, y) \<in> call_step aag use mt (Delete (node d) (first d + ucast sl) (depth d))" and x: "in_place x middle caps" for x y
  proof -
    note s = delete_step[OF x step refl own_node_held(5,6)[OF x] depth_facts[OF k(1)] size slots(1)[symmetric] subsetD[OF here_sets(6)[OF x] imageI[OF k(1)]]
        delete_matches(1)[OF here_view[OF x] k(1) mid k(3)] here_plan(6)[OF x]]
    show ?thesis by (rule conjI) (rule s; assumption)+
  qed
  have two: "answer_is mt 0 y \<and> in_place y middle (caps((d, sl) \<mapsto> (obj, r AND NOT 2, badge)))"
    if step: "(x, y) \<in> call_step aag use mt (Delete (node d) (first d + most + ucast sl) (depth d))" and x: "in_place x middle caps" for x y
  proof -
    note s = delete_step[OF x step refl own_node_held(5,6)[OF x] depth_facts[OF k(1)] size slots(2)[symmetric] subsetD[OF here_sets(7)[OF x] imageI[OF k(1)]]
        delete_matches(2)[OF here_view[OF x] k(1) mid k(3)] here_plan(6)[OF x]]
    show ?thesis by (rule conjI) (rule s; assumption)+
  qed
  show "ok \<and> in_place g' middle (caps((d, sl) \<mapsto> (obj, r AND NOT 4, badge)))"
    if "(g, g') \<in> does aag U use mt (Delete (node d) (first d + ucast sl) (depth d)) ok"
    by (rule conjI) (rule delete_never_refused[OF that here word], rule one, assumption+)+
  show "ok \<and> in_place g' middle (caps((d, sl) \<mapsto> (obj, r AND NOT 2, badge)))"
    if "(g, g') \<in> does aag U use mt (Delete (node d) (first d + most + ucast sl) (depth d)) ok"
    by (rule conjI) (rule delete_never_refused[OF that here word], rule two, assumption+)+
qed

subsection \<open>The monitor's four functions\<close>

text \<open>
  \<open>first_fails cs xs\<close>: the outcomes \<open>xs\<close> are those of the calls \<open>cs\<close> up to the first that fails.
\<close>

definition first_fails :: "kernel_call list \<Rightarrow> (kernel_call \<times> bool) list \<Rightarrow> bool" where
  "first_fails cs xs \<longleftrightarrow> (\<exists>before c after. cs = before @ c # after \<and> xs = all_work before @ [(c, False)])"

lemma first_fails_simps:
  "\<not> first_fails [] xs"
  "first_fails (c # cs) xs \<longleftrightarrow> xs = [(c, False)] \<or> (\<exists>ys. xs = (c, True) # ys \<and> first_fails cs ys)"
  by (auto simp: first_fails_def Cons_eq_append_conv) (metis append_Cons list.simps(9))+

lemma runs_append: "runs aag U use mt (xs @ ys) = runs aag U use mt xs O runs aag U use mt ys"
proof (induct xs)
  case Nil
  show ?case
  proof (cases ys)
    case (Cons y zs)
    have "(other_step aag U use mt)\<^sup>* O does aag U use mt c ok = does aag U use mt c ok" for c ok
    proof -
      let ?T = "other_step aag U use mt \<union> {(g, g') \<in> call_step aag use mt c. answer_is mt (asked_word c) g'}"
      have "(other_step aag U use mt)\<^sup>* O ?T\<^sup>* = ?T\<^sup>*"
      proof (intro equalityI subrelI)
        fix x y assume "(x, y) \<in> (other_step aag U use mt)\<^sup>* O ?T\<^sup>*"
        then obtain z where z: "(x, z) \<in> (other_step aag U use mt)\<^sup>*" "(z, y) \<in> ?T\<^sup>*" by blast
        have "(x, z) \<in> ?T\<^sup>*" by (rule subsetD[OF rtrancl_mono z(1)]) (rule Un_upper1)
        then show "(x, y) \<in> ?T\<^sup>*" using z(2) by (rule rtrancl_trans)
      next
        fix x y assume "(x, y) \<in> ?T\<^sup>*"
        then show "(x, y) \<in> (other_step aag U use mt)\<^sup>* O ?T\<^sup>*" by (rule relcompI[OF rtrancl_refl])
      qed
      then show ?thesis unfolding does_def by (cases ok) (simp_all only: O_assoc[symmetric] if_True if_False)
    qed
    then show ?thesis by (simp add: Cons O_assoc[symmetric])
  qed simp
qed (simp add: O_assoc)

context
  fixes d :: 'd and sl :: "32 word"
  assumes key: "(d, sl) \<in> keys"
begin

private abbreviation "k \<equiv> (d, sl)"
private abbreviation "copies p \<equiv> grant_copies most (node d) (first d) (depth d) p sl"

lemma copies_split:
  "copies p rights = (if may_call rights then [call_copy k p] else []) @ (if may_write rights then [send_copy k p] else [])"
  by (simp add: grant_copies_def call_copy_def send_copy_def)

lemma copies_run:
  assumes here: "in_place g middle (caps(k \<mapsto> (obj, r, badge)))" "\<not> may_call r" "\<not> may_write r" and mid: "middle k = Some p"
  shows "(g, g') \<in> runs aag U use mt (all_work (copies p rights)) \<Longrightarrow> in_place g' middle (caps(k \<mapsto> (obj, rights, badge)))"
    and "(g, g') \<in> runs aag U use mt xs \<Longrightarrow> first_fails (copies p rights) xs
      \<Longrightarrow> \<exists>r'. r' AND NOT rights = 0 \<and> in_place g' middle (caps(k \<mapsto> (obj, r', badge)))"
proof -
  let ?at = "\<lambda>g r. in_place g middle (caps(k \<mapsto> (obj, r, badge)))"
  have at: "?at h r'" if "?at h r''" "may_call r' = may_call r''" "may_write r' = may_write r''" for h r' r''
    by (rule same_rights_in_place[OF that(1)]) (use that in simp_all)
  have z: "?at g 0" by (rule at[OF here(1)]) (use here(2,3) in simp_all)
  have call: "if ok then ?at h' (r' OR 4) else ?at h' r'" if "?at h r'" "(h, h') \<in> does aag U use mt (call_copy k p) ok" for h h' r' ok
    using copy_does(1)[where caps="caps(k \<mapsto> (obj, r', badge))", OF that(1) key mid fun_upd_same that(2)] by simp
  have send: "if ok then ?at h' (r' OR 2) else ?at h' r'" if "?at h r'" "(h, h') \<in> does aag U use mt (send_copy k p) ok" for h h' r' ok
    using copy_does(2)[where caps="caps(k \<mapsto> (obj, r', badge))", OF that(1) key mid fun_upd_same that(2)] by simp
  have b: "semiring_bits_class.bit (2 :: 32 word) n = (n = 1)" "semiring_bits_class.bit (4 :: 32 word) n = (n = 2)" for n
    using bit_exp_iff[where 'a="32 word", of 1 n] bit_exp_iff[where 'a="32 word", of 2 n] by auto
  have four: "4 AND NOT rights = 0" if "may_call rights"
  proof (rule bit_word_eqI)
    fix n
    show "semiring_bits_class.bit (4 AND NOT rights) n = semiring_bits_class.bit (0 :: 32 word) n"
      by (cases "n = 2") (use that b(2)[of n] in \<open>auto simp: right_bits bit_and_iff bit_not_iff\<close>)
  qed
  have m: "\<not> may_call 0" "\<not> may_write 0" "may_call 4" "may_write 2" "\<not> may_write 4" "\<not> may_call 2" "may_call (4 OR 2)" "may_write (4 OR 2)"
    by simp_all
  show "?at g' rights" if run: "(g, g') \<in> runs aag U use mt (all_work (copies p rights))"
  proof -
    obtain h where h: "?at h (rights AND 4)" "(h, g') \<in> runs aag U use mt (all_work (if may_write rights then [send_copy k p] else []))"
    proof (cases "may_call rights")
      case True
      then obtain h where h: "(g, h) \<in> does aag U use mt (call_copy k p) True"
          "(h, g') \<in> runs aag U use mt (all_work (if may_write rights then [send_copy k p] else []))"
        using run by (auto simp: copies_split)
      have "?at h 4" using call[OF z h(1)] by simp
      then have "?at h (rights AND 4)" by (rule at) (use True in \<open>simp_all add: and.assoc\<close>)
      then show thesis using h(2) by (rule that)
    next
      case False
      then show thesis using run at[OF z, of "rights AND 4"] by (intro that[of g]) (simp_all add: copies_split and.assoc)
    qed
    show ?thesis
    proof (cases "may_write rights")
      case True
      then obtain h2 where "(h, h2) \<in> does aag U use mt (send_copy k p) True" "(h2, g') \<in> (other_step aag U use mt)\<^sup>*"
        using h(2) by auto
      with send[OF h(1) this(1)] have "?at g' ((rights AND 4) OR 2)" using run_in_place by simp
      then show ?thesis by (rule at) (use True in \<open>simp_all add: more_rights and.assoc\<close>)
    next
      case False
      then have "?at g' (rights AND 4)" using h run_in_place by simp
      then show ?thesis by (rule at) (use False in \<open>simp_all add: and.assoc\<close>)
    qed
  qed
  show "\<exists>r'. r' AND NOT rights = 0 \<and> ?at g' r'" if run: "(g, g') \<in> runs aag U use mt xs" and fails: "first_fails (copies p rights) xs"
  proof -
    consider "xs = [(call_copy k p, False)]" | "may_call rights" "xs = [(call_copy k p, True), (send_copy k p, False)]"
      | "xs = [(send_copy k p, False)]"
      using fails by (auto simp: copies_split first_fails_simps split: if_splits)
    then show ?thesis
    proof cases
      case 1
      then obtain h where h: "(g, h) \<in> does aag U use mt (call_copy k p) False" "(h, g') \<in> (other_step aag U use mt)\<^sup>*" using run by auto
      have "?at h 0" using call[OF z h(1)] by simp
      then have "?at g' 0" by (rule run_in_place[OF h(2)])
      then show ?thesis by (intro exI[of _ 0]) simp
    next
      case 2
      then obtain h1 h2 where h: "(g, h1) \<in> does aag U use mt (call_copy k p) True" "(h1, h2) \<in> does aag U use mt (send_copy k p) False"
          "(h2, g') \<in> (other_step aag U use mt)\<^sup>*" using run by auto
      have "?at h1 4" using call[OF z h(1)] by simp
      from send[OF this h(2)] have "?at g' 4" using run_in_place[OF h(3)] by simp
      then show ?thesis using four[OF 2(1)] by blast
    next
      case 3
      then obtain h where h: "(g, h) \<in> does aag U use mt (send_copy k p) False" "(h, g') \<in> (other_step aag U use mt)\<^sup>*" using run by auto
      have "?at h 0" using send[OF z h(1)] by simp
      then have "?at g' 0" by (rule run_in_place[OF h(2)])
      then show ?thesis by (intro exI[of _ 0]) simp
    qed
  qed
qed

lemma end_run:
  assumes here: "in_place g middle caps" and k: "middle k = Some p" "caps k = Some (obj, r, badge)"
  shows "(g, g') \<in> runs aag U use mt (all_work (grant_end p)) \<Longrightarrow> in_place g' (middle(k := None)) (caps(k := None))"
    and "first_fails (grant_end p) xs \<Longrightarrow> (g, g') \<notin> runs aag U use mt xs"
proof -
  have one: "ok \<and> in_place h middle (caps(k \<mapsto> (obj, 0, badge)))" if "(g, h) \<in> does aag U use mt (Revoke own_cnode p 64) ok" for h ok
    using revoke_does[OF that here key k] by blast
  have two: "ok \<and> in_place h' (middle(k := None)) (caps(k := None))"
    if "in_place h middle (caps(k \<mapsto> (obj, 0, badge)))" "(h, h') \<in> does aag U use mt (Delete own_cnode p 64) ok" for h h' ok
    using delete_middle_does[where caps="caps(k \<mapsto> (obj, 0, badge))", OF that(2,1) key k(1) fun_upd_same] by simp
  show "in_place g' (middle(k := None)) (caps(k := None))" if run: "(g, g') \<in> runs aag U use mt (all_work (grant_end p))"
  proof -
    obtain h h' where h: "(g, h) \<in> does aag U use mt (Revoke own_cnode p 64) True" "(h, h') \<in> does aag U use mt (Delete own_cnode p 64) True"
        "(h', g') \<in> (other_step aag U use mt)\<^sup>*"
      using run by (auto simp: grant_end_def)
    show ?thesis by (rule run_in_place[OF h(3) conjunct2[OF two[OF conjunct2[OF one[OF h(1)]] h(2)]]])
  qed
  show "(g, g') \<notin> runs aag U use mt xs" if "first_fails (grant_end p) xs"
  proof
    assume run: "(g, g') \<in> runs aag U use mt xs"
    have "xs = [(Revoke own_cnode p 64, False)] \<or> xs = [(Revoke own_cnode p 64, True), (Delete own_cnode p 64, False)]"
      using that by (auto simp: grant_end_def first_fails_simps)
    then show False
    proof
      assume "xs = [(Revoke own_cnode p 64, False)]"
      then obtain h where "(g, h) \<in> does aag U use mt (Revoke own_cnode p 64) False" using run by auto
      from one[OF this] show False by simp
    next
      assume "xs = [(Revoke own_cnode p 64, True), (Delete own_cnode p 64, False)]"
      then obtain h h' where h: "(g, h) \<in> does aag U use mt (Revoke own_cnode p 64) True" "(h, h') \<in> does aag U use mt (Delete own_cnode p 64) False"
        using run by auto
      from two[OF conjunct2[OF one[OF h(1)]] h(2)] show False by simp
    qed
  qed
qed

text \<open>
  \<open>agentic_plat_install\<close>. If every call works, the holder has the grant. If one fails, the monitor
  takes back what it did, and the slots show the same grants as before. Taking back can't fail. So
  the case in which the C code sets \<open>never_resume\<close> does not arise.
\<close>

theorem install_as_assumed:
  assumes "in_place g middle caps" "caps k = None" "use p = Spare" "obj \<in> tools"
    and "(g, g') \<in> runs aag U use mt (all_work (grant_mint p (tool obj) (ucast badge) # copies p rights))"
  shows "in_place g' (middle(k \<mapsto> p)) (caps(k \<mapsto> (obj, rights, badge)))"
proof -
  obtain h where h: "(g, h) \<in> does aag U use mt (grant_mint p (tool obj) (ucast badge)) True" "(h, g') \<in> runs aag U use mt (all_work (copies p rights))"
    using assms(5) by auto
  have "in_place h (middle(k \<mapsto> p)) (caps(k \<mapsto> (obj, 0, badge)))" using mint_does[OF h(1) assms(1) key assms(2-4)] by simp
  from copies_run(1)[where middle="middle(k \<mapsto> p)", OF this _ _ fun_upd_same h(2)] show ?thesis by simp
qed

theorem install_undone:
  fixes badge :: "32 word"
  assumes here: "in_place g middle caps" "caps k = None" "use p = Spare" "obj \<in> tools"
    and fails: "first_fails (grant_mint p (tool obj) (ucast badge) # copies p rights) xs"
  shows "xs = [(grant_mint p (tool obj) (ucast badge), False)] \<Longrightarrow> (g, g') \<in> runs aag U use mt xs \<Longrightarrow> in_place g' middle caps"
    and "xs \<noteq> [(grant_mint p (tool obj) (ucast badge), False)] \<Longrightarrow> (g, g') \<in> runs aag U use mt (xs @ all_work (grant_end p))
      \<Longrightarrow> in_place g' middle caps"
    and "xs \<noteq> [(grant_mint p (tool obj) (ucast badge), False)] \<Longrightarrow> first_fails (grant_end p) ys \<Longrightarrow> (g, g') \<notin> runs aag U use mt (xs @ ys)"
proof -
  let ?c = "grant_mint p (tool obj) (ucast badge)"
  show "in_place g' middle caps" if alone: "xs = [(?c, False)]" and run: "(g, g') \<in> runs aag U use mt xs"
  proof -
    obtain h where h: "(g, h) \<in> does aag U use mt ?c False" "(h, g') \<in> (other_step aag U use mt)\<^sup>*" using alone run by auto
    have "in_place h middle caps" using mint_does[OF h(1) here(1) key here(2-4)] by simp
    then show ?thesis by (rule run_in_place[OF h(2)])
  qed
  have half: "\<exists>r. in_place h (middle(k \<mapsto> p)) (caps(k \<mapsto> (obj, r, badge)))"
    if more: "xs \<noteq> [(?c, False)]" and run: "(g, h) \<in> runs aag U use mt xs" for h
  proof -
    obtain ys where ys: "xs = (?c, True) # ys" "first_fails (copies p rights) ys" using fails more by (auto simp: first_fails_simps(2))
    then obtain h1 where h: "(g, h1) \<in> does aag U use mt ?c True" "(h1, h) \<in> runs aag U use mt ys" using run by auto
    have "in_place h1 (middle(k \<mapsto> p)) (caps(k \<mapsto> (obj, 0, badge)))" using mint_does[OF h(1) here(1) key here(2-4)] by simp
    from copies_run(2)[where middle="middle(k \<mapsto> p)", OF this _ _ fun_upd_same h(2) ys(2)] show ?thesis by auto
  qed
  have none: "(middle(k \<mapsto> p))(k := None) = middle" "(caps(k \<mapsto> x))(k := None) = caps" for x
    using no_middle[OF here(1) key here(2)] here(2) by (simp_all add: fun_upd_idem)
  show "in_place g' middle caps" if x: "xs \<noteq> [(?c, False)]" and run: "(g, g') \<in> runs aag U use mt (xs @ all_work (grant_end p))"
  proof -
    obtain h where h: "(g, h) \<in> runs aag U use mt xs" "(h, g') \<in> runs aag U use mt (all_work (grant_end p))" using run by (auto simp: runs_append)
    obtain r where "in_place h (middle(k \<mapsto> p)) (caps(k \<mapsto> (obj, r, badge)))" using half[OF x h(1)] by blast
    from end_run(1)[where middle="middle(k \<mapsto> p)" and caps="caps(k \<mapsto> (obj, r, badge))", OF this fun_upd_same fun_upd_same h(2)] show ?thesis unfolding none .
  qed
  show "(g, g') \<notin> runs aag U use mt (xs @ ys)" if x: "xs \<noteq> [(?c, False)]" and ys: "first_fails (grant_end p) ys"
  proof
    assume "(g, g') \<in> runs aag U use mt (xs @ ys)"
    then obtain h where h: "(g, h) \<in> runs aag U use mt xs" "(h, g') \<in> runs aag U use mt ys" by (auto simp: runs_append)
    obtain r where "in_place h (middle(k \<mapsto> p)) (caps(k \<mapsto> (obj, r, badge)))" using half[OF x h(1)] by blast
    from end_run(2)[where middle="middle(k \<mapsto> p)" and caps="caps(k \<mapsto> (obj, r, badge))", OF this fun_upd_same fun_upd_same ys] show False using h(2) by blast
  qed
qed

text \<open>\<open>agentic_plat_revoke\<close>. It always works, and the grant is gone.\<close>

theorem revoke_as_assumed:
  assumes "in_place g middle caps" "middle k = Some p"
  shows "(g, g') \<in> runs aag U use mt (all_work (grant_end p)) \<Longrightarrow> in_place g' (middle(k := None)) (caps(k := None))"
    and "first_fails (grant_end p) xs \<Longrightarrow> (g, g') \<notin> runs aag U use mt xs"
proof -
  have "map_option own_slot (middle k) = Some (own_slot p)" using assms(2) by simp
  from grant_shown[OF here_plan(7)[OF assms(1)] key this] obtain obj r badge where "caps k = Some (obj, r, badge)" by metis
  note e = end_run[OF assms this]
  show "(g, g') \<in> runs aag U use mt (all_work (grant_end p)) \<Longrightarrow> in_place g' (middle(k := None)) (caps(k := None))" by (rule e(1))
  show "first_fails (grant_end p) xs \<Longrightarrow> (g, g') \<notin> runs aag U use mt xs" by (rule e(2))
qed

text \<open>
  \<open>agentic_plat_narrow\<close> and \<open>agentic_plat_cut_off\<close>. The holder ends with the rights asked for. If a
  call fails, it has at most those. No other grant changes.
\<close>

theorem narrow_as_assumed:
  assumes here: "in_place g middle caps" "middle k = Some p" "caps k = Some (obj, old, badge)"
  shows "(g, g') \<in> runs aag U use mt (all_work (Revoke own_cnode p 64 # copies p rights)) \<Longrightarrow> in_place g' middle (caps(k \<mapsto> (obj, rights, badge)))"
    and "(g, g') \<in> runs aag U use mt xs \<Longrightarrow> first_fails (Revoke own_cnode p 64 # copies p rights) xs
      \<Longrightarrow> \<exists>r. r AND NOT rights = 0 \<and> in_place g' middle (caps(k \<mapsto> (obj, r, badge)))"
proof -
  have one: "ok \<and> in_place h middle (caps(k \<mapsto> (obj, 0, badge)))" if "(g, h) \<in> does aag U use mt (Revoke own_cnode p 64) ok" for h ok
    using revoke_does[OF that here(1) key here(2,3)] by blast
  show "in_place g' middle (caps(k \<mapsto> (obj, rights, badge)))"
    if run: "(g, g') \<in> runs aag U use mt (all_work (Revoke own_cnode p 64 # copies p rights))"
  proof -
    obtain h where h: "(g, h) \<in> does aag U use mt (Revoke own_cnode p 64) True" "(h, g') \<in> runs aag U use mt (all_work (copies p rights))"
      using run by auto
    from copies_run(1)[OF conjunct2[OF one[OF h(1)]] _ _ here(2) h(2)] show ?thesis by simp
  qed
  show "\<exists>r. r AND NOT rights = 0 \<and> in_place g' middle (caps(k \<mapsto> (obj, r, badge)))"
    if run: "(g, g') \<in> runs aag U use mt xs" and fails: "first_fails (Revoke own_cnode p 64 # copies p rights) xs"
  proof -
    let ?c = "Revoke own_cnode p 64"
    have "xs \<noteq> [(?c, False)]"
    proof
      assume "xs = [(?c, False)]"
      then obtain h where "(g, h) \<in> does aag U use mt ?c False" using run by auto
      from one[OF this] show False by simp
    qed
    then obtain ys where ys: "xs = (?c, True) # ys" "first_fails (copies p rights) ys" using fails by (auto simp: first_fails_simps(2))
    then obtain h where h: "(g, h) \<in> does aag U use mt ?c True" "(h, g') \<in> runs aag U use mt ys" "first_fails (copies p rights) ys"
      using run by auto
    from copies_run(2)[OF conjunct2[OF one[OF h(1)]] _ _ here(2) h(2,3)] show ?thesis by simp
  qed
qed

theorem cut_off_as_assumed:
  assumes here: "in_place g middle caps" "middle k = Some p" "caps k = Some (obj, old, badge)"
  defines "cuts \<equiv> grant_cut most (node d) (first d) (depth d) sl"
  shows "(g, g') \<in> runs aag U use mt (all_work (cuts @ copies p rights)) \<Longrightarrow> in_place g' middle (caps(k \<mapsto> (obj, rights, badge)))"
    and "(g, g') \<in> runs aag U use mt xs \<Longrightarrow> first_fails (cuts @ copies p rights) xs
      \<Longrightarrow> \<exists>r. r AND NOT rights = 0 \<and> in_place g' middle (caps(k \<mapsto> (obj, r, badge)))"
proof -
  let ?a = "Delete (node d) (first d + ucast sl) (depth d)" and ?b = "Delete (node d) (first d + most + ucast sl) (depth d)"
  let ?r = "(old AND NOT 4) AND NOT 2"
  have cuts: "cuts @ copies p rights = ?a # ?b # copies p rights" by (simp add: cuts_def grant_cut_def)
  have one: "ok \<and> in_place h middle (caps(k \<mapsto> (obj, old AND NOT 4, badge)))" if "(g, h) \<in> does aag U use mt ?a ok" for h ok
    by (rule delete_holder_does(1)[OF here(1) key here(2,3) that])
  have two: "ok \<and> in_place h' middle (caps(k \<mapsto> (obj, ?r, badge)))"
    if "in_place h middle (caps(k \<mapsto> (obj, old AND NOT 4, badge)))" "(h, h') \<in> does aag U use mt ?b ok" for h h' ok
    using delete_holder_does(2)[where caps="caps(k \<mapsto> (obj, old AND NOT 4, badge))", OF that(1) key here(2) fun_upd_same that(2)] by simp
  have none: "\<not> may_call ?r" "\<not> may_write ?r" by (simp_all only: more_rights simp_thms)
  show "in_place g' middle (caps(k \<mapsto> (obj, rights, badge)))" if run: "(g, g') \<in> runs aag U use mt (all_work (cuts @ copies p rights))"
  proof -
    obtain h h' where h: "(g, h) \<in> does aag U use mt ?a True" "(h, h') \<in> does aag U use mt ?b True" "(h', g') \<in> runs aag U use mt (all_work (copies p rights))"
      using run unfolding cuts by auto
    from copies_run(1)[OF conjunct2[OF two[OF conjunct2[OF one[OF h(1)]] h(2)]] none here(2) h(3)] show ?thesis .
  qed
  show "\<exists>r. r AND NOT rights = 0 \<and> in_place g' middle (caps(k \<mapsto> (obj, r, badge)))"
    if run: "(g, g') \<in> runs aag U use mt xs" and fails: "first_fails (cuts @ copies p rights) xs"
  proof -
    have "xs \<noteq> [(?a, False)]"
    proof
      assume "xs = [(?a, False)]"
      then obtain h where "(g, h) \<in> does aag U use mt ?a False" using run by auto
      from one[OF this] show False by simp
    qed
    then obtain zs where zs: "xs = (?a, True) # zs" "first_fails (?b # copies p rights) zs"
      using fails unfolding cuts by (auto simp: first_fails_simps(2)[of ?a])
    then obtain h where h1: "(g, h) \<in> does aag U use mt ?a True" "(h, g') \<in> runs aag U use mt zs" using run by auto
    have "zs \<noteq> [(?b, False)]"
    proof
      assume "zs = [(?b, False)]"
      then obtain h' where "(h, h') \<in> does aag U use mt ?b False" using h1(2) by auto
      from two[OF conjunct2[OF one[OF h1(1)]] this] show False by simp
    qed
    then obtain ys where ys: "zs = (?b, True) # ys" "first_fails (copies p rights) ys" using zs(2) by (auto simp: first_fails_simps(2))
    then obtain h' where "(h, h') \<in> does aag U use mt ?b True" "(h', g') \<in> runs aag U use mt ys" using h1(2) by auto
    note h = h1(1) this ys(2)
    from copies_run(2)[OF conjunct2[OF two[OF conjunct2[OF one[OF h(1)]] h(2)]] none here(2) h(3,4)] show ?thesis .
  qed
qed

end

end

section \<open>The conditions can hold\<close>

context Arch begin

lemma example_planned: "grant_slots_planned {Agent} example_use (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode) (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) {0} 1"
  by unfold_locales (simp_all add: example_use_def inj_on_def)

lemma example_in_place:
  assumes listed: "listed example_use c"
  defines "g \<equiv> ((call_context c, monitor_at_work c), KernelMode, Some (call_event c))"
  shows "grant_slots_planned.in_place example {Agent} example_use monitor_cnode 4 monitor_thread (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode)
      (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) (\<lambda>_. tool_endpoint) {0} 1 g Map.empty Map.empty"
proof -
  interpret ex: grant_slots_planned example "{Agent}" example_use monitor_cnode 4 monitor_thread "\<lambda>_ :: unit. 4" "\<lambda>_. agent_cnode"
    "\<lambda>_. 1" "\<lambda>_. 2" "\<lambda>_. 6" "\<lambda>_. tool_endpoint" "{0}" 1 by (rule example_planned)
  note w = monitor_call_witness(1)[OF listed]
  have view: "view (snd (fst g)) = view agent_at_work" by (simp add: g_def same_view)
  then have caps: "caps_of_state (snd (fst g)) = caps_of_state agent_at_work" by (simp add: view_def)
  have none: "cdt (snd (fst g)) = Map.empty"
    using view by (simp add: view_def links_def fun_eq_iff)
  have plan: "on_plan example {Agent} example_use monitor_cnode 4 monitor_thread (snd (fst g))" using w by (simp add: g_def)
  have "cdt_parent_rel Map.empty = {}" by (auto simp: cdt_parent_rel_def is_cdt_parent_def)
  then have "grants_apart example {Agent} example_use monitor_cnode 4 (snd (fst g))"
    using plan unfolding on_plan_def grants_apart_def apart_def none by auto
  moreover have "ex.nodes_held (caps_of_state (snd (fst g)))" "ex.tools_held (caps_of_state (snd (fst g)))"
    unfolding ex.nodes_held_def ex.tools_held_def caps by (simp_all add: example_places monitor_slots)
  moreover have "matches (\<lambda>_. tool_endpoint) ex.spares (needed example_use monitor_cnode 4) ex.keys ex.call_slot ex.send_slot
      (\<lambda>k. map_option ex.own_slot None) (view (snd (fst g))) Map.empty"
  proof -
    have "caps_of_state agent_at_work (ex.call_slot k) = Some NullCap" "caps_of_state agent_at_work (ex.send_slot k) = Some NullCap"
      if key: "k \<in> ex.keys" for k
    proof -
      obtain sl where k: "k = ((), sl)" "unat sl = 1" using key by (auto simp: ex.keys_def)
      then have "sl = 1" by (simp add: unat_eq_1)
      then show "caps_of_state agent_at_work (ex.call_slot k) = Some NullCap" "caps_of_state agent_at_work (ex.send_slot k) = Some NullCap"
        by (simp_all add: k(1) ex.call_slot_def ex.send_slot_def place_def to_bl_def bin_to_bl_def bin_to_bl_aux.simps
            tables_of_caps agent_caps_def empty_cnode_def)
    qed
    then show ?thesis by (simp add: matches_def view_def caps)
  qed
  ultimately show "ex.in_place g Map.empty Map.empty"
    unfolding ex.in_place_def using w plan by (simp add: g_def)
qed

text \<open>
  In the example state the monitor is about to make the first call of an install: to mint the
  endpoint in its slot 6 into the spare slot 5. The agent's CNode has four slots, so this example
  has room for one grant. No domain has a grant yet.
\<close>

theorem grants_witness:
  fixes c defines "c \<equiv> grant_mint 5 6 1"
  defines "g \<equiv> ((call_context c, monitor_at_work c), KernelMode, Some (call_event c))"
  shows "grant_slots_planned {Agent} example_use (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode) (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) {0} 1"
    and "grant_slots_planned.in_place example {Agent} example_use monitor_cnode 4 monitor_thread (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode)
      (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) (\<lambda>_. tool_endpoint) {0} 1 g Map.empty Map.empty"
    and "listed example_use c" and "((), 1) \<in> grant_slots_planned.keys (1 :: 64 word)"
proof -
  show "grant_slots_planned {Agent} example_use (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode) (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) {0} 1"
    by (rule example_planned)
  show listed: "listed example_use c"
    by (simp add: c_def grant_mint_def example_use_def own_cnode_def grant_right_def)
  show "((), 1) \<in> grant_slots_planned.keys (1 :: 64 word)" by (simp add: grant_slots_planned.keys_def[OF example_planned])
  show "grant_slots_planned.in_place example {Agent} example_use monitor_cnode 4 monitor_thread (\<lambda>_ :: unit. 4) (\<lambda>_. agent_cnode)
      (\<lambda>_. 1) (\<lambda>_. 2) (\<lambda>_. 6) (\<lambda>_. tool_endpoint) {0} 1 g Map.empty Map.empty"
    unfolding g_def by (rule example_in_place[OF listed])
qed

end

end
