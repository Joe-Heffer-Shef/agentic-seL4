(*
 * What every request to core.c does, whether or not platform calls fail: it ends in some state,
 * and it leaves what start-up fixed as it was.
 *)

theory Agentic_C_Outcomes
  imports Agentic_C_Failure Agentic_C_Calls
begin

setup \<open>Cached_Theory_Simproc.init_thy\<close>

section \<open>Outcomes\<close>

text \<open>The C code can end in state \<open>t\<close> with the reply \<open>r\<close>. A platform call can have more than one outcome.\<close>

definition can_end :: "(unit, 'a, 's) spec_monad \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> bool" where
  "can_end f s r t \<longleftrightarrow> (\<exists>X. run f s = Success X \<and> (Result r, t) \<in> X)"

lemma can_endD: "f \<bullet> s \<lbrace> \<lambda>r t. \<forall>v. r = Result v \<longrightarrow> Q v t \<rbrace> \<Longrightarrow> can_end f s r t \<Longrightarrow> Q r t"
  unfolding can_end_def runs_to.rep_eq
  by (elim exE conjE, simp only: holds_post_state.simps, drule (1) bspec, simp)

lemma can_end_some:
  fixes f :: "(unit, 'a, 's) spec_monad"
  assumes "f \<bullet> s \<lbrace> Q \<rbrace>" "always_progress f"
  shows "\<exists>r t. can_end f s r t"
proof -
  obtain X where X: "run f s = Success X" using assms(1) by (cases "run f s") (simp_all add: runs_to.rep_eq)
  moreover have "run f s \<noteq> bot" using assms(2) unfolding always_progress.rep_eq by blast
  ultimately have "X \<noteq> {}" by (auto simp: bot_post_state_def)
  then obtain r t where "(r, t) \<in> X" by auto
  moreover obtain v where "r = Result v" by (cases r rule: exception_or_result_cases) auto
  ultimately show ?thesis using X unfolding can_end_def by blast
qed

text \<open>Every function of core.c ends in some state, because a platform call can always succeed.\<close>

named_theorems progress

lemma plat_some: "\<exists>v t. (v, t) \<in> plat_outcome ps ps' failed"
  unfolding plat_outcome_def by blast

lemma plat_ask_server_progress [progress]: "always_progress (agentic_plat_ask_server' a b c d)"
  unfolding agentic_plat_ask_server'_def by (intro always_progress_assume_result_and_state) (use plat_some in fast)

lemma plat_cut_off_progress [progress]: "always_progress (agentic_plat_cut_off' a b c)"
  unfolding agentic_plat_cut_off'_def by (intro always_progress_assume_result_and_state) (use plat_some in fast)

lemma plat_install_progress [progress]: "always_progress (agentic_plat_install' a b c d e)"
  unfolding agentic_plat_install'_def by (intro always_progress_assume_result_and_state) (use plat_some in fast)

lemma plat_map_progress [progress]: "always_progress (agentic_plat_map' a b c)"
  unfolding agentic_plat_map'_def by (intro always_progress_assume_result_and_state) (use plat_some in fast)

lemma plat_narrow_progress [progress]: "always_progress (agentic_plat_narrow' a b c)"
  unfolding agentic_plat_narrow'_def by (intro always_progress_assume_result_and_state) (use plat_some in fast)

lemma plat_resume_progress [progress]: "always_progress (agentic_plat_resume' a)"
  unfolding agentic_plat_resume'_def by (intro always_progress_assume_result_and_state) (use plat_some in fast)

lemma plat_revoke_progress [progress]: "always_progress (agentic_plat_revoke' a b)"
  unfolding agentic_plat_revoke'_def by (intro always_progress_assume_result_and_state) (use plat_some in fast)

lemma plat_suspend_progress [progress]: "always_progress (agentic_plat_suspend' a)"
  unfolding agentic_plat_suspend'_def by (intro always_progress_assume_result_and_state) (use plat_some in fast)

lemma plat_unmap_progress [progress]: "always_progress (agentic_plat_unmap' a b)"
  unfolding agentic_plat_unmap'_def by (intro always_progress_assume_result_and_state) (use plat_some in fast)

lemma plat_wipe_progress [progress]: "always_progress (agentic_plat_wipe' a)"
  unfolding agentic_plat_wipe'_def by (intro always_progress_assume_result_and_state) (use plat_some in fast)

method progress = (intro always_progress_intros progress allI impI conjI | assumption | (split if_split) | (split prod.split))+

lemma reply_progress [progress]: "always_progress (reply' x0 x1)"
  unfolding reply'_def by progress

lemma is_memory_progress [progress]: "always_progress (is_memory' x0)"
  unfolding is_memory'_def by progress

lemma admits_progress [progress]: "always_progress (admits' x0 x1)"
  unfolding admits'_def by progress

lemma suspend_progress [progress]: "always_progress (suspend' x0 x1)"
  unfolding suspend'_def by progress

lemma resume_progress [progress]: "always_progress (resume' x0 x1 x2)"
  unfolding resume'_def by progress

lemma must_wait_progress [progress]: "always_progress (must_wait' x0 x1)"
  unfolding must_wait'_def by progress

lemma begin_progress [progress]: "always_progress (begin' x0 x1 x2)"
  unfolding begin'_def by progress

lemma end_progress [progress]: "always_progress (end' x0 x1 x2 x3)"
  unfolding end'_def by progress

lemma holder_has_progress [progress]: "always_progress (holder_has' x0 x1 x2 x3)"
  unfolding holder_has'_def by progress

lemma memory_rights_progress [progress]: "always_progress (memory_rights' x0 x1 x2)"
  unfolding memory_rights'_def by progress

lemma has_client_progress [progress]: "always_progress (has_client' x0 x1)"
  unfolding has_client'_def by progress

lemma clean_up_endpoint_progress [progress]: "always_progress (clean_up_endpoint' x0 x1 x2 x3)"
  unfolding clean_up_endpoint'_def by progress

lemma reaches_progress [progress]: "always_progress (reaches' x0 x1 x2)"
  unfolding reaches'_def by progress

lemma cut_endpoint_progress [progress]: "always_progress (cut_endpoint' x0 x1 x2)"
  unfolding cut_endpoint'_def by progress

lemma cut_endpoints_progress [progress]: "always_progress (cut_endpoints' x0 x1 x2)"
  unfolding cut_endpoints'_def by progress

lemma reaches_server_progress [progress]: "always_progress (reaches_server' x0 x1 x2)"
  unfolding reaches_server'_def by progress

lemma leave_server_progress [progress]: "always_progress (leave_server' x0 x1 x2)"
  unfolding leave_server'_def by progress

lemma unmap_progress [progress]: "always_progress (unmap' x0 x1 x2)"
  unfolding unmap'_def by progress

lemma clean_up_buffer_progress [progress]: "always_progress (clean_up_buffer' x0 x1 x2)"
  unfolding clean_up_buffer'_def by progress

lemma clean_up_progress [progress]: "always_progress (clean_up' x0 x1 x2 x3 x4 x5)"
  unfolding clean_up'_def by progress

lemma cut_off_progress [progress]: "always_progress (cut_off' x0 x1 x2 x3)"
  unfolding cut_off'_def by progress

lemma raise_taint_progress [progress]: "always_progress (raise_taint' x0 x1 x2)"
  unfolding raise_taint'_def by progress

lemma evict_progress [progress]: "always_progress (evict' x0 x1 x2)"
  unfolding evict'_def by progress

lemma change_client_progress [progress]: "always_progress (change_client' x0 x1 x2)"
  unfolding change_client'_def by progress

lemma issue_progress [progress]: "always_progress (issue' x0 x1 x2 x3 x4)"
  unfolding issue'_def by progress

lemma use_badge_progress [progress]: "always_progress (use_badge' x0 x1)"
  unfolding use_badge'_def by progress

lemma has_buffer_progress [progress]: "always_progress (has_buffer' x0 x1 x2 x3)"
  unfolding has_buffer'_def by progress

lemma valid_rights_progress [progress]: "always_progress (valid_rights' x0)"
  unfolding valid_rights'_def by progress

lemma map_grant_progress [progress]: "always_progress (map_grant' x0 x1 x2 x3)"
  unfolding map_grant'_def by progress

lemma give_memory_progress [progress]: "always_progress (give_memory' x0 x1 x2 x3 x4)"
  unfolding give_memory'_def by progress

lemma valid_slot_progress [progress]: "always_progress (valid_slot' x0 x1 x2)"
  unfolding valid_slot'_def by progress

lemma agentic_grant_progress [progress]: "always_progress (agentic_grant' x0 x1 x2 x3)"
  unfolding agentic_grant'_def by progress

lemma agentic_mint_progress [progress]: "always_progress (agentic_mint' x0 x1 x2 x3 x4)"
  unfolding agentic_mint'_def by progress

lemma agentic_narrow_progress [progress]: "always_progress (agentic_narrow' x0 x1 x2 x3)"
  unfolding agentic_narrow'_def by progress

lemma agentic_revoke_progress [progress]: "always_progress (agentic_revoke' x0 x1 x2)"
  unfolding agentic_revoke'_def by progress

lemma agentic_taint_progress [progress]: "always_progress (agentic_taint' x0 x1 x2)"
  unfolding agentic_taint'_def by progress

lemma agentic_declassify_progress [progress]: "always_progress (agentic_declassify' x0 x1 x2 x3)"
  unfolding agentic_declassify'_def by progress

lemma request_progress: "always_progress (request_call m r)"
  by (cases r) (simp_all add: progress)

section \<open>What no request changes\<close>

text \<open>
  core.c never writes the kind, label or clearance of an object, or the numbers of domains and
  objects, once start-up is over. This holds whether or not platform calls fail. Nor does it
  decide whether they do. If none of them fails, all that has changed on the platform is what the calls
  are meant to change.

  \<open>fills m s t\<close>: no count of filled slots goes down, and a slot in which the kernel holds a grant is one that held a
  grant before, or is within the count.
\<close>

definition fills :: "agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "fills m s t \<longleftrightarrow> (\<forall>pd < 16. slots_C (get_c_pd s m pd) \<le> slots_C (get_c_pd t m pd) \<and>
    (\<forall>k. plat_caps (phantom_machine_state_'' t) pd k \<noteq> None \<longrightarrow>
       plat_caps (phantom_machine_state_'' s) pd k \<noteq> None \<or> 1 \<le> k \<and> k \<le> slots_C (get_c_pd t m pd)))"

lemma fills_trans: "fills m s t \<Longrightarrow> fills m t t' \<Longrightarrow> fills m s t'"
  unfolding fills_def by (meson order_trans)

definition fixed :: "agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "fixed m s t \<longleftrightarrow> plat_ok (phantom_machine_state_'' t) = plat_ok (phantom_machine_state_'' s) \<and>
    by_calls (phantom_machine_state_'' s) (phantom_machine_state_'' t) \<and> fills m s t \<and>
    pd_cnt t m = pd_cnt s m \<and> obj_cnt t m = obj_cnt s m \<and>
    (\<forall>ob. kind_C (get_c_obj t m ob) = kind_C (get_c_obj s m ob) \<and>
      label_C (get_c_obj t m ob) = label_C (get_c_obj s m ob) \<and>
      clearance_C (get_c_obj t m ob) = clearance_C (get_c_obj s m ob))"

lemma fixed_refl: "fixed m s s"
  and fixed_trans: "fixed m s t \<Longrightarrow> fixed m t t' \<Longrightarrow> fixed m s t'"
  unfolding fixed_def by (simp add: fills_def, auto intro: by_calls_trans fills_trans)

definition fixes_setup :: "agentic_monitor_C ptr \<Rightarrow> ('e::default, 'a, lifted_globals) spec_monad \<Rightarrow> bool" where
  "fixes_setup m f \<longleftrightarrow> (\<forall>s. f \<bullet> s ?\<lbrace> \<lambda>_ t. fixed m s t \<rbrace>)"

named_theorems setup_intros

lemma fixes_bind [setup_intros]:
  assumes f: "fixes_setup m f" and g: "\<And>v. fixes_setup m (g v)"
  shows "fixes_setup m (bind f g)"
  unfolding fixes_setup_def
proof (intro allI runs_to_partial_bind)
  fix s
  show "f \<bullet> s ?\<lbrace> \<lambda>r t. (\<forall>v. r = Result v \<longrightarrow> g v \<bullet> t ?\<lbrace> \<lambda>_. fixed m s \<rbrace>) \<and> (\<forall>e. r = Exception e \<longrightarrow> e \<noteq> default \<longrightarrow> fixed m s t) \<rbrace>"
    by (rule runs_to_partial_weaken[OF f[unfolded fixes_setup_def, rule_format]])
      (auto intro!: runs_to_partial_weaken[OF g[unfolded fixes_setup_def, rule_format]] intro: fixed_trans)
qed

lemma fixes_pure [setup_intros]:
  "fixes_setup m (return v)" "fixes_setup m (guard P)" "fixes_setup m (gets h)"
  unfolding fixes_setup_def
  by (auto intro!: runs_to_partial_weaken[OF runs_to_partial_guard] runs_to_partial_weaken[OF runs_to_partial_gets] fixed_refl)

lemma fixes_modify [setup_intros]: "(\<And>s. fixed m s (h s)) \<Longrightarrow> fixes_setup m (modify h)"
  unfolding fixes_setup_def by (auto intro!: runs_to_partial_weaken[OF runs_to_partial_modify])

lemma fixes_condition [setup_intros]:
  "fixes_setup m f \<Longrightarrow> fixes_setup m g \<Longrightarrow> fixes_setup m (condition P f g)"
  unfolding fixes_setup_def by (auto intro!: runs_to_partial_condition)

lemma fixes_while [setup_intros]:
  assumes body: "\<And>v. fixes_setup m (body v)"
  shows "fixes_setup m (whileLoop P body v)"
  unfolding fixes_setup_def
proof
  fix s
  show "whileLoop P body v \<bullet> s ?\<lbrace> \<lambda>_. fixed m s \<rbrace>"
    by (rule runs_to_partial_whileLoop[where I = "\<lambda>_. fixed m s"])
      (auto intro: fixed_refl intro!: runs_to_partial_weaken[OF body[unfolded fixes_setup_def, rule_format]] elim: fixed_trans)
qed

lemma fixes_finally [setup_intros]: "fixes_setup m f \<Longrightarrow> fixes_setup m (finally f)"
  unfolding fixes_setup_def by (auto simp: runs_to_partial_finally_iff elim!: runs_to_partial_weaken)

lemma fixes_liftE [setup_intros]: "fixes_setup m g \<Longrightarrow> fixes_setup m (liftE g)"
  unfolding fixes_setup_def by (auto intro!: runs_to_partial_liftE')

lemma fixes_throw [setup_intros]: "fixes_setup m (throw e)"
  unfolding fixes_setup_def by (simp add: fixed_refl)

lemma fixes_when [setup_intros]:
  "fixes_setup m h \<Longrightarrow> fixes_setup m (when P h)"
  "fixes_setup m h \<Longrightarrow> fixes_setup m (unless P h)"
  by (cases P; simp add: fixes_pure)+

lemma monitor_map_noop: "heap_agentic_monitor_C_map m (\<lambda>_. heap_agentic_monitor_C s m) s = s"
proof -
  have "heap_agentic_monitor_C_map m (\<lambda>_. heap_agentic_monitor_C s m) s =
      dedicated_heap_agentic_monitor_C_update (upd_fun m (\<lambda>old. merge_addressable_fields old (heap_agentic_monitor_C s m))) s"
    by (rule heap_agentic_monitor_C_map_scalar[where f = "\<lambda>_. heap_agentic_monitor_C s m"]) simp_all
  also have "\<dots> = dedicated_heap_agentic_monitor_C_update (upd_fun m (\<lambda>x. x)) s"
    by (rule dedicated_mon_upd_cong) (cases "dedicated_heap_agentic_monitor_C s m", simp add: heap_agentic_monitor_C_def)
  also have "\<dots> = s" by (cases s) (simp add: upd_fun_def)
  finally show ?thesis .
qed

lemma fupdate_outside: "\<not> n < CARD('n) \<Longrightarrow> fupdate n f a = a" for a :: "('a, 'n::finite) array"
  unfolding fupdate_def by (rule cart_eq[THEN iffD2]) auto

lemma fixed_map_object [setup_intros]:
  fixes ob :: "32 word"
  assumes "\<And>c. kind_C (f c) = kind_C c \<and> label_C (f c) = label_C c \<and> clearance_C (f c) = clearance_C c"
  shows "fixed m s (heap_agentic_monitor_C_map m (\<lambda>_. objects_C_update (fupdate (unat ob) f) (heap_agentic_monitor_C s m)) s)"
proof (cases "ob < 32")
  case True
  show ?thesis unfolding monitor_map_one_object[OF True] fixed_def fills_def using assms by simp
next
  case False
  then have "\<not> unat ob < 32" by (simp add: word_less_nat_alt)
  then have "objects_C_update (fupdate (unat ob) f) c = c" for c by (cases c) (simp add: fupdate_outside)
  then show ?thesis by (simp add: monitor_map_noop fixed_refl)
qed

lemma fixed_map_cap [setup_intros]:
  fixes pd sl :: "32 word"
  shows "fixed m s (heap_agentic_monitor_C_map m
    (\<lambda>_. pds_C_update (fupdate (unat pd) (caps_C_update (fupdate (unat sl) f))) (heap_agentic_monitor_C s m)) s)"
proof (cases "pd < 16 \<and> sl < 65")
  case True
  then show ?thesis by (simp add: monitor_map_one_cap fixed_def fills_def)
next
  case False
  then consider "\<not> unat pd < 16" | "\<not> unat sl < 65" by (auto simp: word_less_nat_alt)
  then have "pds_C_update (fupdate (unat pd) (caps_C_update (fupdate (unat sl) f))) c = c" for c
  proof cases
    case 1
    then show ?thesis by (cases c) (simp add: fupdate_outside)
  next
    case 2
    then have "caps_C_update (fupdate (unat sl) f) d = d" for d by (cases d) (simp add: fupdate_outside)
    then have "caps_C_update (fupdate (unat sl) f) = (\<lambda>d. d)" by blast
    then show ?thesis by (cases c) (simp add: fupdate_def)
  qed
  then show ?thesis by (simp add: monitor_map_noop fixed_refl)
qed

lemma fixes_platform:
  assumes "\<And>s v t'. (v, t') \<in> F s \<Longrightarrow> plat_ok t' = plat_ok (phantom_machine_state_'' s)"
    and "\<And>s v t'. (v, t') \<in> F s \<Longrightarrow> by_calls (phantom_machine_state_'' s) t'"
    and "\<And>s v t' pd k. (v, t') \<in> F s \<Longrightarrow> plat_caps t' pd k \<noteq> None \<Longrightarrow> plat_caps (phantom_machine_state_'' s) pd k \<noteq> None"
  shows "fixes_setup m (assume_result_and_state (\<lambda>s. {(v, s'). \<exists>t'. (v, t') \<in> F s \<and> s' = s\<lparr>phantom_machine_state_'' := t'\<rparr>}))"
  unfolding fixes_setup_def
  by (auto intro!: runs_to_partial_weaken[OF runs_to_partial_assume_result_and_state] simp: fixed_def fills_def assms)

lemmas plat_ops = plat_set_cap_def plat_do_install_def plat_do_revoke_def plat_do_set_rights_def plat_do_suspend_def
  plat_do_resume_def plat_do_map_def plat_do_unmap_def plat_do_wipe_def plat_do_ask_server_def

method fixes_setup = (intro setup_intros allI impI conjI | assumption | (split if_split) | (split prod.split)
  | (simp; fail) | (simp add: fixed_def fills_def fun_upd_def; fail))+

lemma plat_ask_server_setup [setup_intros]: "fixes_setup m (agentic_plat_ask_server' a b c d)"
  unfolding agentic_plat_ask_server'_def
  by (rule fixes_platform; (erule by_plat_call | (auto simp: plat_outcome_def plat_ops plat_less_cap_def plat_less_access_def plat_part_answer_def split: if_splits; fail)))

lemma plat_cut_off_setup [setup_intros]: "fixes_setup m (agentic_plat_cut_off' a b c)"
  unfolding agentic_plat_cut_off'_def
  by (rule fixes_platform; (erule by_plat_call | (auto simp: plat_outcome_def plat_ops plat_less_cap_def plat_less_access_def plat_part_answer_def split: if_splits; fail)))

lemma plat_map_setup [setup_intros]: "fixes_setup m (agentic_plat_map' a b c)"
  unfolding agentic_plat_map'_def
  by (rule fixes_platform; (erule by_plat_call | (auto simp: plat_outcome_def plat_ops plat_less_cap_def plat_less_access_def plat_part_answer_def split: if_splits; fail)))

lemma plat_narrow_setup [setup_intros]: "fixes_setup m (agentic_plat_narrow' a b c)"
  unfolding agentic_plat_narrow'_def
  by (rule fixes_platform; (erule by_plat_call | (auto simp: plat_outcome_def plat_ops plat_less_cap_def plat_less_access_def plat_part_answer_def split: if_splits; fail)))

lemma plat_resume_setup [setup_intros]: "fixes_setup m (agentic_plat_resume' a)"
  unfolding agentic_plat_resume'_def
  by (rule fixes_platform; (erule by_plat_call | (auto simp: plat_outcome_def plat_ops plat_less_cap_def plat_less_access_def plat_part_answer_def split: if_splits; fail)))

lemma plat_revoke_setup [setup_intros]: "fixes_setup m (agentic_plat_revoke' a b)"
  unfolding agentic_plat_revoke'_def
  by (rule fixes_platform; (erule by_plat_call | (auto simp: plat_outcome_def plat_ops plat_less_cap_def plat_less_access_def plat_part_answer_def split: if_splits; fail)))

lemma plat_suspend_setup [setup_intros]: "fixes_setup m (agentic_plat_suspend' a)"
  unfolding agentic_plat_suspend'_def
  by (rule fixes_platform; (erule by_plat_call | (auto simp: plat_outcome_def plat_ops plat_less_cap_def plat_less_access_def plat_part_answer_def split: if_splits; fail)))

lemma plat_unmap_setup [setup_intros]: "fixes_setup m (agentic_plat_unmap' a b)"
  unfolding agentic_plat_unmap'_def
  by (rule fixes_platform; (erule by_plat_call | (auto simp: plat_outcome_def plat_ops plat_less_cap_def plat_less_access_def plat_part_answer_def split: if_splits; fail)))

lemma plat_wipe_setup [setup_intros]: "fixes_setup m (agentic_plat_wipe' a)"
  unfolding agentic_plat_wipe'_def
  by (rule fixes_platform; (erule by_plat_call | (auto simp: plat_outcome_def plat_ops plat_less_cap_def plat_less_access_def plat_part_answer_def split: if_splits; fail)))

lemma reply_setup [setup_intros]: "fixes_setup m (reply' x0 x1)"
  unfolding reply'_def by fixes_setup

lemma is_memory_setup [setup_intros]: "fixes_setup m (is_memory' x0)"
  unfolding is_memory'_def by fixes_setup

lemma admits_setup [setup_intros]: "fixes_setup m (admits' x0 x1)"
  unfolding admits'_def by fixes_setup

lemma suspend_setup [setup_intros]: "fixes_setup x0 (suspend' x0 x1)"
  unfolding suspend'_def by fixes_setup

lemma resume_setup [setup_intros]: "fixes_setup x0 (resume' x0 x1 x2)"
  unfolding resume'_def by fixes_setup

lemma must_wait_setup [setup_intros]: "fixes_setup m (must_wait' x0 x1)"
  unfolding must_wait'_def by fixes_setup

lemma begin_setup [setup_intros]: "fixes_setup x0 (begin' x0 x1 x2)"
  unfolding begin'_def by fixes_setup

lemma end_setup [setup_intros]: "fixes_setup x0 (end' x0 x1 x2 x3)"
  unfolding end'_def by fixes_setup

lemma holder_has_setup [setup_intros]: "fixes_setup x0 (holder_has' x0 x1 x2 x3)"
  unfolding holder_has'_def by fixes_setup

lemma memory_rights_setup [setup_intros]: "fixes_setup x0 (memory_rights' x0 x1 x2)"
  unfolding memory_rights'_def by fixes_setup

lemma has_client_setup [setup_intros]: "fixes_setup x0 (has_client' x0 x1)"
  unfolding has_client'_def by fixes_setup

lemma clean_up_endpoint_setup [setup_intros]: "fixes_setup m (clean_up_endpoint' x0 x1 x2 x3)"
  unfolding clean_up_endpoint'_def by fixes_setup

lemma reaches_setup [setup_intros]: "fixes_setup x0 (reaches' x0 x1 x2)"
  unfolding reaches'_def by fixes_setup

lemma cut_endpoint_setup [setup_intros]: "fixes_setup m (cut_endpoint' x0 x1 x2)"
  unfolding cut_endpoint'_def by fixes_setup

lemma cut_endpoints_setup [setup_intros]: "fixes_setup x0 (cut_endpoints' x0 x1 x2)"
  unfolding cut_endpoints'_def by fixes_setup

lemma reaches_server_setup [setup_intros]: "fixes_setup x0 (reaches_server' x0 x1 x2)"
  unfolding reaches_server'_def by fixes_setup

lemma leave_server_setup [setup_intros]: "fixes_setup x0 (leave_server' x0 x1 x2)"
  unfolding leave_server'_def by fixes_setup

lemma unmap_setup [setup_intros]: "fixes_setup x0 (unmap' x0 x1 x2)"
  unfolding unmap'_def by fixes_setup

lemma clean_up_buffer_setup [setup_intros]: "fixes_setup x0 (clean_up_buffer' x0 x1 x2)"
  unfolding clean_up_buffer'_def by fixes_setup

lemma clean_up_setup [setup_intros]: "fixes_setup x0 (clean_up' x0 x1 x2 x3 x4 x5)"
  unfolding clean_up'_def by fixes_setup

lemma cut_off_setup [setup_intros]: "fixes_setup x0 (cut_off' x0 x1 x2 x3)"
  unfolding cut_off'_def by fixes_setup

lemma raise_taint_setup [setup_intros]: "fixes_setup x0 (raise_taint' x0 x1 x2)"
  unfolding raise_taint'_def by fixes_setup

lemma evict_setup [setup_intros]: "fixes_setup x0 (evict' x0 x1 x2)"
  unfolding evict'_def by fixes_setup

lemma change_client_setup [setup_intros]: "fixes_setup x0 (change_client' x0 x1 x2)"
  unfolding change_client'_def by fixes_setup

text \<open>\<open>issue\<close> alone fills a slot. It counts the slot when the platform call has succeeded.\<close>

lemma install_same: "plat_ok (plat_do_install d k ob rs b ps) = plat_ok ps"
  by (simp add: plat_do_install_def plat_set_cap_def)

lemma install_caps: "plat_caps (plat_do_install d k ob rs b ps) d' k' = (if d' = d \<and> k' = k then Some (ob, rs, b) else plat_caps ps d' k')"
  by (simp add: plat_do_install_def plat_set_cap_def)

lemma install_by_calls: "by_calls ps (plat_do_install d k x r b ps)"
proof (rule by_plat_call(3))
  show "(1, plat_do_install d k x r b ps) \<in> plat_outcome ps (plat_do_install d k x r b ps) {}" unfolding plat_outcome_def by (rule UnI1) (rule singletonI)
qed

lemma one_more: "\<not> 64 \<le> x \<Longrightarrow> 1 \<le> x + 1 \<and> x \<le> x + 1" for x :: "32 word"
  by unat_arith auto

lemma fixes_issue: "issue' m holder ob rs b \<bullet> s ?\<lbrace> \<lambda>_ t. fixed m s t \<rbrace>"
  unfolding issue'_def
  supply agentic_plat_install'_gen[THEN runs_to_partial_of_runs_to, runs_to_vcg]
    reply'_spec[THEN runs_to_partial_of_runs_to, runs_to_vcg]
  apply runs_to_vcg
  apply (simp_all only: fixed_refl)
  subgoal premises p
  proof -
    let ?sl = "slots_C (get_c_pd s m holder) + 1"
    have c: "by_calls (phantom_machine_state_'' s) (plat_do_install holder ?sl ob rs b (phantom_machine_state_'' s))"
      by (rule install_by_calls)
    note o = install_same install_caps
    have n: "1 \<le> ?sl" "slots_C (get_c_pd s m holder) \<le> ?sl" using one_more[OF p(4)] by blast+
    show ?thesis unfolding field_lvalue_caps_nest[OF p(1,5)] cap_fields_upd fixed_def fills_def
      apply (intro conjI allI impI)
      apply (simp add: o; fail)
      apply (simp add: c; fail)
      subgoal for pd by (cases "pd = holder") (use n(2) p(1) in \<open>simp_all add: upd_fun_def\<close>)
      subgoal for pd k by (cases "pd = holder"; cases "k = ?sl") (use n(1) p(1) in \<open>simp_all add: o upd_fun_def\<close>)
      by simp_all
  qed
  done

lemma issue_setup [setup_intros]: "fixes_setup x0 (issue' x0 x1 x2 x3 x4)"
  unfolding fixes_setup_def using fixes_issue by blast

lemma use_badge_setup [setup_intros]: "fixes_setup m (use_badge' x0 x1)"
  unfolding use_badge'_def by fixes_setup

lemma has_buffer_setup [setup_intros]: "fixes_setup x0 (has_buffer' x0 x1 x2 x3)"
  unfolding has_buffer'_def by fixes_setup

lemma valid_rights_setup [setup_intros]: "fixes_setup m (valid_rights' x0)"
  unfolding valid_rights'_def by fixes_setup

lemma map_grant_setup [setup_intros]: "fixes_setup x0 (map_grant' x0 x1 x2 x3)"
  unfolding map_grant'_def by fixes_setup

lemma give_memory_setup [setup_intros]: "fixes_setup x0 (give_memory' x0 x1 x2 x3 x4)"
  unfolding give_memory'_def by fixes_setup

lemma valid_slot_setup [setup_intros]: "fixes_setup x0 (valid_slot' x0 x1 x2)"
  unfolding valid_slot'_def by fixes_setup

lemma agentic_grant_setup [setup_intros]: "fixes_setup x0 (agentic_grant' x0 x1 x2 x3)"
  unfolding agentic_grant'_def by fixes_setup

lemma agentic_mint_setup [setup_intros]: "fixes_setup x0 (agentic_mint' x0 x1 x2 x3 x4)"
  unfolding agentic_mint'_def by fixes_setup

lemma agentic_narrow_setup [setup_intros]: "fixes_setup x0 (agentic_narrow' x0 x1 x2 x3)"
  unfolding agentic_narrow'_def by fixes_setup

lemma agentic_revoke_setup [setup_intros]: "fixes_setup x0 (agentic_revoke' x0 x1 x2)"
  unfolding agentic_revoke'_def by fixes_setup

lemma agentic_taint_setup [setup_intros]: "fixes_setup x0 (agentic_taint' x0 x1 x2)"
  unfolding agentic_taint'_def by fixes_setup

lemma agentic_declassify_setup [setup_intros]: "fixes_setup x0 (agentic_declassify' x0 x1 x2 x3)"
  unfolding agentic_declassify'_def by fixes_setup

lemma request_setup: "fixes_setup m (request_call m r)"
  by (cases r) (simp_all add: setup_intros)

lemma can_end_fixed: "can_end (request_call m r) s rep t \<Longrightarrow> fixed m s t"
  using request_setup[of m r] unfolding can_end_def fixes_setup_def runs_to_partial.rep_eq
  by (metis (no_types, lifting) holds_partial_post_state.simps(2) case_prodD)

end
