(*
 * The summary of the C state, and what core.c's helpers up to clean_up do to it, whatever the
 * platform calls return.
 *)

theory Agentic_C_Failure_Helpers
  imports Agentic_C_Setup Agentic_C_Failure_View
begin

section \<open>The summary of a C state\<close>

text \<open>An index out of range gives a fixed value, so that a write in range changes one entry.\<close>

definition view :: "agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> view" where
  "view m s = (let ps = phantom_machine_state_'' s in \<lparr>
    v_pds = pd_cnt s m,
    v_obs = obj_cnt s m,
    v_stop = plat_can_stop ps,
    v_taint = (\<lambda>q. if q < 16 then taint_C (get_c_pd s m q) else 0),
    v_slots = (\<lambda>q. if q < 16 then slots_C (get_c_pd s m q) else 0),
    v_failed = (\<lambda>q. q < 16 \<and> failed_C (get_c_pd s m q) \<noteq> 0),
    v_susp = (\<lambda>q. if q < 16 then suspensions_C (get_c_pd s m q) else 0),
    v_live = (\<lambda>q sl. q < 16 \<and> sl < 65 \<and> live_C (get_c_cap s m q sl) \<noteq> 0),
    v_obj = (\<lambda>q sl. if q < 16 \<and> sl < 65 then object_C (get_c_cap s m q sl) else 0),
    v_rights = (\<lambda>q sl. if q < 16 \<and> sl < 65 then rights_C (get_c_cap s m q sl) else 0),
    v_buf = (\<lambda>ob. ob < 32 \<and> to_kind (kind_C (get_c_obj s m ob)) = Buffer),
    v_mem = (\<lambda>ob. ob < 32 \<and> to_kind (kind_C (get_c_obj s m ob)) \<in> {Buffer, Store}),
    v_open = (\<lambda>ob. ob < 32 \<and> to_kind (kind_C (get_c_obj s m ob)) = Sanitiser),
    v_label = (\<lambda>ob. if ob < 32 then label_C (get_c_obj s m ob) else 0),
    v_clear = (\<lambda>ob. if ob < 32 then clearance_C (get_c_obj s m ob) else 0),
    v_server = (\<lambda>ob. if ob < 32 then server_C (get_c_obj s m ob) else 0),
    v_mapped = (\<lambda>ob q. ob < 32 \<and> q < 16 \<and> mapped_C (get_c_obj s m ob).[unat q] \<noteq> 0),
    v_run = plat_running ps,
    v_caps = plat_caps ps,
    v_access = plat_access ps\<rparr>)"

lemma view_sel [simp]:
  "v_pds (view m s) = pd_cnt s m"
  "v_obs (view m s) = obj_cnt s m"
  "v_stop (view m s) = plat_can_stop (phantom_machine_state_'' s)"
  "v_run (view m s) = plat_running (phantom_machine_state_'' s)"
  "v_caps (view m s) = plat_caps (phantom_machine_state_'' s)"
  "v_access (view m s) = plat_access (phantom_machine_state_'' s)"
  by (simp_all add: view_def Let_def)

lemma view_pd:
  assumes "q < 16"
  shows "v_taint (view m s) q = taint_C (get_c_pd s m q)"
    and "v_slots (view m s) q = slots_C (get_c_pd s m q)"
    and "v_failed (view m s) q \<longleftrightarrow> failed_C (get_c_pd s m q) \<noteq> 0"
    and "v_susp (view m s) q = suspensions_C (get_c_pd s m q)"
    and "slot_in (view m s) q sl \<longleftrightarrow> 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m q)"
  using assms by (simp_all add: view_def Let_def slot_in_def)

lemma view_cap:
  assumes "q < 16" "sl < 65"
  shows "v_live (view m s) q sl \<longleftrightarrow> live_C (get_c_cap s m q sl) \<noteq> 0"
    and "v_obj (view m s) q sl = object_C (get_c_cap s m q sl)"
    and "v_rights (view m s) q sl = rights_C (get_c_cap s m q sl)"
  using assms by (simp_all add: view_def Let_def)

lemma view_obj:
  assumes "ob < 32"
  shows "v_buf (view m s) ob \<longleftrightarrow> to_kind (kind_C (get_c_obj s m ob)) = Buffer"
    and "v_mem (view m s) ob \<longleftrightarrow> to_kind (kind_C (get_c_obj s m ob)) \<in> {Buffer, Store}"
    and "v_open (view m s) ob \<longleftrightarrow> to_kind (kind_C (get_c_obj s m ob)) = Sanitiser"
    and "v_label (view m s) ob = label_C (get_c_obj s m ob)"
    and "v_clear (view m s) ob = clearance_C (get_c_obj s m ob)"
    and "v_server (view m s) ob = server_C (get_c_obj s m ob)"
    and "q < 16 \<Longrightarrow> v_mapped (view m s) ob q \<longleftrightarrow> mapped_C (get_c_obj s m ob).[unat q] \<noteq> 0"
  using assms by (simp_all add: view_def Let_def)

lemma view_phantom:
  "view m (s\<lparr>phantom_machine_state_'' := ps\<rparr>) =
    (view m s)\<lparr>v_stop := plat_can_stop ps, v_run := plat_running ps, v_caps := plat_caps ps,
      v_access := plat_access ps\<rparr>"
  by (simp add: view_def Let_def cong: if_cong)

lemma view_pd_any:
  assumes pd: "pd < 16"
  shows "view m (dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) f) s) =
    (let d = f (dedicated_heap_agentic_pd_C s (pd_ptr m pd)) in (view m s)\<lparr>
      v_taint := (v_taint (view m s))(pd := taint_C d), v_slots := (v_slots (view m s))(pd := slots_C d),
      v_failed := (v_failed (view m s))(pd := failed_C d \<noteq> 0),
      v_susp := (v_susp (view m s))(pd := suspensions_C d)\<rparr>)"
proof -
  let ?t = "dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) f) s"
    and ?d = "f (dedicated_heap_agentic_pd_C s (pd_ptr m pd))"
  have c: "taint_C (get_c_pd ?t m q) = (if q = pd then taint_C ?d else taint_C (get_c_pd s m q))"
      "slots_C (get_c_pd ?t m q) = (if q = pd then slots_C ?d else slots_C (get_c_pd s m q))"
      "suspensions_C (get_c_pd ?t m q) = (if q = pd then suspensions_C ?d else suspensions_C (get_c_pd s m q))"
      "failed_C (get_c_pd ?t m q) = (if q = pd then failed_C ?d else failed_C (get_c_pd s m q))"
    if "q < 16" for q
    by (simp_all only: pd_scalars_upd pd_ptr_eq_iff[OF that pd])
  have f: "(\<lambda>q. q < 16 \<and> failed_C (get_c_pd ?t m q) \<noteq> 0) =
      (\<lambda>q. q < 16 \<and> failed_C (get_c_pd s m q) \<noteq> 0)(pd := failed_C ?d \<noteq> 0)"
  proof (rule ext)
    fix q
    show "(q < 16 \<and> failed_C (get_c_pd ?t m q) \<noteq> 0) =
        ((\<lambda>q. q < 16 \<and> failed_C (get_c_pd s m q) \<noteq> 0)(pd := failed_C ?d \<noteq> 0)) q"
      using c(4)[of q] pd by (cases "q < 16"; cases "q = pd") simp_all
  qed
  show ?thesis
    unfolding Let_def
    by (rule view.equality; (simp only: view_def Let_def f view.select_convs view.update_convs)?; ((rule ext)+)?)
      (use pd in \<open>simp_all add: view_def Let_def c cong: if_cong\<close>)
qed

lemma view_pd_upd:
  assumes pd: "pd < 16"
  shows "view m (dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (suspensions_C_update f)) s) =
      (view m s)\<lparr>v_susp := (v_susp (view m s))(pd := f (v_susp (view m s) pd))\<rparr>"
    and "view m (dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (failed_C_update (\<lambda>_. b))) s) =
      (view m s)\<lparr>v_failed := (v_failed (view m s))(pd := b \<noteq> 0)\<rparr>"
    and "view m (dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (taint_C_update g)) s) =
      (view m s)\<lparr>v_taint := (v_taint (view m s))(pd := g (v_taint (view m s) pd))\<rparr>"
    and "view m (dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (slots_C_update h)) s) =
      (view m s)\<lparr>v_slots := (v_slots (view m s))(pd := h (v_slots (view m s) pd))\<rparr>"
  by (simp_all add: view_pd_any[OF pd] pd_scalars_dedicated flip: view_pd[OF pd])

lemma view_cap_upd:
  assumes pd: "pd < 16" and sl: "sl < 65"
  shows "view m (heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := g (h (cap_ptr m pd sl)))) s) =
    (let c = g (get_c_cap s m pd sl) in (view m s)\<lparr>
      v_live := (v_live (view m s))(pd := (v_live (view m s) pd)(sl := live_C c \<noteq> 0)),
      v_obj := (v_obj (view m s))(pd := (v_obj (view m s) pd)(sl := object_C c)),
      v_rights := (v_rights (view m s))(pd := (v_rights (view m s) pd)(sl := rights_C c))\<rparr>)"
proof -
  have "view m t = (view m s)\<lparr>
      v_live := (v_live (view m s))(pd := (v_live (view m s) pd)(sl := live_C c \<noteq> 0)),
      v_obj := (v_obj (view m s))(pd := (v_obj (view m s) pd)(sl := object_C c)),
      v_rights := (v_rights (view m s))(pd := (v_rights (view m s) pd)(sl := rights_C c))\<rparr>"
    if caps: "\<And>q k. q < 16 \<Longrightarrow> k < 65 \<Longrightarrow> get_c_cap t m q k = (if q = pd \<and> k = sl then c else get_c_cap s m q k)"
      and rest: "heap_agentic_object_C t = heap_agentic_object_C s"
        "phantom_machine_state_'' t = phantom_machine_state_'' s" "pd_cnt t m = pd_cnt s m" "obj_cnt t m = obj_cnt s m"
        "\<And>q. taint_C (get_c_pd t m q) = taint_C (get_c_pd s m q)" "\<And>q. slots_C (get_c_pd t m q) = slots_C (get_c_pd s m q)"
        "\<And>q. failed_C (get_c_pd t m q) = failed_C (get_c_pd s m q)"
        "\<And>q. suspensions_C (get_c_pd t m q) = suspensions_C (get_c_pd s m q)" for t c
    unfolding view_def Let_def rest
    by (rule view.equality) (use pd sl in \<open>auto simp: fun_eq_iff caps cong: conj_cong\<close>)
  from this[of "heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := g (h (cap_ptr m pd sl)))) s" "g (get_c_cap s m pd sl)"]
  show ?thesis
    unfolding Let_def using cap_ptr_eq_iff[OF _ pd _ sl, of _ _ m] by (simp del: field_lvalue_append)
qed

lemma view_mapped_upd:
  assumes pd: "pd < 16" and ob: "ob < 32"
  shows "view m (heap_agentic_object_C_update (\<lambda>h. h(obj_ptr m ob :=
        mapped_C_update (\<lambda>a. Arrays.update a (unat pd) b) (h (obj_ptr m ob)))) s) =
    (view m s)\<lparr>v_mapped := (v_mapped (view m s))(ob := (v_mapped (view m s) ob)(pd := b \<noteq> 0))\<rparr>"
proof -
  have n: "unat q < CARD(16)" if "q < (16 :: 32 word)" for q using that by (simp add: word_less_nat_alt)
  have i: "(Arrays.update a (unat pd) b).[unat q] = (if q = pd then b else a.[unat q])"
    if "q < 16" for q and a :: "8 word[16]"
  proof (cases "q = pd")
    case True
    then show ?thesis using index_update[OF n[OF pd]] by simp
  next
    case False
    then have "unat pd \<noteq> unat q" by (metis word_unat_eq_iff)
    then show ?thesis using index_update2[OF n[OF that], of "unat pd"] False by simp
  qed
  have "view m t = (view m s)\<lparr>v_mapped := (v_mapped (view m s))(ob := (v_mapped (view m s) ob)(pd := b \<noteq> 0))\<rparr>"
    if objs: "\<And>x. x < 32 \<Longrightarrow> get_c_obj t m x = (if x = ob then mapped_C_update (\<lambda>a. Arrays.update a (unat pd) b) (get_c_obj s m ob) else get_c_obj s m x)"
      and rest: "heap_agentic_cap_C t = heap_agentic_cap_C s"
        "phantom_machine_state_'' t = phantom_machine_state_'' s" "pd_cnt t m = pd_cnt s m" "obj_cnt t m = obj_cnt s m"
        "\<And>q. taint_C (get_c_pd t m q) = taint_C (get_c_pd s m q)" "\<And>q. slots_C (get_c_pd t m q) = slots_C (get_c_pd s m q)"
        "\<And>q. failed_C (get_c_pd t m q) = failed_C (get_c_pd s m q)"
        "\<And>q. suspensions_C (get_c_pd t m q) = suspensions_C (get_c_pd s m q)" for t
    unfolding view_def Let_def rest
    by (rule view.equality) (use pd ob i in \<open>auto simp: fun_eq_iff objs cong: conj_cong split: if_splits\<close>)
  from this[of "heap_agentic_object_C_update (\<lambda>h. h(obj_ptr m ob := mapped_C_update (\<lambda>a. Arrays.update a (unat pd) b) (h (obj_ptr m ob)))) s"]
  show ?thesis using obj_ptr_eq_iff[OF _ ob, of _ m] by (simp del: field_lvalue_append)
qed

lemma view_badge_upd:
  assumes ob: "ob < 32"
  shows "view m (heap_agentic_object_C_update (\<lambda>h. h(obj_ptr m ob := badge_used_C_update g (h (obj_ptr m ob)))) s) =
    view m s"
proof -
  have "view m t = view m s"
    if objs: "\<And>x. x < 32 \<Longrightarrow> get_c_obj t m x = (if x = ob then badge_used_C_update g (get_c_obj s m ob) else get_c_obj s m x)"
      and rest: "heap_agentic_cap_C t = heap_agentic_cap_C s"
        "phantom_machine_state_'' t = phantom_machine_state_'' s" "pd_cnt t m = pd_cnt s m" "obj_cnt t m = obj_cnt s m"
        "\<And>q. taint_C (get_c_pd t m q) = taint_C (get_c_pd s m q)" "\<And>q. slots_C (get_c_pd t m q) = slots_C (get_c_pd s m q)"
        "\<And>q. failed_C (get_c_pd t m q) = failed_C (get_c_pd s m q)"
        "\<And>q. suspensions_C (get_c_pd t m q) = suspensions_C (get_c_pd s m q)" for t
    unfolding view_def Let_def rest
    by (rule view.equality) (use ob in \<open>auto simp: fun_eq_iff objs cong: conj_cong split: if_splits\<close>)
  from this[of "heap_agentic_object_C_update (\<lambda>h. h(obj_ptr m ob := badge_used_C_update g (h (obj_ptr m ob)))) s"]
  show ?thesis using obj_ptr_eq_iff[OF _ ob, of _ m] by (simp del: field_lvalue_append)
qed

text \<open>What holds at every point, and between requests. \<open>stp\<close> says whether suspending always works.\<close>

definition mid :: "agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "mid m s \<longleftrightarrow> mon_valid s m \<and> vstruct (view m s)"

definition safe_inv :: "bool \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "safe_inv stp m s \<longleftrightarrow> mon_valid s m \<and> vinv (view m s) \<and> v_stop (view m s) = stp"

lemma midD:
  assumes "mid m s"
  shows "mon_valid s m" "vstruct (view m s)" "pd_cnt s m \<le> 16" "obj_cnt s m \<le> 32"
    and "pd < pd_cnt s m \<Longrightarrow> pd < 16"
    and "ob < obj_cnt s m \<Longrightarrow> ob < 32"
proof -
  show mv: "mon_valid s m" "vstruct (view m s)" using assms unfolding mid_def by simp_all
  then show le: "pd_cnt s m \<le> 16" "obj_cnt s m \<le> 32" unfolding vstruct_def by simp_all
  show "pd < pd_cnt s m \<Longrightarrow> pd < 16" using le(1) by (rule order.strict_trans2[rotated])
  show "ob < obj_cnt s m \<Longrightarrow> ob < 32" using le(2) by (rule order.strict_trans2[rotated])
qed

lemma mid_slots:
  assumes md: "mid m s" and pd: "pd < pd_cnt s m"
  shows "slots_C (get_c_pd s m pd) \<le> 64"
    and "1 \<le> sl \<Longrightarrow> sl \<le> slots_C (get_c_pd s m pd) \<Longrightarrow> object_C (get_c_cap s m pd sl) < obj_cnt s m"
    and "1 \<le> sl \<Longrightarrow> sl \<le> slots_C (get_c_pd s m pd) \<Longrightarrow> object_C (get_c_cap s m pd sl) < 32"
    and "1 \<le> sl \<Longrightarrow> sl \<le> slots_C (get_c_pd s m pd) \<Longrightarrow> sl < 65"
    and "caps_in_bounds s m pd"
proof -
  note p16 = midD(5)[OF md pd] and st = midD(2)[OF md]
  show le: "slots_C (get_c_pd s m pd) \<le> 64" using vstruct_pd(1)[OF st, of pd] pd by (simp add: view_pd[OF p16])
  show a: "sl < 65" if "sl \<le> slots_C (get_c_pd s m pd)" for sl :: "32 word"
    using loop_step(1)[OF that le] by simp
  show b: "object_C (get_c_cap s m pd sl) < obj_cnt s m"
    if "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)" for sl
    using vstruct_slot(1)[OF st, of pd sl] pd that by (simp add: view_pd[OF p16] view_cap[OF p16 a[OF that(2)]])
  show c: "object_C (get_c_cap s m pd sl) < 32" if "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)" for sl
    by (rule midD(6)[OF md b[OF that]])
  show "caps_in_bounds s m pd" unfolding caps_in_bounds_def using le c by blast
qed

section \<open>The platform calls\<close>

lemma plat_can_stop_updates [simp]:
  "plat_can_stop (plat_do_suspend pd ps) = plat_can_stop ps"
  "plat_can_stop (plat_do_resume pd ps) = plat_can_stop ps"
  "plat_can_stop (plat_do_map pd ob rs ps) = plat_can_stop ps"
  "plat_can_stop (plat_do_unmap pd ob ps) = plat_can_stop ps"
  "plat_can_stop (plat_do_wipe ob ps) = plat_can_stop ps"
  "plat_can_stop (plat_do_ask_server ep b dr ab ps) = plat_can_stop ps"
  "plat_can_stop (plat_do_install pd sl ob rs b ps) = plat_can_stop ps"
  "plat_can_stop (plat_do_revoke pd sl ps) = plat_can_stop ps"
  "plat_can_stop (plat_do_set_rights pd sl rs ps) = plat_can_stop ps"
  by (simp_all add: plat_do_suspend_def plat_do_resume_def plat_do_map_def
      plat_do_install_def plat_do_revoke_def plat_do_set_rights_def plat_set_cap_def
      plat_do_unmap_def plat_do_wipe_def plat_do_ask_server_def)

lemma agentic_plat_suspend'_stops:
  "agentic_plat_suspend' pd \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r = 1 \<and> s' = s\<lparr>phantom_machine_state_'' := plat_do_suspend pd (phantom_machine_state_'' s)\<rparr>) \<or>
                 (r = 0 \<and> s' = s \<and> \<not> plat_can_stop (phantom_machine_state_'' s)) \<rbrace>"
  unfolding agentic_plat_suspend'_def by runs_to_vcg (auto simp: plat_outcome_def split: if_splits)

lemma plat_less_cap_view:
  assumes "ps' \<in> plat_less_cap pd sl ps"
  obtains c where "less_cap (plat_caps ps pd sl) c"
    "ps' = ps\<lparr>plat_caps := (plat_caps ps)(pd := (plat_caps ps pd)(sl := c))\<rparr>"
proof -
  consider "ps' = ps" | "ps' = plat_do_revoke pd sl ps"
    | r where "ps' = plat_do_set_rights pd sl r ps"
        "\<forall>ob old b. plat_caps ps pd sl = Some (ob, old, b) \<longrightarrow> r AND NOT old = 0"
    using assms unfolding plat_less_cap_def by blast
  then show thesis
  proof cases
    case 1
    then show thesis by (intro that[of "plat_caps ps pd sl"]) (auto simp: less_cap_def)
  next
    case 2
    then show thesis by (intro that[of None]) (simp_all add: less_cap_def plat_do_revoke_def plat_set_cap_def)
  next
    case (3 r)
    then show thesis
      by (intro that[of "map_option (\<lambda>(ob, _, b). (ob, r, b)) (plat_caps ps pd sl)"])
        (auto simp: less_cap_def within_def plat_do_set_rights_def plat_set_cap_def)
  qed
qed

lemma plat_less_access_view:
  assumes "ps' \<in> plat_less_access pd ob ps"
  obtains a where "within a (plat_access ps ob pd)"
    "ps' = ps\<lparr>plat_access := (plat_access ps)(ob := (plat_access ps ob)(pd := a))\<rparr>"
proof -
  consider "ps' = ps" | r where "ps' = plat_do_map pd ob r ps" "r AND NOT (plat_access ps ob pd) = 0"
    using assms unfolding plat_less_access_def by blast
  then show thesis
  proof cases
    case 1
    then show thesis by (intro that[of "plat_access ps ob pd"]) simp_all
  next
    case (2 r)
    then show thesis by (intro that[of r]) (simp_all add: within_def plat_do_map_def)
  qed
qed

text \<open>A call that only changes what a server has queued, or a buffer's contents, is not seen.\<close>

lemma agentic_plat_wipe'_view:
  "agentic_plat_wipe' ob \<bullet> s \<lbrace> \<lambda>Res r t. view m t = view m s \<and> mon_valid t m = mon_valid s m \<rbrace>"
  supply agentic_plat_wipe'_gen[runs_to_vcg]
  by runs_to_vcg (auto simp: view_phantom plat_do_wipe_def)

lemma agentic_plat_ask_server'_view:
  "agentic_plat_ask_server' ep b dr ab \<bullet> s \<lbrace> \<lambda>Res r t. view m t = view m s \<and> mon_valid t m = mon_valid s m \<rbrace>"
  by (rule runs_to_weaken[OF agentic_plat_ask_server'_gen])
    (auto simp: view_phantom plat_do_ask_server_def plat_part_answer_def split: exception_or_result_splits)

lemma clean_up_endpoint'_view:
  "clean_up_endpoint' ob badge removed kept \<bullet> s
    \<lbrace> \<lambda>Res r t. view m t = view m s \<and> mon_valid t m = mon_valid s m \<rbrace>"
  unfolding clean_up_endpoint'_def
  supply agentic_plat_ask_server'_view[runs_to_vcg]
  by runs_to_vcg

section \<open>Stopping a domain and letting it run\<close>

lemma suspend'_mid:
  assumes md: "mid m s" and pd: "pd < pd_cnt s m"
  shows "suspend' m pd \<bullet> s \<lbrace> \<lambda>Res r t. mid m t \<and> only_stops pd 1 (view m s) (view m t) \<rbrace>"
proof -
  note mv = midD(1)[OF md] and p16 = midD(5)[OF md pd] and st = midD(2)[OF md]
  have v: "pd < v_pds (view m s)" using pd by simp
  let ?v = "view m s" and ?r = "\<lambda>t. plat_running (phantom_machine_state_'' t) pd"
  have raw: "suspend' m pd \<bullet> s \<lbrace> \<lambda>Res r t. mon_valid t m \<and>
      (v_stop ?v \<and> v_susp ?v pd = 0 \<and> \<not> v_failed ?v pd \<longrightarrow> \<not> ?r t) \<and>
      (\<not> (v_susp ?v pd = 0 \<and> \<not> v_failed ?v pd) \<longrightarrow> ?r t = v_run ?v pd) \<and>
      view m t = ?v\<lparr>v_susp := (v_susp ?v)(pd := v_susp ?v pd + 1), v_run := (v_run ?v)(pd := ?r t)\<rparr> \<rbrace>"
    unfolding suspend'_def
    supply agentic_plat_suspend'_stops[runs_to_vcg]
    apply runs_to_vcg
    using p16 mon_validD(1)[OF mv] mon_validD(2)[OF mv p16] mv
    by (auto simp: view_pd_upd[OF p16] view_pd[OF p16] view_phantom plat_do_suspend_def)
  show ?thesis
    by (rule runs_to_weaken[OF raw])
      (use stop_step[OF st v] in \<open>auto simp: mid_def split: exception_or_result_splits\<close>)
qed

lemma resume'_mid:
  assumes md: "mid m s" and pd: "pd < pd_cnt s m" and susp: "suspensions_C (get_c_pd s m pd) \<noteq> 0"
  shows "resume' m pd ok \<bullet> s \<lbrace> \<lambda>Res r t. mid m t \<and> only_stops pd (- 1) (view m s) (view m t) \<and>
    (ok = 0 \<longrightarrow> v_failed (view m t) pd) \<and> (r \<noteq> 0 \<longleftrightarrow> \<not> v_failed (view m t) pd) \<rbrace>"
proof -
  note mv = midD(1)[OF md] and p16 = midD(5)[OF md pd] and st = midD(2)[OF md]
  have v: "pd < v_pds (view m s)" and sv: "v_susp (view m s) pd \<noteq> 0"
    using pd susp by (simp_all add: view_pd[OF p16])
  let ?v = "view m s" and ?r = "\<lambda>t. plat_running (phantom_machine_state_'' t) pd"
    and ?f = "\<lambda>t. failed_C (get_c_pd t m pd) \<noteq> 0"
  have raw: "resume' m pd ok \<bullet> s \<lbrace> \<lambda>Res r t. mon_valid t m \<and>
      (v_failed ?v pd \<longrightarrow> ?f t) \<and> (?r t = v_run ?v pd \<or> (?r t \<and> v_susp ?v pd = 1 \<and> \<not> ?f t)) \<and>
      (ok = 0 \<longrightarrow> ?f t) \<and> (r \<noteq> 0 \<longleftrightarrow> \<not> ?f t) \<and>
      view m t = ?v\<lparr>v_susp := (v_susp ?v)(pd := v_susp ?v pd - 1), v_failed := (v_failed ?v)(pd := ?f t),
        v_run := (v_run ?v)(pd := ?r t)\<rparr> \<rbrace>"
    unfolding resume'_def
    supply agentic_plat_resume'_gen[runs_to_vcg]
    apply runs_to_vcg
    using p16 mon_validD(1)[OF mv] mon_validD(2)[OF mv p16] mv
    by (auto simp: view_pd_any[OF p16] Let_def pd_scalars_upd pd_scalars_dedicated view_pd[OF p16]
        view_phantom plat_do_resume_def fun_upd_idem)
  show ?thesis
    apply (rule runs_to_weaken[OF raw])
    apply (clarsimp split: exception_or_result_splits)
    subgoal for r t
      using unstop_step[OF st v sv, of "?f t" "?r t" "view m t"]
      by (auto simp: mid_def view_pd[OF p16])
    done
qed

lemma begin'_mid:
  assumes md: "mid m s" and pd: "pd < pd_cnt s m"
  shows "begin' m pd wait \<bullet> s
    \<lbrace> \<lambda>Res r t. mid m t \<and> only_stops pd (if wait = 0 then 0 else 1) (view m s) (view m t) \<rbrace>"
proof -
  show ?thesis
    unfolding begin'_def
    supply suspend'_mid[OF md pd, runs_to_vcg]
    apply runs_to_vcg
    using md by auto
qed

lemma end'_mid:
  assumes md: "mid m s" and pd: "pd < pd_cnt s m"
    and susp: "suspensions_C (get_c_pd s m pd) = (if wait = 0 then 0 else 1)"
  shows "end' m pd wait ok \<bullet> s \<lbrace> \<lambda>Res r t. mid m t \<and>
    only_stops pd (if wait = 0 then 0 else - 1) (view m s) (view m t) \<and>
    (ok = 0 \<longrightarrow> v_failed (view m t) pd) \<and> (r \<noteq> 0 \<longleftrightarrow> \<not> v_failed (view m t) pd) \<rbrace>"
proof -
  note mv = midD(1)[OF md] and p16 = midD(5)[OF md pd]
  show ?thesis
  proof (cases "wait = 0")
    case True
    have after: "mid m t \<Longrightarrow> only_stops pd 1 (view m s) (view m t) \<Longrightarrow>
        pd < pd_cnt t m \<and> suspensions_C (get_c_pd t m pd) = 1" for t
      using losesD(1,12)[OF only_stops_loses[THEN conjunct1]] pd susp True by (fastforce simp: view_pd[OF p16])
    have two: "mid m t \<and> only_stops pd 1 (view m s) (view m t) \<Longrightarrow>
        resume' m pd ok \<bullet> t \<lbrace> \<lambda>Res r u. mid m u \<and> only_stops pd 0 (view m s) (view m u) \<and>
          (ok = 0 \<longrightarrow> v_failed (view m u) pd) \<and> (r \<noteq> 0 \<longleftrightarrow> \<not> v_failed (view m u) pd) \<rbrace>" for t
      using after[of t] only_stops_trans[of pd 1 "view m s" "view m t" "- 1"]
      by (intro runs_to_weaken[OF resume'_mid]) (auto split: exception_or_result_splits)
    show ?thesis
      unfolding end'_def
      supply suspend'_mid[OF md pd, runs_to_vcg] two[runs_to_vcg]
      apply runs_to_vcg
      using True md p16 mon_validD(1)[OF mv] by (auto simp: view_pd[OF p16])
  next
    case False
    show ?thesis
      unfolding end'_def
      supply resume'_mid[OF md pd, runs_to_vcg]
      apply runs_to_vcg
      using False susp by auto
  qed
qed

section \<open>Taking rights from one domain\<close>

text \<open>
  \<open>trims m pd s t\<close> says that the C code has only taken rights from \<open>pd\<close>, and left it stopped as
  many times as before.
\<close>

definition trims :: "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "trims m pd s t \<longleftrightarrow> mid m t \<and> loses pd 0 0 (view m s) (view m t) \<and> keeps_maps pd (view m s) (view m t)"

lemma trims_refl: "mid m s \<Longrightarrow> trims m pd s s"
  unfolding trims_def by simp

lemma trims_same_view: "mid m s \<Longrightarrow> view m t = view m s \<Longrightarrow> mon_valid t m = mon_valid s m \<Longrightarrow> trims m pd s t"
  unfolding trims_def mid_def by simp

lemma trims_trans: "mid m s \<Longrightarrow> trims m pd s t \<Longrightarrow> trims m pd t t' \<Longrightarrow> trims m pd s t'"
  unfolding trims_def using loses_trans0(1) keeps_maps_trans midD(2) by blast

lemma trims_view: "trims m pd s t \<Longrightarrow> view m t' = view m t \<Longrightarrow> mon_valid t' m \<Longrightarrow> trims m pd s t'"
  unfolding trims_def mid_def by simp

lemma changed_same:
  assumes l: "loses pd d l (view m s) (view m t)" and pd: "pd < 16"
  shows "pd_cnt t m = pd_cnt s m" "obj_cnt t m = obj_cnt s m"
    and "slots_C (get_c_pd t m pd) = slots_C (get_c_pd s m pd)"
    and "suspensions_C (get_c_pd t m pd) = suspensions_C (get_c_pd s m pd) + d"
    and "taint_C (get_c_pd t m pd) = taint_C (get_c_pd s m pd) OR l"
    and "failed_C (get_c_pd s m pd) \<noteq> 0 \<Longrightarrow> failed_C (get_c_pd t m pd) \<noteq> 0"
    and "sl < 65 \<Longrightarrow> object_C (get_c_cap t m pd sl) = object_C (get_c_cap s m pd sl)"
    and "sl < 65 \<Longrightarrow> live_C (get_c_cap t m pd sl) \<noteq> 0 \<longleftrightarrow> live_C (get_c_cap s m pd sl) \<noteq> 0"
    and "sl < 65 \<Longrightarrow> within (rights_C (get_c_cap t m pd sl)) (rights_C (get_c_cap s m pd sl))"
    and "ob < 32 \<Longrightarrow> to_kind (kind_C (get_c_obj t m ob)) \<in> {Buffer, Store} \<longleftrightarrow>
      to_kind (kind_C (get_c_obj s m ob)) \<in> {Buffer, Store}"
    and "ob < 32 \<Longrightarrow> to_kind (kind_C (get_c_obj t m ob)) = Buffer \<longleftrightarrow> to_kind (kind_C (get_c_obj s m ob)) = Buffer"
    and "ob < 32 \<Longrightarrow> server_C (get_c_obj t m ob) = server_C (get_c_obj s m ob)"
proof -
  note a = losesD[OF l]
  show "pd_cnt t m = pd_cnt s m" "obj_cnt t m = obj_cnt s m" using a(1,2) by simp_all
  show "slots_C (get_c_pd t m pd) = slots_C (get_c_pd s m pd)"
    using a(11) unfolding view_pd(2)[OF pd, symmetric] by simp
  show "suspensions_C (get_c_pd t m pd) = suspensions_C (get_c_pd s m pd) + d"
    using a(12) unfolding view_pd[OF pd] .
  show "taint_C (get_c_pd t m pd) = taint_C (get_c_pd s m pd) OR l" using a(13) unfolding view_pd[OF pd] .
  show "failed_C (get_c_pd s m pd) \<noteq> 0 \<Longrightarrow> failed_C (get_c_pd t m pd) \<noteq> 0" using a(14) unfolding view_pd[OF pd] .
  show "object_C (get_c_cap t m pd sl) = object_C (get_c_cap s m pd sl)" if "sl < 65"
    using a(10) unfolding view_cap(2)[OF pd that, symmetric] by simp
  show "live_C (get_c_cap t m pd sl) \<noteq> 0 \<longleftrightarrow> live_C (get_c_cap s m pd sl) \<noteq> 0" if "sl < 65"
    using a(9) unfolding view_cap(1)[OF pd that, symmetric] by simp
  show "within (rights_C (get_c_cap t m pd sl)) (rights_C (get_c_cap s m pd sl))" if "sl < 65"
    using a(15)[of sl] unfolding view_cap[OF pd that] .
  show "to_kind (kind_C (get_c_obj t m ob)) \<in> {Buffer, Store} \<longleftrightarrow>
      to_kind (kind_C (get_c_obj s m ob)) \<in> {Buffer, Store}" if "ob < 32"
    using a(5) unfolding view_obj(2)[OF that, symmetric] by simp
  show "to_kind (kind_C (get_c_obj t m ob)) = Buffer \<longleftrightarrow> to_kind (kind_C (get_c_obj s m ob)) = Buffer" if "ob < 32"
    using a(4) unfolding view_obj(1)[OF that, symmetric] by simp
  show "server_C (get_c_obj t m ob) = server_C (get_c_obj s m ob)" if "ob < 32"
    using a(8) unfolding view_obj(6)[OF that, symmetric] by simp
qed

lemma trims_loses: "trims m pd s t \<Longrightarrow> loses pd 0 0 (view m s) (view m t)"
  and trims_mid: "trims m pd s t \<Longrightarrow> mid m t"
  and trims_keeps: "trims m pd s t \<Longrightarrow> keeps_maps pd (view m s) (view m t)"
  unfolding trims_def by simp_all

lemma stops_loses: "only_stops pd d (view m s) (view m t) \<Longrightarrow> loses pd d 0 (view m s) (view m t)"
  using only_stops_loses by blast

text \<open>A call on one slot that fails.\<close>

lemma less_cap_trims:
  assumes md: "mid m s" and pd: "pd < pd_cnt s m" and ps: "ps' \<in> plat_less_cap pd sl (phantom_machine_state_'' s)"
  shows "trims m pd s (s\<lparr>phantom_machine_state_'' := ps'\<rparr>)"
proof -
  obtain c where c: "less_cap (plat_caps (phantom_machine_state_'' s) pd sl) c"
    "ps' = (phantom_machine_state_'' s)\<lparr>plat_caps := (plat_caps (phantom_machine_state_'' s))
      (pd := (plat_caps (phantom_machine_state_'' s) pd)(sl := c))\<rparr>"
    by (rule plat_less_cap_view[OF ps])
  have "view m (s\<lparr>phantom_machine_state_'' := ps'\<rparr>) = (view m s)\<lparr>v_caps := (v_caps (view m s))
      (pd := (v_caps (view m s) pd)(sl := c))\<rparr>"
    by (simp add: view_phantom c(2))
  from less_cap_step[OF midD(2)[OF md] _ _ this] show ?thesis
    using c(1) pd midD(1)[OF md] unfolding trims_def mid_def by simp
qed

lemma less_access_trims:
  assumes md: "mid m s" and pd: "pd < pd_cnt s m" and ob: "ob < 32"
    and ps: "ps' \<in> plat_less_access pd ob (phantom_machine_state_'' s)"
  shows "trims m pd s (s\<lparr>phantom_machine_state_'' := ps'\<rparr>)"
proof -
  obtain a where a: "within a (plat_access (phantom_machine_state_'' s) ob pd)"
    "ps' = (phantom_machine_state_'' s)\<lparr>plat_access := (plat_access (phantom_machine_state_'' s))
      (ob := (plat_access (phantom_machine_state_'' s) ob)(pd := a))\<rparr>"
    by (rule plat_less_access_view[OF ps])
  have "view m (s\<lparr>phantom_machine_state_'' := ps'\<rparr>) = (view m s)\<lparr>
      v_access := (v_access (view m s))(ob := (v_access (view m s) ob)(pd := a)),
      v_mapped := (v_mapped (view m s))(ob := (v_mapped (view m s) ob)(pd := v_mapped (view m s) ob pd))\<rparr>"
    by (simp add: view_phantom a(2))
  from access_step[OF midD(2)[OF md] _ _ _ this] show ?thesis
    using a(1) pd midD(1)[OF md] unfolding trims_def mid_def by simp
qed

text \<open>Setting the rights of one slot in the kernel and then in the monitor's table.\<close>

lemma view_set_rights:
  assumes pd: "pd < 16" and sl: "sl < 65"
  shows "view m (heap_agentic_cap_C_update
        (\<lambda>h. h(cap_ptr m pd sl := rights_C_update (\<lambda>_. rs) (h (cap_ptr m pd sl))))
        (s\<lparr>phantom_machine_state_'' := plat_do_set_rights pd sl rs (phantom_machine_state_'' s)\<rparr>)) =
    (view m s)\<lparr>v_caps := (v_caps (view m s))(pd := (v_caps (view m s) pd)(sl :=
        map_option (\<lambda>(ob, _, b). (ob, rs, b)) (v_caps (view m s) pd sl))),
      v_rights := (v_rights (view m s))(pd := (v_rights (view m s) pd)(sl := rs))\<rparr>"
  unfolding view_cap_upd[OF pd sl]
  by (simp add: Let_def view_phantom plat_do_set_rights_def plat_set_cap_def fun_upd_idem flip: view_cap[OF pd sl])

lemma cut_endpoint'_mid:
  assumes md: "mid m s" and pd: "pd < pd_cnt s m" and sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)"
    and mem: "to_kind (kind_C (get_c_obj s m (object_C (get_c_cap s m pd sl)))) \<notin> {Buffer, Store}"
  shows "cut_endpoint' (cap_ptr m pd sl) pd sl \<bullet> s \<lbrace> \<lambda>Res r t. trims m pd s t \<rbrace>"
proof -
  note mv = midD(1)[OF md] and st = midD(2)[OF md] and p16 = midD(5)[OF md pd]
  have sl65: "sl < 65" and o32: "object_C (get_c_cap s m pd sl) < 32"
    using mid_slots[OF md pd] sl by blast+
  have v: "pd < v_pds (view m s)" using pd by simp
  let ?cut = "\<lambda>rs. heap_agentic_cap_C_update
        (\<lambda>h. h(cap_ptr m pd sl := rights_C_update (\<lambda>_. rs) (h (cap_ptr m pd sl))))
        (s\<lparr>phantom_machine_state_'' := plat_do_set_rights pd sl rs (phantom_machine_state_'' s)\<rparr>)"
  have cut: "trims m pd s (?cut rs)" if "within rs (rights_C (get_c_cap s m pd sl))" for rs
    using set_rights_step[OF st v view_set_rights[OF p16 sl65]] that mem mv
    unfolding trims_def mid_def by (simp add: view_cap[OF p16 sl65] view_obj[OF o32])
  have after: "trims m pd s t"
    if "view m t = view m (?cut (rights_C (get_c_cap s m pd sl) AND NOT MASK_WC))" "mon_valid t m = mon_valid s m" for t
    using cut[OF within_and(1), of "NOT MASK_WC"] that mv unfolding trims_def mid_def by simp
  show ?thesis
    unfolding cut_endpoint'_def
    supply agentic_plat_cut_off'_gen[runs_to_vcg] clean_up_endpoint'_view[where m = m, runs_to_vcg]
    apply runs_to_vcg
    using mon_validD(3)[OF mv p16 sl65] less_cap_trims[OF md pd] after mv
    by (auto simp: mask_consts_eq)
qed

lemma cut_endpoints'_mid:
  assumes md: "mid m s" and pd: "pd < pd_cnt s m"
  shows "cut_endpoints' m pd srv \<bullet> s \<lbrace> \<lambda>Res r t. trims m pd s t \<rbrace>"
proof -
  let ?n = "slots_C (get_c_pd s m pd)"
  let ?I = "\<lambda>(ok :: 8 word, sl) t. trims m pd s t \<and> 1 \<le> sl \<and> sl \<le> ?n + 1"
  note mv = midD(1)[OF md] and p16 = midD(5)[OF md pd] and n64 = mid_slots(1)[OF md pd]
  have same: "slots_C (get_c_pd t m pd) = ?n" "pd < pd_cnt t m" "mid m t" if "trims m pd s t" for t
    using changed_same(1,3)[OF trims_loses[OF that] p16] pd trims_mid[OF that] by simp_all
  show ?thesis
    unfolding cut_endpoints'_def
    apply runs_to_vcg
    subgoal using p16 by simp
    subgoal using mon_validD(1)[OF mv] by simp
    subgoal using mon_validD(2)[OF mv p16] by simp
    apply (rule runs_to_whileLoop_res[where
        R="measure (\<lambda>((_, sl), _). Suc (unat ?n) - unat sl)" and I="?I"])
    subgoal for a t
      apply (cases a)
      subgoal for ok sl
        apply clarsimp
        subgoal premises p
        proof -
          have tr: "trims m pd s t" and ge: "1 \<le> sl" and le: "sl \<le> ?n" and le': "sl \<le> slots_C (get_c_pd t m pd)"
            using p same(1)[of t] by simp_all
          note t = same(2,3)[OF tr]
          have sl65: "sl < 65" using loop_step(1)[OF le n64] by simp
          note hit = reaches'_spec[OF midD(1)[OF t(2)] p16 sl65 mid_slots(3)[OF t(2,1) ge le']]
          have cut: "cut_endpoint' (cap_ptr m pd sl) pd sl \<bullet> t \<lbrace> \<lambda>Res r u'. trims m pd s u' \<rbrace>"
            if "c_reaches t m pd sl srv"
            by (rule runs_to_weaken[OF cut_endpoint'_mid[OF t(2,1) ge le']])
              (use that trims_trans[OF md tr] in \<open>auto simp: c_reaches_def Let_def split: exception_or_result_splits\<close>)
          note bounds = loop_step(2,3,5)[OF le n64]
          show ?thesis
            unfolding field_lvalue_caps_nest[OF p16 sl65]
            supply hit[runs_to_vcg] cut[runs_to_vcg]
            apply runs_to_vcg
            using sl65 bounds tr by (auto split: if_splits)
        qed
        done
      done
    subgoal for a t by (cases a) auto
    subgoal by (rule wf_measure)
    subgoal using loop_start[OF n64] trims_refl[OF md] by simp
    done
qed

lemma stopped_trims:
  assumes md: "mid m s" and a: "only_stops pd d (view m s) (view m s1)" "mid m s1"
    and b: "trims m pd s1 s2" and c: "only_stops pd (- d) (view m s2) (view m s3)" "mid m s3"
  shows "trims m pd s s3"
proof -
  note la = only_stops_loses[OF a(1)] and lc = only_stops_loses[OF c(1)]
  have ab: "loses pd d 0 (view m s) (view m s2)" "keeps_maps pd (view m s) (view m s2)"
    using la b loses_trans0(1) keeps_maps_trans[OF _ _ _ _ midD(2)[OF md]] unfolding trims_def by blast+
  have "loses pd 0 0 (view m s) (view m s3)" using loses_trans[OF ab(1)] lc by fastforce
  moreover have "keeps_maps pd (view m s) (view m s3)"
    using keeps_maps_trans[OF ab(1) _ ab(2) _ midD(2)[OF md]] lc by blast
  ultimately show ?thesis using c(2) unfolding trims_def by simp
qed

lemma leave_server'_mid:
  assumes md: "mid m s" and pd: "pd < pd_cnt s m" and susp: "suspensions_C (get_c_pd s m pd) = 0"
  shows "leave_server' m pd srv \<bullet> s \<lbrace> \<lambda>Res r t. trims m pd s t \<rbrace>"
proof -
  note mv = midD(1)[OF md] and p16 = midD(5)[OF md pd]
  have cut: "cut_endpoints' m pd srv \<bullet> s1 \<lbrace> \<lambda>Res r t. trims m pd s1 t \<and> pd < pd_cnt t m \<and> mid m t \<and>
      suspensions_C (get_c_pd t m pd) \<noteq> 0 \<rbrace>"
    if "mid m s1 \<and> only_stops pd 1 (view m s) (view m s1)" for s1
  proof -
    have s1: "mid m s1" "pd < pd_cnt s1 m" "suspensions_C (get_c_pd s1 m pd) = 1"
      using that changed_same(1,4)[OF stops_loses p16, of 1 m s s1] pd susp by simp_all
    show ?thesis
      by (rule runs_to_weaken[OF cut_endpoints'_mid[OF s1(1,2)]])
        (use changed_same(1,4)[OF trims_loses p16] s1 trims_mid in \<open>fastforce split: exception_or_result_splits\<close>)
  qed
  show ?thesis
    unfolding leave_server'_def
    supply reaches_server'_spec[OF mv p16 mid_slots(5)[OF md pd], runs_to_vcg]
    supply suspend'_mid[OF md pd, runs_to_vcg] cut[runs_to_vcg] resume'_mid[runs_to_vcg]
    apply runs_to_vcg
    using p16 mon_validD(1)[OF mv] trims_refl[OF md] stopped_trims[OF md, of pd 1] by auto
qed

lemma mem_rights_writes:
  assumes p16: "pd < 16" and n64: "slots_C (get_c_pd s m pd) \<le> 64"
    and w: "c_memory_rights s m pd ob AND 2 \<noteq> 0"
  shows "writes (view m s) pd ob"
proof -
  have "\<exists>k. 1 \<le> k \<and> k \<le> n \<and> live_C (get_c_cap s m pd (of_nat k)) \<noteq> 0 \<and>
      object_C (get_c_cap s m pd (of_nat k)) = ob \<and> rights_C (get_c_cap s m pd (of_nat k)) AND 2 \<noteq> 0"
    if "c_memory_rights_upto s m pd ob n AND 2 \<noteq> 0" for n
    using that
  proof (induction n)
    case (Suc n)
    let ?c = "get_c_cap s m pd (of_nat (Suc n))"
    show ?case
    proof (cases "c_memory_rights_upto s m pd ob n AND 2 \<noteq> 0")
      case True
      then show ?thesis using Suc.IH le_SucI by blast
    next
      case False
      have "(x OR (r AND k)) AND 2 = (x AND 2) OR (r AND 2 AND k)" for x r k :: "32 word"
        by (auto simp: bit_eq_iff bit_simps)
      then have "live_C ?c \<noteq> 0" "object_C ?c = ob" "rights_C ?c AND 2 \<noteq> 0"
        using False Suc.prems by (auto simp: Let_def split: if_splits)
      then show ?thesis by (intro exI[of _ "Suc n"]) simp
    qed
  qed simp
  then obtain k where k: "1 \<le> k" "k \<le> unat (slots_C (get_c_pd s m pd))"
      "live_C (get_c_cap s m pd (of_nat k)) \<noteq> 0" "object_C (get_c_cap s m pd (of_nat k)) = ob"
      "rights_C (get_c_cap s m pd (of_nat k)) AND 2 \<noteq> 0"
    using w unfolding c_memory_rights_def by blast
  have "unat (slots_C (get_c_pd s m pd)) \<le> 64" using n64 by (simp add: word_le_nat_alt)
  then have n: "unat (of_nat k :: 32 word) = k" using k(2) by (simp add: unat_of_nat)
  then have r: "1 \<le> (of_nat k :: 32 word)" "(of_nat k :: 32 word) \<le> slots_C (get_c_pd s m pd)"
    using k(1,2) by (simp_all add: word_le_nat_alt)
  have "(of_nat k :: 32 word) < 65" using loop_step(1)[OF r(2) n64] by simp
  from view_cap[OF p16 this] show ?thesis
    unfolding writes_def using k r by (intro exI[of _ "of_nat k"]) (simp add: view_pd[OF p16])
qed

lemma no_client_map_ok: "\<not> v_buf v ob \<or> pd = v_server v ob \<Longrightarrow> map_ok v pd ob"
  unfolding map_ok_def by blast

lemma unmap'_mid:
  assumes md: "mid m s" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and susp: "suspensions_C (get_c_pd s m pd) = 0"
  shows "unmap' m pd ob \<bullet> s \<lbrace> \<lambda>Res r t. trims m pd s t \<and> (r \<noteq> 0 \<longrightarrow> map_ok (view m t) pd ob) \<rbrace>"
proof -
  note mv = midD(1)[OF md] and st = midD(2)[OF md] and p16 = midD(5)[OF md pd] and o32 = midD(6)[OF md ob]
  let ?mapped = "heap_agentic_monitor_C_map m
      (\<lambda>_. objects_C_update (fupdate (unat ob) (mapped_C_update (\<lambda>a. Arrays.update a (unat pd) 0)))
        (heap_agentic_monitor_C s m)) s"
  have mapping: "?mapped\<lparr>phantom_machine_state_'' := plat_do_unmap pd ob (phantom_machine_state_'' s)\<rparr> =
      c_clear_mapping m pd ob s"
    by (simp only: c_clear_mapping_def monitor_map_one_object[OF o32] phantom_object_commute)
  have srv: "server_C (objects_C (heap_agentic_monitor_C ?mapped m).[unat ob]) = server_C (get_c_obj s m ob)"
    by (simp only: monitor_map_one_object[OF o32] objects_C_heap_monitor_eq[OF o32]) simp
  let ?t = "c_clear_mapping m pd ob s"
  have vw: "view m ?t = (view m s)\<lparr>v_access := (v_access (view m s))(ob := (v_access (view m s) ob)(pd := 0)),
      v_mapped := (v_mapped (view m s))(ob := (v_mapped (view m s) ob)(pd := False))\<rparr>"
    unfolding c_clear_mapping_def view_mapped_upd[OF p16 o32]
    by (simp add: view_phantom plat_do_unmap_def)
  have tr: "trims m pd s ?t"
    using access_step[OF st _ _ _ vw] pd mv unfolding trims_def mid_def by simp
  have "map_ok (view m ?t) pd ob" unfolding map_ok_def by (simp add: vw)
  then have ok: "map_ok (view m t) pd ob" if "trims m pd ?t t" for t
    using keeps_maps_map_ok[OF trims_loses[OF that] trims_keeps[OF that] midD(2)[OF trims_mid[OF tr]], of ob] ob
      changed_same(2)[OF trims_loses[OF tr] p16] by simp
  have "suspensions_C (get_c_pd ?t m pd) = 0" "pd < pd_cnt ?t m" using susp pd by simp_all
  note leave = leave_server'_mid[OF trims_mid[OF tr] this(2,1)]
  show ?thesis
    unfolding unmap'_def
    supply agentic_plat_unmap'_gen[runs_to_vcg]
    apply runs_to_vcg
    subgoal by (rule p16)
    subgoal by (rule o32)
    subgoal by (rule mon_validD(1)[OF mv])
    subgoal
      apply (simp only: mapping srv)
      apply (rule runs_to_weaken[OF leave])
      using trims_trans[OF md tr] ok by (auto split: exception_or_result_splits)
    subgoal using less_access_trims[OF md pd o32] by auto
    done
qed

lemma view_do_map:
  assumes "mp \<longleftrightarrow> v_mapped (view m s) ob pd"
  shows "view m (s\<lparr>phantom_machine_state_'' := plat_do_map pd ob rs (phantom_machine_state_'' s)\<rparr>) =
    (view m s)\<lparr>v_access := (v_access (view m s))(ob := (v_access (view m s) ob)(pd := rs)),
      v_mapped := (v_mapped (view m s))(ob := (v_mapped (view m s) ob)(pd := mp))\<rparr>"
  using assms by (simp add: view_phantom plat_do_map_def)

lemma clean_up_buffer'_mid:
  assumes md: "mid m s" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and susp: "suspensions_C (get_c_pd s m pd) = 0"
  shows "clean_up_buffer' m pd ob \<bullet> s \<lbrace> \<lambda>Res r t. trims m pd s t \<and> (r \<noteq> 0 \<longrightarrow> map_ok (view m t) pd ob) \<rbrace>"
proof -
  note mv = midD(1)[OF md] and st = midD(2)[OF md] and p16 = midD(5)[OF md pd] and o32 = midD(6)[OF md ob]
  let ?Q = "\<lambda>r t. trims m pd s t \<and> (r \<noteq> 0 \<longrightarrow> map_ok (view m t) pd ob)"
  define kept where "kept = c_memory_rights s m pd ob"
  have rights: "memory_rights' m pd ob \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> r = kept \<rbrace>"
    unfolding kept_def by (rule memory_rights'_spec[OF mv p16 mid_slots(1)[OF md pd]])
  have map: "agentic_plat_map' pd ob kept \<bullet> s \<lbrace> \<lambda>Res r t. ?Q r t \<rbrace>" if mp: "mapped_C (get_c_obj s m ob).[unat pd] \<noteq> 0"
  proof -
    let ?t = "s\<lparr>phantom_machine_state_'' := plat_do_map pd ob kept (phantom_machine_state_'' s)\<rparr>"
    have vw: "view m ?t = (view m s)\<lparr>v_access := (v_access (view m s))(ob := (v_access (view m s) ob)(pd := kept)),
        v_mapped := (v_mapped (view m s))(ob := (v_mapped (view m s) ob)(pd := True))\<rparr>"
      by (rule view_do_map) (use mp in \<open>simp add: view_obj(7)[OF o32 p16]\<close>)
    have wr: "kept AND 2 \<noteq> 0 \<longrightarrow> writes (view m s) pd ob"
      using mem_rights_writes[OF p16 mid_slots(1)[OF md pd]] unfolding kept_def by blast
    have "trims m pd s ?t" using access_step[OF st _ _ _ vw] pd mv wr unfolding trims_def mid_def by simp
    moreover have "map_ok (view m ?t) pd ob"
      using wr unfolding map_ok_def by (simp add: vw writes_def slot_in_def)
    ultimately show ?thesis
      using less_access_trims[OF md pd o32]
      by (intro runs_to_weaken[OF agentic_plat_map'_gen]) (auto split: exception_or_result_splits)
  qed
  have none: "?Q (1 :: 8 word) s" if "mapped_C (get_c_obj s m ob).[unat pd] = 0"
    using trims_refl[OF md] vstruct_pd(3)[OF st, of pd ob] pd ob that
    unfolding map_ok_def by (auto simp: view_obj(7)[OF o32 p16])
  have q: "pd_cnt t m \<le> 16 \<and> mon_valid t m \<and> IS_VALID(agentic_monitor_C) t m \<and>
      IS_VALID(agentic_object_C) t (obj_ptr m ob)" if "trims m pd s t" for t
    using midD(1,3)[OF trims_mid[OF that]] mon_validD(1) mon_validD(4)[OF _ o32] by blast
  have wipe: "agentic_plat_wipe' ob \<bullet> t \<lbrace> \<lambda>Res r t'. trims m pd s t' \<and> view m t' = view m t \<rbrace>"
    if "trims m pd s t" for t
    by (rule runs_to_weaken[OF agentic_plat_wipe'_view[where m = m]])
      (use q[OF that] trims_view[OF that] in \<open>auto split: exception_or_result_splits\<close>)
  show ?thesis
    unfolding clean_up_buffer'_def
    supply pds_C_heap_monitor_eq[OF p16, simp]
    apply runs_to_vcg
      apply (rule o32)
     apply (rule mon_validD(1)[OF mv])
    apply (rule runs_to_weaken[OF rights])
    apply (split exception_or_result_splits)
    apply (intro conjI allI impI)
     apply simp
    apply clarsimp
    supply has_client'_spec[OF _ o32, runs_to_vcg] wipe[runs_to_vcg]
    supply unmap'_mid[OF md pd ob susp, runs_to_vcg] map[runs_to_vcg]
    apply runs_to_vcg
    using p16 mon_validD(1)[OF mv] mon_validD(4)[OF mv o32] none q by (auto split: if_splits)
qed

lemma clean_up'_mid:
  assumes md: "mid m s" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and susp: "v_mem (view m s) ob \<Longrightarrow> suspensions_C (get_c_pd s m pd) = 0"
  shows "clean_up' m pd ob badge removed kept \<bullet> s \<lbrace> \<lambda>Res r t. trims m pd s t \<and>
    (r \<noteq> 0 \<and> v_buf (view m s) ob \<and> removed AND MASK_RW \<noteq> 0 \<longrightarrow> map_ok (view m t) pd ob) \<rbrace>"
proof -
  note mv = midD(1)[OF md] and o32 = midD(6)[OF md ob]
  have buffer: "kind_C (get_c_obj s m ob) = AGENTIC_KIND_BUFFER \<longleftrightarrow> v_buf (view m s) ob"
    unfolding view_obj[OF o32] by (simp add: to_kind_def)
  have mem: "v_buf (view m s) ob \<longrightarrow> v_mem (view m s) ob" unfolding view_obj[OF o32] by simp
  have end_kind: "clean_up_endpoint' ob badge removed kept \<bullet> s \<lbrace> \<lambda>Res r t. trims m pd s t \<rbrace>"
    by (rule runs_to_weaken[OF clean_up_endpoint'_view[where m = m]])
      (use trims_same_view[OF md] in \<open>auto split: exception_or_result_splits\<close>)
  have buf: "clean_up_buffer' m pd ob \<bullet> s \<lbrace> \<lambda>Res r t. trims m pd s t \<and> (r \<noteq> 0 \<longrightarrow> map_ok (view m t) pd ob) \<rbrace>"
    if "v_buf (view m s) ob"
    by (rule clean_up_buffer'_mid[OF md pd ob susp]) (use that mem in blast)
  have kinds: "to_kind (kind_C (get_c_obj s m ob)) \<in> {Buffer, Store} \<longleftrightarrow> v_mem (view m s) ob"
    unfolding view_obj[OF o32] by simp
  show ?thesis
    unfolding clean_up'_def
    supply is_memory'_spec[OF mv o32, unfolded kinds, runs_to_vcg] end_kind[runs_to_vcg] buf[runs_to_vcg]
    apply runs_to_vcg
    using o32 mon_validD(1)[OF mv] mon_validD(4)[OF mv o32] mem trims_refl[OF md]
    by (auto simp: buffer mask_consts_eq split: if_splits)
qed

text \<open>
  What a change to one slot leaves, once it is finished: either the domain has failed, or the slot
  has at most the rights \<open>rs\<close> and no mapping gives more than the grants.
\<close>

definition keeps_all :: "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "keeps_all m pd s t \<longleftrightarrow> \<not> v_failed (view m t) pd \<longrightarrow>
    (\<forall>ob < obj_cnt s m. map_ok (view m s) pd ob \<longrightarrow> map_ok (view m t) pd ob)"

lemma rights_split:
  fixes r rs :: "32 word"
  shows "(r AND NOT rs) AND MASK_RW = 0 \<Longrightarrow> r AND 2 \<noteq> 0 \<Longrightarrow> rs AND 2 \<noteq> 0"
proof -
  assume a: "(r AND NOT rs) AND MASK_RW = 0"
  have "bit (r AND NOT rs) 1 = False"
    using arg_cong[OF a, of "\<lambda>x. bit x 1"] by (simp add: bit_simps)
  then have "bit r 1 \<longrightarrow> bit rs 1" by (simp add: bit_simps)
  moreover have "x AND 2 \<noteq> 0 \<longleftrightarrow> bit x 1" for x :: "32 word"
    using and_exp_eq_0_iff_not_bit[of x 1] by simp
  ultimately show "r AND 2 \<noteq> 0 \<Longrightarrow> rs AND 2 \<noteq> 0" by simp
qed

text \<open>The part shared by \<open>cut_off\<close> and \<open>narrow\<close>, after the domain may have been stopped.\<close>

lemma after_set_rights:
  assumes md: "mid m s1" and pd: "pd < pd_cnt s1 m" and sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s1 m pd)"
    and rs: "within rs (rights_C (get_c_cap s1 m pd sl))"
    and t: "view m t = view m (heap_agentic_cap_C_update
        (\<lambda>h. h(cap_ptr m pd sl := rights_C_update (\<lambda>_. rs) (h (cap_ptr m pd sl))))
        (s1\<lparr>phantom_machine_state_'' := plat_do_set_rights pd sl rs (phantom_machine_state_'' s1)\<rparr>))"
      "mon_valid t m"
  defines "ob \<equiv> object_C (get_c_cap s1 m pd sl)"
  shows "mid m t" "loses pd 0 0 (view m s1) (view m t)" "v_rights (view m t) pd sl = rs"
    and "x \<noteq> ob \<or> \<not> v_buf (view m s1) ob \<or> (rights_C (get_c_cap s1 m pd sl) AND NOT rs) AND MASK_RW = 0 \<Longrightarrow>
      map_ok (view m s1) pd x \<Longrightarrow> map_ok (view m t) pd x"
proof -
  note st = midD(2)[OF md] and p16 = midD(5)[OF md pd]
  have sl65: "sl < 65" by (rule mid_slots(4)[OF md pd sl])
  have v: "pd < v_pds (view m s1)" using pd by simp
  note vw = t(1)[unfolded view_set_rights[OF p16 sl65]]
  note step = set_rights_step[OF st v vw, unfolded view_cap[OF p16 sl65] view_pd[OF p16]]
  show "mid m t" using step(1) t(2) unfolding mid_def by simp
  show l: "loses pd 0 0 (view m s1) (view m t)" by (rule step(2)[OF rs])
  show "v_rights (view m t) pd sl = rs" by (simp add: vw)
  assume a: "x \<noteq> ob \<or> \<not> v_buf (view m s1) ob \<or> (rights_C (get_c_cap s1 m pd sl) AND NOT rs) AND MASK_RW = 0"
    "map_ok (view m s1) pd x"
  show "map_ok (view m t) pd x"
  proof (cases "x = ob \<and> \<not> v_buf (view m s1) ob")
    case True
    then show ?thesis using losesD(4)[OF l] unfolding map_ok_def by simp
  next
    case False
    then show ?thesis using step(4)[of x] sl a rights_split unfolding ob_def by blast
  qed
qed

end
