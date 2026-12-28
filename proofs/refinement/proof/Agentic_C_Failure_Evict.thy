(*
 * Taking a buffer back from its client keeps the domain within its taint, whatever the platform
 * calls return. Also what a write to one capability through the whole monitor does.
 *)

theory Agentic_C_Failure_Evict
  imports Agentic_C_Failure_Issue
begin

section \<open>Writing one capability through the whole monitor\<close>

text \<open>As @{thm [source] monitor_map_one_object}, for \<open>m->pds[pd].caps[sl].live = false\<close>.\<close>

lemma fold_one_step:
  assumes k: "k < N" and hit: "F k s = t"
    and miss: "\<And>i. i < N \<Longrightarrow> i \<noteq> k \<Longrightarrow> F i s = s" "\<And>i. i < N \<Longrightarrow> i \<noteq> k \<Longrightarrow> F i t = t"
  shows "fold F [0..<N] s = t"
proof -
  have "fold F [0..<n] s = (if k < n then t else s)" if "n \<le> N" for n
    using that
  proof (induction n)
    case (Suc n)
    then show ?case using hit miss[of n] by (cases "n = k") auto
  qed simp
  then show ?thesis using k by simp
qed

lemma c65: "CARD(65) = 65" and c16: "CARD(16) = 16" by simp_all

lemma cap_heap_noop:
  "heap_agentic_cap_C_update (\<lambda>h. h(p := heap_agentic_cap_C s p)) s = s"
  by (cases s) simp

lemma pd_map_one_cap:
  assumes pd: "pd < 16" and sl: "sl < 65"
  shows "heap_agentic_pd_C_map (pd_ptr m pd) (\<lambda>_. caps_C_update (fupdate (unat sl) f) (heap_agentic_pd_C s (pd_ptr m pd))) s =
    heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := f (h (cap_ptr m pd sl)))) s"
proof -
  let ?q = "PTR(agentic_cap_C[65]) &(pd_ptr m pd\<rightarrow>[''caps_C''])"
  let ?new = "caps_C_update (fupdate (unat sl) f) (heap_agentic_pd_C s (pd_ptr m pd))"
  let ?P = "\<lambda>i. array_ptr_index ?q False i"
  have k: "unat sl < 65" using sl by unat_arith
  have w: "of_nat i < (65 :: 32 word)" "unat (of_nat i :: 32 word) = i" if "i < 65" for i
    using that by (simp_all add: word_less_nat_alt unat_of_nat)
  have P: "?P i = cap_ptr m pd (of_nat i)" if "i < 65" for i
    using array_ptr_index_cap_ptr[OF pd w(1)[OF that], of m] unfolding w(2)[OF that] .
  have Pk: "?P (unat sl) = cap_ptr m pd sl" by (rule array_ptr_index_cap_ptr[OF pd sl])
  have ne: "?P i \<noteq> cap_ptr m pd sl" if "i < 65" "i \<noteq> unat sl" for i
    unfolding P[OF that(1)] using cap_ptr_eq_iff[OF pd pd w(1)[OF that(1)] sl, of m] w(2)[OF that(1)] that(2) by metis
  have ded: "dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (\<lambda>old. merge_addressable_fields old ?new)) s = s"
  proof -
    have "dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (\<lambda>old. merge_addressable_fields old ?new)) s =
        dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (\<lambda>x. x)) s"
      by (rule dedicated_pd_upd_cong)
        (cases "dedicated_heap_agentic_pd_C s (pd_ptr m pd)", simp add: heap_agentic_pd_C_def)
    also have "\<dots> = s" by (cases s) (simp add: upd_fun_def)
    finally show ?thesis .
  qed
  have elt: "(caps_C ?new).[i] = (if i = unat sl then f (heap_agentic_cap_C s (?P i)) else heap_agentic_cap_C s (?P i))"
    if "i < 65" for i
    using that k by (simp add: fupdate_def heap_agentic_pd_C_def agentic_cap_C.heap_array_index)
  have "agentic_cap_C.heap_array_map ?q (\<lambda>_. caps_C ?new) s =
      heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := f (h (cap_ptr m pd sl)))) s"
    unfolding agentic_cap_C.heap_array_map_def c65
  proof (rule fold_one_step[OF k])
    show "heap_agentic_cap_C_update (\<lambda>h. h(?P (unat sl) := (caps_C ?new).[unat sl])) s =
        heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := f (h (cap_ptr m pd sl)))) s"
      unfolding elt[OF k] Pk if_P[OF refl] by (cases s) simp
    fix i assume i: "i < 65" "i \<noteq> unat sl"
    show "heap_agentic_cap_C_update (\<lambda>h. h(?P i := (caps_C ?new).[i])) s = s"
      unfolding elt[OF i(1)] if_not_P[OF i(2)] by (rule cap_heap_noop)
    show "heap_agentic_cap_C_update (\<lambda>h. h(?P i := (caps_C ?new).[i]))
        (heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := f (h (cap_ptr m pd sl)))) s) =
        heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := f (h (cap_ptr m pd sl)))) s"
      unfolding elt[OF i(1)] if_not_P[OF i(2)] using ne[OF i] by (cases s) (simp add: fun_eq_iff)
  qed
  then show ?thesis unfolding heap_agentic_pd_C_map_def ded by simp
qed

lemma pd_map_noop: "heap_agentic_pd_C_map p (\<lambda>_. heap_agentic_pd_C s p) s = s"
proof -
  have "heap_agentic_pd_C_map p (\<lambda>_. heap_agentic_pd_C s p) s =
      dedicated_heap_agentic_pd_C_update (upd_fun p (\<lambda>old. merge_addressable_fields old (heap_agentic_pd_C s p))) s"
    by (rule heap_agentic_pd_C_map_scalar[where f = "\<lambda>_. heap_agentic_pd_C s p"]) simp
  also have "\<dots> = dedicated_heap_agentic_pd_C_update (upd_fun p (\<lambda>x. x)) s"
    by (rule dedicated_pd_upd_cong) (cases "dedicated_heap_agentic_pd_C s p", simp add: heap_agentic_pd_C_def)
  also have "\<dots> = s" by (cases s) (simp add: upd_fun_def)
  finally show ?thesis .
qed

lemma monitor_map_one_cap:
  assumes pd: "pd < 16" and sl: "sl < 65"
  shows "heap_agentic_monitor_C_map m
      (\<lambda>_. pds_C_update (fupdate (unat pd) (caps_C_update (fupdate (unat sl) f))) (heap_agentic_monitor_C s m)) s =
    heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := f (h (cap_ptr m pd sl)))) s"
proof -
  let ?p = "PTR(agentic_pd_C[16]) &(m\<rightarrow>[''pds_C''])"
  let ?new = "pds_C_update (fupdate (unat pd) (caps_C_update (fupdate (unat sl) f))) (heap_agentic_monitor_C s m)"
  let ?P = "\<lambda>i. array_ptr_index ?p False i"
  let ?t = "heap_agentic_cap_C_update (\<lambda>h. h(cap_ptr m pd sl := f (h (cap_ptr m pd sl)))) s"
  have k: "unat pd < 16" using pd by unat_arith
  have w: "of_nat i < (16 :: 32 word)" "unat (of_nat i :: 32 word) = i" if "i < 16" for i
    using that by (simp_all add: word_less_nat_alt unat_of_nat)
  have P: "?P i = pd_ptr m (of_nat i)" if "i < 16" for i
    using array_ptr_index_pd_ptr[OF w(1)[OF that], of m] unfolding w(2)[OF that] .
  have Pk: "?P (unat pd) = pd_ptr m pd" by (rule array_ptr_index_pd_ptr[OF pd])
  have ded: "dedicated_heap_agentic_monitor_C_update (upd_fun m (\<lambda>old. merge_addressable_fields old ?new)) s = s"
  proof -
    have "dedicated_heap_agentic_monitor_C_update (upd_fun m (\<lambda>old. merge_addressable_fields old ?new)) s =
        dedicated_heap_agentic_monitor_C_update (upd_fun m (\<lambda>x. x)) s"
      by (rule dedicated_mon_upd_cong)
        (cases "dedicated_heap_agentic_monitor_C s m", simp add: heap_agentic_monitor_C_def)
    also have "\<dots> = s" by (cases s) (simp add: upd_fun_def)
    finally show ?thesis .
  qed
  have objs: "agentic_object_C.heap_array_map (PTR(agentic_object_C[32]) &(m\<rightarrow>[''objects_C''])) (\<lambda>_. objects_C ?new) x = x"
    if "heap_agentic_object_C x = heap_agentic_object_C s" for x
  proof -
    have "objects_C ?new = agentic_object_C.heap_array x (PTR(agentic_object_C[32]) &(m\<rightarrow>[''objects_C'']))"
      by (simp add: heap_agentic_monitor_C_def agentic_object_C.heap_array_def that)
    then show ?thesis by (simp add: agentic_object_C.array.write_read)
  qed
  have elt: "(pds_C ?new).[i] = (if i = unat pd then caps_C_update (fupdate (unat sl) f) (heap_agentic_pd_C s (?P i))
      else heap_agentic_pd_C s (?P i))" if "i < 16" for i
    using that k by (simp add: fupdate_def heap_agentic_monitor_C_def agentic_pd_C.heap_array_index)
  have other: "heap_agentic_pd_C ?t (?P i) = heap_agentic_pd_C s (?P i)" if i: "i < 16" "i \<noteq> unat pd" for i
  proof -
    have "caps_C (heap_agentic_pd_C ?t (?P i)) = caps_C (heap_agentic_pd_C s (?P i))"
    proof (rule cart_eq[THEN iffD2], intro allI impI)
      fix j assume "j < CARD(65)"
      then have j: "of_nat j < (65 :: 32 word)" "unat (of_nat j :: 32 word) = j"
        by (simp_all add: word_less_nat_alt unat_of_nat)
      have "cap_ptr m (of_nat i) (of_nat j) \<noteq> cap_ptr m pd sl"
        using cap_ptr_eq_iff[OF w(1)[OF i(1)] pd j(1) sl, of m] w(2)[OF i(1)] i(2) by metis
      then have "get_c_cap ?t m (of_nat i) (of_nat j) = get_c_cap s m (of_nat i) (of_nat j)" by simp
      then show "caps_C (heap_agentic_pd_C ?t (?P i)).[j] = caps_C (heap_agentic_pd_C s (?P i)).[j]"
        unfolding P[OF i(1)] using caps_C_heap_pd_eq[OF w(1)[OF i(1)] j(1), of _ m] unfolding j(2) by metis
    qed
    then show ?thesis by (simp add: heap_agentic_pd_C_def)
  qed
  have "agentic_pd_C.heap_array_map ?p (\<lambda>_. pds_C ?new) s = ?t"
    unfolding agentic_pd_C.heap_array_map_def c16
  proof (rule fold_one_step[OF k])
    show "heap_agentic_pd_C_map (?P (unat pd)) (\<lambda>_. (pds_C ?new).[unat pd]) s = ?t"
      unfolding elt[OF k] Pk if_P[OF refl] by (rule pd_map_one_cap[OF pd sl])
    fix i assume i: "i < 16" "i \<noteq> unat pd"
    show "heap_agentic_pd_C_map (?P i) (\<lambda>_. (pds_C ?new).[i]) s = s"
      unfolding elt[OF i(1)] if_not_P[OF i(2)] by (rule pd_map_noop)
    show "heap_agentic_pd_C_map (?P i) (\<lambda>_. (pds_C ?new).[i]) ?t = ?t"
      unfolding elt[OF i(1)] if_not_P[OF i(2)] other[OF i, symmetric] by (rule pd_map_noop)
  qed
  then show ?thesis unfolding heap_agentic_monitor_C_map_def ded using objs by simp
qed

section \<open>Taking a buffer back from its client\<close>

lemma evict'_mid:
  assumes md: "mid m s" and pd: "pd < pd_cnt s m" and ob: "ob < obj_cnt s m"
    and susp: "suspensions_C (get_c_pd s m pd) = 0"
  shows "evict' m pd ob \<bullet> s \<lbrace> \<lambda>Res r t. mid m t \<and> loses pd 0 0 (view m s) (view m t) \<and>
    (r \<noteq> 0 \<longrightarrow> (\<forall>x < obj_cnt s m. map_ok (view m s) pd x \<longrightarrow> map_ok (view m t) pd x)) \<rbrace>"
proof -
  note mv = midD(1)[OF md] and p16 = midD(5)[OF md pd] and o32 = midD(6)[OF md ob] and n64 = mid_slots(1)[OF md pd]
  let ?n = "slots_C (get_c_pd s m pd)"
  define J where "J = (\<lambda>(ok :: 8 word, sl) t. 1 \<le> sl \<and> sl \<le> ?n + 1 \<and> mid m t \<and>
    loses pd 0 0 (view m s) (view m t) \<and>
    (\<forall>x < obj_cnt s m. x \<noteq> ob \<longrightarrow> map_ok (view m s) pd x \<longrightarrow> map_ok (view m t) pd x))"
  have J: "J (ok', sl + 1) t \<and> sl < 65 \<and> IS_VALID(agentic_cap_C) t (cap_ptr m pd sl) \<and>
      (object_C (get_c_cap t m pd sl) = ob \<longrightarrow> J (ok', sl + 1) (heap_agentic_cap_C_update
        (\<lambda>h. h(cap_ptr m pd sl := rights_C_update (\<lambda>_. 0) (h (cap_ptr m pd sl))))
        (t\<lparr>phantom_machine_state_'' := plat_do_set_rights pd sl 0 (phantom_machine_state_'' t)\<rparr>))) \<and>
      (\<forall>ps' \<in> plat_less_cap pd sl (phantom_machine_state_'' t). J (ok', sl + 1) (t\<lparr>phantom_machine_state_'' := ps'\<rparr>))"
    if "J (ok, sl) t" "sl \<le> slots_C (get_c_pd t m pd)" for ok ok' sl t
  proof -
    note le0 = that(2)
    have ge: "1 \<le> sl" and mt: "mid m t" and l: "loses pd 0 0 (view m s) (view m t)"
      and k: "\<forall>x < obj_cnt s m. x \<noteq> ob \<longrightarrow> map_ok (view m s) pd x \<longrightarrow> map_ok (view m t) pd x"
      using that(1) unfolding J_def by simp_all
    note a = changed_same[OF l p16]
    have pt: "pd < pd_cnt t m" and le': "sl \<le> ?n" using a(1,3) pd that(2) by simp_all
    note next_sl = loop_step(2,3)[OF le' n64]
    have sl65: "sl < 65" by (rule mid_slots(4)[OF mt pt ge that(2)])
    let ?set = "heap_agentic_cap_C_update
        (\<lambda>h. h(cap_ptr m pd sl := rights_C_update (\<lambda>_. 0) (h (cap_ptr m pd sl))))
        (t\<lparr>phantom_machine_state_'' := plat_do_set_rights pd sl 0 (phantom_machine_state_'' t)\<rparr>)"
    have mvs: "mon_valid ?set m" using midD(1)[OF mt] by simp
    have "J (ok', sl + 1) ?set" if o: "object_C (get_c_cap t m pd sl) = ob"
    proof -
      note st = after_set_rights[OF mt pt ge le0 within_0 refl mvs]
      have "map_ok (view m ?set) pd x" if "x < obj_cnt s m" "x \<noteq> ob" "map_ok (view m s) pd x" for x
        using st(4)[of x] k that o by blast
      then show ?thesis unfolding J_def using next_sl st(1) loses_trans0(1)[OF l st(2)] by simp
    qed
    moreover have "J (ok', sl + 1) (t\<lparr>phantom_machine_state_'' := ps'\<rparr>)"
      if "ps' \<in> plat_less_cap pd sl (phantom_machine_state_'' t)" for ps'
    proof -
      let ?t = "t\<lparr>phantom_machine_state_'' := ps'\<rparr>"
      have tr: "trims m pd t ?t" by (rule less_cap_trims[OF mt pt that])
      have "map_ok (view m ?t) pd x" if "x < obj_cnt s m" "x \<noteq> ob" "map_ok (view m s) pd x" for x
        using keeps_maps_map_ok[OF trims_loses[OF tr] trims_keeps[OF tr] midD(2)[OF mt], of x] k that a(2) by simp
      then show ?thesis
        unfolding J_def using next_sl trims_mid[OF tr] loses_trans0(1)[OF l trims_loses[OF tr]] by simp
    qed
    moreover have "J (ok', sl + 1) t" unfolding J_def using next_sl mt l k by simp
    ultimately show ?thesis using sl65 mon_validD(3)[OF midD(1)[OF mt] p16 sl65] by blast
  qed
  have slots: "slots_C (get_c_pd t m pd) = ?n" if "J a t" for a t
    using that changed_same(3)[OF _ p16] unfolding J_def by (auto split: prod.splits)
  let ?Q = "\<lambda>(r :: 8 word) t. mid m t \<and> loses pd 0 0 (view m s) (view m t) \<and>
    (r \<noteq> 0 \<longrightarrow> (\<forall>x < obj_cnt s m. map_ok (view m s) pd x \<longrightarrow> map_ok (view m t) pd x))"
  have last: "IS_VALID(agentic_monitor_C) t m \<and> ?Q (if mapped_C (get_c_obj t m ob).[unat pd] \<noteq> 0 then 0 else ok) t \<and>
      (mapped_C (get_c_obj t m ob).[unat pd] \<noteq> 0 \<longrightarrow> unmap' m pd ob \<bullet> t \<lbrace> \<lambda>Res r t'. ?Q r t' \<rbrace>)"
    if "J (ok, sl) t" for ok sl t
  proof -
    have mt: "mid m t" and l: "loses pd 0 0 (view m s) (view m t)"
      and k: "\<forall>x < obj_cnt s m. x \<noteq> ob \<longrightarrow> map_ok (view m s) pd x \<longrightarrow> map_ok (view m t) pd x"
      using that unfolding J_def by simp_all
    note a = changed_same[OF l p16]
    have pt: "pd < pd_cnt t m" "ob < obj_cnt t m" "suspensions_C (get_c_pd t m pd) = 0" using a(1,2,4) pd ob susp by simp_all
    have none: "map_ok (view m t) pd ob" if "mapped_C (get_c_obj t m ob).[unat pd] = 0"
      using vstruct_pd(3)[OF midD(2)[OF mt], of pd ob] pt that
      unfolding map_ok_def by (auto simp: view_obj(7)[OF o32 p16])
    have un: "?Q r t'" if u: "trims m pd t t' \<and> (r \<noteq> 0 \<longrightarrow> map_ok (view m t') pd ob)" for r t'
    proof -
      have tr: "trims m pd t t'" using u by simp
      have "map_ok (view m t') pd x" if "r \<noteq> 0" "x < obj_cnt s m" "map_ok (view m s) pd x" for x
        using keeps_maps_map_ok[OF trims_loses[OF tr] trims_keeps[OF tr] midD(2)[OF mt], of x] k u that a(2)
        by (cases "x = ob") simp_all
      then show ?thesis using trims_mid[OF tr] loses_trans0(1)[OF l trims_loses[OF tr]] by simp
    qed
    have "?Q (if mapped_C (get_c_obj t m ob).[unat pd] \<noteq> 0 then 0 else ok) t"
      using mt l k none by auto
    moreover have "unmap' m pd ob \<bullet> t \<lbrace> \<lambda>Res r t'. ?Q r t' \<rbrace>"
      by (rule runs_to_weaken[OF unmap'_mid[OF mt pt]]) (use un in \<open>auto split: exception_or_result_splits\<close>)
    ultimately show ?thesis using mon_validD(1)[OF midD(1)[OF mt]] by blast
  qed
  show ?thesis
    unfolding evict'_def
    apply runs_to_vcg
    subgoal by (rule p16)
    subgoal by (rule mon_validD(1)[OF mv])
    subgoal by (rule mon_validD(2)[OF mv p16])
    apply (rule runs_to_whileLoop_res[where
        R="measure (\<lambda>((_, sl), _). Suc (unat ?n) - unat sl)" and I=J])
    subgoal for a t
      apply (cases a)
      subgoal for ok sl
        apply clarsimp
        subgoal premises p
        proof -
          have I: "J (ok, sl) t" and le: "sl \<le> slots_C (get_c_pd t m pd)" using p by simp_all
          note b = J[OF I le]
          have sl65: "sl < 65" using b by blast
          have less: "Suc (unat ?n) - unat (sl + 1) < Suc (unat ?n) - unat sl"
            by (rule loop_step(5)[OF _ n64]) (use le slots[OF I] in simp)
          show ?thesis
            unfolding field_lvalue_caps_nest[OF p16 sl65]
            supply agentic_plat_cut_off'_gen[runs_to_vcg]
            apply runs_to_vcg
            using b less by (auto split: if_splits)
        qed
        done
      done
    subgoal for a t
      apply (cases a)
      subgoal for ok sl
        using last[of ok sl t]
        apply clarsimp
        supply pds_C_heap_monitor_eq[OF p16, simp] objects_C_heap_monitor_eq[OF o32, simp]
        apply runs_to_vcg
        using o32 by (auto split: if_splits elim!: runs_to_weaken split: exception_or_result_splits)
      done
    subgoal by (rule wf_measure)
    subgoal unfolding J_def using md loop_start[OF n64] by simp
    done
qed

end
