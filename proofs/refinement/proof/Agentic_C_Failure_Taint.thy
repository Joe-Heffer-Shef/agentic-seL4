(*
 * raise_taint keeps a domain within its taint, or marks it as failed, whatever the platform calls
 * return.
 *)

theory Agentic_C_Failure_Taint
  imports Agentic_C_Failure_Slot
begin

section \<open>Raising a domain's taint\<close>

lemma admits'_view:
  assumes mv: "mon_valid s m" and o32: "ob < 32"
  shows "admits' (obj_ptr m ob) l \<bullet> s \<lbrace> \<lambda>Res r s'. s' = s \<and> (r \<noteq> 0 \<longleftrightarrow> vadm (view m s) ob l) \<rbrace>"
  unfolding admits'_def
  supply is_memory'_spec[OF mv o32, runs_to_vcg]
  apply runs_to_vcg
  using mon_validD(4)[OF mv o32] by (auto simp: vadm_def view_obj[OF o32] split: if_splits)

lemma keeps_all_trans:
  assumes "keeps_all m pd s t" "keeps_all m pd t t'" "loses pd d l (view m s) (view m t)"
    "loses pd d' l' (view m t) (view m t')"
  shows "keeps_all m pd s t'"
  using assms losesD(2)[OF assms(3)] losesD(14)[OF assms(4)] unfolding keeps_all_def by auto

lemma keeps_maps_all:
  assumes "mid m s" "loses pd d l (view m s) (view m t)" "keeps_maps pd (view m s) (view m t)"
  shows "keeps_all m pd s t"
  using keeps_maps_map_ok[OF assms(2,3) midD(2)[OF assms(1)]] unfolding keeps_all_def by simp

lemma loses_slot_ok':
  assumes "loses pd 0 0 (view m s) (view m t)" "slot_ok (view m s) pd sl"
  shows "slot_ok (view m t) pd sl"
  using loses_slot_ok[OF assms] .

lemma raise_taint'_mid:
  assumes md: "mid m s" and pd: "pd < pd_cnt s m" and susp: "suspensions_C (get_c_pd s m pd) = 0"
  shows "raise_taint' m pd labels \<bullet> s \<lbrace> \<lambda>Res r t. mid m t \<and> loses pd 0 labels (view m s) (view m t) \<and>
    keeps_all m pd s t \<and> (\<not> v_failed (view m t) pd \<longrightarrow> slots_ok (view m t) pd) \<rbrace>"
proof -
  note mv = midD(1)[OF md] and st = midD(2)[OF md] and p16 = midD(5)[OF md pd]
  let ?n = "slots_C (get_c_pd s m pd)"
  define I where "I = (\<lambda>(ok :: 8 word, sl) t. 1 \<le> sl \<and> sl \<le> ?n + 1 \<and> mid m t \<and>
    loses pd 0 labels (view m s) (view m t) \<and> keeps_all m pd s t \<and>
    (\<not> v_failed (view m t) pd \<longrightarrow> (\<forall>k. 1 \<le> k \<and> k < sl \<longrightarrow> slot_ok (view m t) pd k)))"
  note n64 = mid_slots(1)[OF md pd]
  let ?s0 = "dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (taint_C_update (\<lambda>a. a OR labels))) s"
  have start: "I (1, 1) ?s0"
  proof -
    have t: "vstruct (view m ?s0) \<and> loses pd 0 labels (view m s) (view m ?s0) \<and> keeps_maps pd (view m s) (view m ?s0)"
      by (rule taint_step[OF st]) (simp add: view_pd_upd(3)[OF p16])
    show ?thesis unfolding I_def
      using t mv keeps_maps_all[OF md] loop_start[OF n64] by (auto simp: mid_def)
  qed
  have step: "\<exists>hit. (hit \<longrightarrow> live_C (get_c_cap t m pd sl) \<noteq> 0 \<and> rights_C (get_c_cap t m pd sl) AND MASK_WC \<noteq> 0) \<and>
      (live_C (get_c_cap t m pd sl) \<noteq> 0 \<and> rights_C (get_c_cap t m pd sl) AND MASK_WC \<noteq> 0 \<longrightarrow>
        admits' (obj_ptr m (object_C (get_c_cap t m pd sl))) (taint_C (get_c_pd t m pd)) \<bullet> t
          \<lbrace> \<lambda>Res r t'. t' = t \<and> (r = 0 \<longleftrightarrow> hit) \<rbrace>) \<and>
      (hit \<longrightarrow> cut_off' m pd sl (rights_C (get_c_cap t m pd sl) AND NOT MASK_WC) \<bullet> t
        \<lbrace> \<lambda>Res r t'. \<forall>ok. I (ok, sl + 1) t' \<rbrace>) \<and>
      (\<not> hit \<longrightarrow> (\<forall>ok. I (ok, sl + 1) t))"
    and bounds: "sl < 65" "object_C (get_c_cap t m pd sl) < 32" "IS_VALID(agentic_cap_C) t (cap_ptr m pd sl)"
    if I: "I (ok0, sl) t" and le: "sl \<le> slots_C (get_c_pd t m pd)" for ok0 sl t
  proof -
    have ge: "1 \<le> sl" and mt: "mid m t" and l: "loses pd 0 labels (view m s) (view m t)" and k: "keeps_all m pd s t"
      and ok: "\<not> v_failed (view m t) pd \<longrightarrow> (\<forall>k. 1 \<le> k \<and> k < sl \<longrightarrow> slot_ok (view m t) pd k)"
      using I unfolding I_def by simp_all
    note a = changed_same[OF l p16]
    have pt: "pd < pd_cnt t m" and s0: "suspensions_C (get_c_pd t m pd) = 0" and le': "sl \<le> ?n"
      using a(1,3,4) pd susp le by simp_all
    interpret one_slot m t pd sl by unfold_locales (rule mt pt ge le s0)+
    show "sl < 65" "object_C (get_c_cap t m pd sl) < 32" by (rule slot)+
    show "IS_VALID(agentic_cap_C) t (cap_ptr m pd sl)" by (rule mon_validD(3)[OF mv p16 slot(3)])
    note next_sl = loop_step(2-4)[OF le' n64]
    let ?hit = "live_C (get_c_cap t m pd sl) \<noteq> 0 \<and> the_rights AND MASK_WC \<noteq> 0 \<and>
      \<not> vadm (view m t) the_ob (taint_C (get_c_pd t m pd))"
    have sok: "slot_ok (view m t) pd sl \<longleftrightarrow> \<not> ?hit"
      unfolding slot_ok_def by (auto simp: view_cap[OF p16 slot(3)] view_pd[OF p16])
    have after: "I (ok', sl + 1) t'" if "slot_settled m pd sl (the_rights AND NOT MASK_WC) t t'" for t' ok'
    proof -
      have q: "mid m t'" "loses pd 0 0 (view m t) (view m t')" "keeps_all m pd t t'"
          "\<not> v_failed (view m t') pd \<longrightarrow> within (v_rights (view m t') pd sl) (the_rights AND NOT 6)"
        using that unfolding slot_settled_def by simp_all
      have z: "x AND 6 = 0" if "within x (y AND NOT 6)" for x y :: "32 word"
        using within_meets[OF that, of 6] by (auto simp: and.assoc)
      have "slot_ok (view m t') pd k" if "\<not> v_failed (view m t') pd" "1 \<le> k" "k < sl + 1" for k
      proof (cases "k = sl")
        case True
        then show ?thesis using z q(4) that(1) unfolding slot_ok_def by blast
      next
        case False
        then show ?thesis using loses_slot_ok'[OF q(2)] ok losesD(14)[OF q(2)] that next_sl(3)[of k] by blast
      qed
      then show ?thesis
        unfolding I_def using q(1) loses_trans0(1)[OF l q(2)] keeps_all_trans[OF k q(3) l q(2)] next_sl by simp
    qed
    have cut: "cut_off' m pd sl (the_rights AND NOT MASK_WC) \<bullet> t \<lbrace> \<lambda>Res r t'. \<forall>ok. I (ok, sl + 1) t' \<rbrace>"
      apply (rule runs_to_weaken[OF cut_off'_mid[OF within_and(1)]])
      apply (split exception_or_result_splits)
      apply (intro conjI allI impI)
       apply simp
      apply (rule after; simp)
      done
    have skip: "I (ok', sl + 1) t" if "\<not> ?hit" for ok'
      unfolding I_def using mt l k ok sok that next_sl by auto
    have adm: "admits' (obj_ptr m the_ob) (taint_C (get_c_pd t m pd)) \<bullet> t
        \<lbrace> \<lambda>Res r t'. t' = t \<and> (r = 0 \<longleftrightarrow> ?hit) \<rbrace>"
      if "live_C (get_c_cap t m pd sl) \<noteq> 0 \<and> the_rights AND MASK_WC \<noteq> 0"
      by (rule runs_to_weaken[OF admits'_view[OF mv slot(2)]]) (use that in \<open>auto split: exception_or_result_splits\<close>)
    show "\<exists>hit. (hit \<longrightarrow> live_C (get_c_cap t m pd sl) \<noteq> 0 \<and> the_rights AND MASK_WC \<noteq> 0) \<and>
      (live_C (get_c_cap t m pd sl) \<noteq> 0 \<and> the_rights AND MASK_WC \<noteq> 0 \<longrightarrow>
        admits' (obj_ptr m the_ob) (taint_C (get_c_pd t m pd)) \<bullet> t \<lbrace> \<lambda>Res r t'. t' = t \<and> (r = 0 \<longleftrightarrow> hit) \<rbrace>) \<and>
      (hit \<longrightarrow> cut_off' m pd sl (the_rights AND NOT MASK_WC) \<bullet> t \<lbrace> \<lambda>Res r t'. \<forall>ok. I (ok, sl + 1) t' \<rbrace>) \<and>
      (\<not> hit \<longrightarrow> (\<forall>ok. I (ok, sl + 1) t))"
      by (rule exI[of _ ?hit]) (use adm cut skip in blast)
  qed
  have slots: "slots_C (get_c_pd t m pd) = ?n" if "I a t" for a t
    using that changed_same(3)[OF _ p16] unfolding I_def by (auto split: prod.splits)
  show ?thesis
    unfolding raise_taint'_def
    apply runs_to_vcg
    subgoal by (rule p16)
    subgoal by (rule mon_validD(1)[OF mv])
    subgoal by (rule mon_validD(2)[OF mv p16])
    apply (rule runs_to_whileLoop_res[where
        R="measure (\<lambda>((_, sl), _). Suc (unat ?n) - unat sl)" and I=I])
    subgoal for a t
      apply (cases a)
      subgoal for ok sl
        apply clarsimp
        subgoal premises p
        proof -
          have I: "I (ok, sl) t" and le: "sl \<le> slots_C (get_c_pd t m pd)" using p by simp_all
          note b = bounds[OF I le]
          have less: "Suc (unat ?n) - unat (sl + 1) < Suc (unat ?n) - unat sl"
            by (rule loop_step(5)[OF _ n64]) (use le slots[OF I] in simp)
          obtain hit where hit: "hit \<Longrightarrow> live_C (get_c_cap t m pd sl) \<noteq> 0"
            "hit \<Longrightarrow> rights_C (get_c_cap t m pd sl) AND MASK_WC \<noteq> 0"
            and adm: "live_C (get_c_cap t m pd sl) \<noteq> 0 \<Longrightarrow> rights_C (get_c_cap t m pd sl) AND MASK_WC \<noteq> 0 \<Longrightarrow>
              admits' (obj_ptr m (object_C (get_c_cap t m pd sl))) (taint_C (get_c_pd t m pd)) \<bullet> t
                \<lbrace> \<lambda>Res r t'. t' = t \<and> (r = 0 \<longleftrightarrow> hit) \<rbrace>"
            and cut: "hit \<Longrightarrow> cut_off' m pd sl (rights_C (get_c_cap t m pd sl) AND NOT MASK_WC) \<bullet> t
              \<lbrace> \<lambda>Res r t'. \<forall>ok. I (ok, sl + 1) t' \<rbrace>"
            and skip: "\<not> hit \<Longrightarrow> \<forall>ok. I (ok, sl + 1) t"
            using step[OF I le] by blast
          show ?thesis
            unfolding field_lvalue_caps_nest[OF p16 b(1)] mask_consts_eq
            apply runs_to_vcg
            subgoal by (rule b(1))
            subgoal by (rule b(3))
            subgoal by (rule b(2))
            subgoal
              unfolding array_ptr_index_obj_ptr[OF b(2)]
              apply (rule runs_to_weaken[OF adm], assumption, assumption)
              apply (clarsimp split: exception_or_result_splits)
              apply (cases hit)
              subgoal
                apply simp
                apply runs_to_vcg
                apply (rule runs_to_weaken[OF cut[simplified]], assumption)
                using less by (auto split: exception_or_result_splits)
              subgoal
                using less skip by simp
              done
            using less hit skip by blast+
        qed
        done
      done
    subgoal for a t
      apply (cases a)
      subgoal for ok sl
        using slots[of a t] loop_exit[OF _ _ n64, of sl]
        by (auto simp: I_def slots_ok_def view_pd[OF p16])
      done
    subgoal by (rule wf_measure)
    subgoal using start by simp
    done
qed

end
