(*
 * Taking rights from one capability, whatever the platform calls return: the state while the
 * domain is suspended for it, and cut_off.
 *)

theory Agentic_C_Failure_Slot
  imports Agentic_C_Failure_Helpers
begin

section \<open>Changing one slot\<close>

text \<open>
  \<open>pending m pd sl rs s w t ok\<close> describes a change to a slot that only has to be ended: the domain
  has been stopped if \<open>w\<close> says so, and with \<open>ok\<close> the slot and the mappings are in order.
\<close>

definition pending :: "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow>
    8 word \<Rightarrow> lifted_globals \<Rightarrow> 8 word \<Rightarrow> bool" where
  "pending m pd sl rs s w t ok \<longleftrightarrow> mid m t \<and>
    loses pd (if w = 0 then 0 else 1) 0 (view m s) (view m t) \<and>
    (ok \<noteq> 0 \<longrightarrow> within (v_rights (view m t) pd sl) rs \<and>
      (\<forall>ob < obj_cnt s m. map_ok (view m s) pd ob \<longrightarrow> map_ok (view m t) pd ob))"

lemma pending_less: "pending m pd sl rs s w t ok \<Longrightarrow> ok' \<noteq> 0 \<longrightarrow> ok \<noteq> 0 \<Longrightarrow> pending m pd sl rs s w t ok'"
  unfolding pending_def by blast

definition slot_settled :: "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow>
    lifted_globals \<Rightarrow> bool" where
  "slot_settled m pd sl rs s t \<longleftrightarrow> mid m t \<and> loses pd 0 0 (view m s) (view m t) \<and>
    (\<not> v_failed (view m t) pd \<longrightarrow> within (v_rights (view m t) pd sl) rs) \<and> keeps_all m pd s t"

lemma pending_end:
  assumes pd: "pd < pd_cnt s m" and p16: "pd < 16" and susp: "suspensions_C (get_c_pd s m pd) = 0"
    and pn: "pending m pd sl rs s w t ok"
  shows "end' m pd w ok \<bullet> t \<lbrace> \<lambda>Res r t'. slot_settled m pd sl rs s t' \<rbrace>"
proof -
  have l: "loses pd (if w = 0 then 0 else 1) 0 (view m s) (view m t)" and md: "mid m t"
    using pn unfolding pending_def by simp_all
  note a = changed_same[OF l p16]
  have s3: "suspensions_C (get_c_pd t m pd) = (if w = 0 then 0 else 1)" "pd < pd_cnt t m"
    using a(1,4) susp pd by simp_all
  show ?thesis
  proof (rule runs_to_weaken[OF end'_mid[OF md s3(2,1), of ok]], clarsimp split: exception_or_result_splits)
    fix t4
    assume e: "mid m t4" "only_stops pd (if w = 0 then 0 else - 1) (view m t) (view m t4)"
      "ok = 0 \<longrightarrow> v_failed (view m t4) pd"
    note d = only_stopsD[OF e(2)]
    have "loses pd 0 0 (view m s) (view m t4)"
      using loses_trans[OF l stops_loses[OF e(2)]] by (simp split: if_splits)
    moreover have "\<not> v_failed (view m t4) pd \<longrightarrow> within (v_rights (view m t4) pd sl) rs"
      using pn e(3) unfolding d(1) pending_def by blast
    moreover have "keeps_all m pd s t4"
      using pn e(3) unfolding keeps_all_def d(7) pending_def by blast
    ultimately show "slot_settled m pd sl rs s t4" using e(1) unfolding slot_settled_def by simp
  qed
qed

locale one_slot =
  fixes m :: "agentic_monitor_C ptr" and s :: lifted_globals and pd sl :: "32 word"
  assumes md: "mid m s" and pd: "pd < pd_cnt s m" and sl: "1 \<le> sl" "sl \<le> slots_C (get_c_pd s m pd)"
    and susp: "suspensions_C (get_c_pd s m pd) = 0"
begin

abbreviation "the_ob \<equiv> object_C (get_c_cap s m pd sl)"
abbreviation "the_rights \<equiv> rights_C (get_c_cap s m pd sl)"

lemmas mv = midD(1)[OF md] and p16 = midD(5)[OF md pd]
  and slot = mid_slots(2-4)[OF md pd sl]

definition waits :: "32 word \<Rightarrow> 8 word \<Rightarrow> bool" where
  "waits removed w \<longleftrightarrow> (w \<noteq> 0 \<longleftrightarrow> \<not> v_mem (view m s) the_ob \<and> removed AND MASK_WC \<noteq> 0)"

lemma must_wait: "must_wait' (obj_ptr m the_ob) removed \<bullet> s \<lbrace> \<lambda>Res w s'. s' = s \<and> waits removed w \<rbrace>"
  by (rule runs_to_weaken[OF must_wait'_spec[OF mv slot(2)]])
    (auto simp: waits_def view_obj[OF slot(2)] split: exception_or_result_splits)

definition paused :: "8 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "paused w t \<longleftrightarrow> mid m t \<and> only_stops pd (if w = 0 then 0 else 1) (view m s) (view m t)"

lemma begin_paused: "begin' m pd w \<bullet> s \<lbrace> \<lambda>Res r t. paused w t \<rbrace>"
  by (rule runs_to_weaken[OF begin'_mid[OF md pd]]) (auto simp: paused_def split: exception_or_result_splits)

lemma pausedD:
  assumes "paused w t"
  shows "mid m t" "mon_valid t m" "pd < pd_cnt t m" "sl \<le> slots_C (get_c_pd t m pd)"
      "object_C (get_c_cap t m pd sl) = the_ob" "rights_C (get_c_cap t m pd sl) = the_rights"
      "obj_cnt t m = obj_cnt s m" "suspensions_C (get_c_pd t m pd) = (if w = 0 then 0 else 1)"
      "loses pd (if w = 0 then 0 else 1) 0 (view m s) (view m t)" "map_ok (view m t) = map_ok (view m s)"
proof -
  show md': "mid m t" using assms unfolding paused_def by simp
  then show "mon_valid t m" by (rule midD(1))
  have o: "only_stops pd (if w = 0 then 0 else 1) (view m s) (view m t)" using assms unfolding paused_def by simp
  note a = changed_same[OF stops_loses[OF o] p16]
  show "loses pd (if w = 0 then 0 else 1) 0 (view m s) (view m t)" by (rule stops_loses[OF o])
  show "map_ok (view m t) = map_ok (view m s)" by (rule only_stopsD(7)[OF o])
  show "pd < pd_cnt t m" "sl \<le> slots_C (get_c_pd t m pd)" "obj_cnt t m = obj_cnt s m"
    using a(1-3) pd sl by simp_all
  show "object_C (get_c_cap t m pd sl) = the_ob" by (rule a(7)[OF slot(3)])
  show "suspensions_C (get_c_pd t m pd) = (if w = 0 then 0 else 1)" using a(4) susp by simp
  show "rights_C (get_c_cap t m pd sl) = the_rights"
    using only_stopsD(1)[OF o] unfolding view_cap(3)[OF p16 slot(3), symmetric] by simp
qed

lemma failed_pending:
  assumes "paused w t" "ps' \<in> plat_less_cap pd sl (phantom_machine_state_'' t)"
  shows "pending m pd sl rs s w (t\<lparr>phantom_machine_state_'' := ps'\<rparr>) 0"
  using less_cap_trims[OF pausedD(1,3)[OF assms(1)] assms(2)] loses_trans0(1)[OF pausedD(9)[OF assms(1)]]
  unfolding pending_def trims_def by blast

definition done_set :: "32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "done_set rs t t2 \<longleftrightarrow> mon_valid t2 m \<and> view m t2 = view m (heap_agentic_cap_C_update
      (\<lambda>h. h(cap_ptr m pd sl := rights_C_update (\<lambda>_. rs) (h (cap_ptr m pd sl))))
      (t\<lparr>phantom_machine_state_'' := plat_do_set_rights pd sl rs (phantom_machine_state_'' t)\<rparr>))"

lemma done_set_pending:
  assumes ps: "paused w t" and ds: "done_set rs t t2" and rs: "within rs the_rights"
  shows "mid m t2" "loses pd (if w = 0 then 0 else 1) 0 (view m s) (view m t2)" "v_rights (view m t2) pd sl = rs"
    and "x \<noteq> the_ob \<or> \<not> v_buf (view m s) the_ob \<or> (the_rights AND NOT rs) AND MASK_RW = 0 \<Longrightarrow>
      map_ok (view m s) pd x \<Longrightarrow> map_ok (view m t2) pd x"
    and "the_rights AND NOT rs = 0 \<Longrightarrow> pending m pd sl rs s w t2 ok"
proof -
  note p = pausedD[OF ps]
  note a = after_set_rights[OF p(1,3) sl(1) p(4) rs[folded p(6)] ds[unfolded done_set_def, THEN conjunct2]
      ds[unfolded done_set_def, THEN conjunct1], unfolded p(5,6,10) losesD(4)[OF p(9)]]
  show b: "mid m t2" "v_rights (view m t2) pd sl = rs" by (rule a(1), rule a(3))
  show l: "loses pd (if w = 0 then 0 else 1) 0 (view m s) (view m t2)" by (rule loses_trans0(1)[OF p(9) a(2)])
  show c: "x \<noteq> the_ob \<or> \<not> v_buf (view m s) the_ob \<or> (the_rights AND NOT rs) AND MASK_RW = 0 \<Longrightarrow>
      map_ok (view m s) pd x \<Longrightarrow> map_ok (view m t2) pd x" for x by (rule a(4))
  show "pending m pd sl rs s w t2 ok" if "the_rights AND NOT rs = 0"
    using b l c that unfolding pending_def by simp
qed

lemma clean_up_pending:
  assumes ps: "paused w t" and ds: "done_set rs t t2" and rs: "within rs the_rights"
    and w: "waits (the_rights AND NOT rs) w" and ob: "ob = the_ob"
  shows "clean_up' m pd ob badge (the_rights AND NOT rs) rs \<bullet> t2 \<lbrace> \<lambda>Res r t3. pending m pd sl rs s w t3 r \<rbrace>"
proof -
  note d = done_set_pending[OF ps ds rs]
  note a = changed_same[OF d(2) p16] and v = losesD[OF d(2)]
  have pre: "pd < pd_cnt t2 m" "the_ob < obj_cnt t2 m" "v_mem (view m t2) the_ob \<Longrightarrow> suspensions_C (get_c_pd t2 m pd) = 0"
    using a(1,2,4) pd slot(1) susp w unfolding v(5) waits_def by auto
  have fin: "pending m pd sl rs s w t3 r"
    if tr: "trims m pd t2 t3"
      and mp: "r \<noteq> 0 \<and> v_buf (view m t2) the_ob \<and> (the_rights AND NOT rs) AND MASK_RW \<noteq> 0 \<longrightarrow> map_ok (view m t3) pd the_ob"
    for r :: "8 word" and t3
  proof -
    have "map_ok (view m t3) pd x" if x: "r \<noteq> 0" "x < obj_cnt s m" "map_ok (view m s) pd x" for x
    proof (cases "x = the_ob \<and> v_buf (view m s) the_ob \<and> (the_rights AND NOT rs) AND MASK_RW \<noteq> 0")
      case True
      then show ?thesis using mp x(1) unfolding v(4) by blast
    next
      case False
      then have "map_ok (view m t2) pd x" using d(4) x(3) by blast
      then show ?thesis
        using keeps_maps_map_ok[OF trims_loses[OF tr] trims_keeps[OF tr] midD(2)[OF d(1)]] x(2) a(2) by simp
    qed
    moreover have "within (v_rights (view m t3) pd sl) rs"
      using losesD(15)[OF trims_loses[OF tr], of sl] unfolding d(3) .
    ultimately show ?thesis
      using trims_mid[OF tr] loses_trans0(1)[OF d(2) trims_loses[OF tr]] unfolding pending_def by blast
  qed
  show ?thesis
    unfolding ob
    apply (rule runs_to_weaken[OF clean_up'_mid[OF d(1) pre]])
     apply assumption
    apply (split exception_or_result_splits)
    apply (intro conjI allI impI)
     apply simp
    apply (rule fin; simp)
    done
qed

lemma cut_off'_mid:
  assumes rs: "within rs the_rights"
  shows "cut_off' m pd sl rs \<bullet> s \<lbrace> \<lambda>Res r t. slot_settled m pd sl rs s t \<rbrace>"
proof -
  have set: "done_set rs t (heap_agentic_cap_C_update
      (\<lambda>h. h(cap_ptr m pd sl := rights_C_update (\<lambda>_. rs) (h (cap_ptr m pd sl))))
      (t\<lparr>phantom_machine_state_'' := plat_do_set_rights pd sl rs (phantom_machine_state_'' t)\<rparr>))"
    if "paused w t" for w t
    using pausedD(2)[OF that] unfolding done_set_def by simp
  show ?thesis
    unfolding cut_off'_def
    apply runs_to_vcg
    subgoal by (rule slot(3))
    subgoal by (rule p16)
    subgoal by (rule mon_validD(1)[OF mv])
    subgoal by (rule mon_validD(3)[OF mv p16 slot(3)])
    subgoal by (rule slot(2))
    unfolding array_ptr_index_obj_ptr[OF slot(2)]
    apply (rule runs_to_weaken[OF must_wait])
    apply (clarsimp split: exception_or_result_splits)
    subgoal for w
      supply begin_paused[runs_to_vcg] agentic_plat_cut_off'_gen[runs_to_vcg]
      supply pending_end[OF pd p16 susp, runs_to_vcg]
      apply runs_to_vcg
      subgoal
        apply (rule runs_to_weaken[OF clean_up_pending[OF _ set rs]])
        using pausedD(5) by (auto split: exception_or_result_splits if_splits
          intro!: pending_end[OF pd p16 susp] elim: pending_less)
      subgoal using failed_pending by auto
      done
    done
qed

end

end
