(*
 * What the clean-up helpers of core.c do to the C state when every platform call succeeds.
 *)

theory Agentic_C_Cleanup
  imports Agentic_C_Helpers
begin

section \<open>Writing one object through the whole monitor\<close>

text \<open>
  AutoCorres2 turns \<open>m->objects[ob].mapped[pd] = false\<close> into a write of all 32 objects, where
  31 of them get the value they already have.
\<close>

lemma object_heap_upd_cong:
  "f (heap_agentic_object_C s) = g (heap_agentic_object_C s) \<Longrightarrow>
   heap_agentic_object_C_update f s = heap_agentic_object_C_update g s"
  by (cases s) simp

lemma objects_fold_one:
  fixes P :: "nat \<Rightarrow> agentic_object_C ptr" and s :: lifted_globals
  assumes inj: "inj_on P {..<N}" and k: "k < N"
    and V: "\<And>i. i < N \<Longrightarrow> V i = (if i = k then w else heap_agentic_object_C s (P i))"
  shows "n \<le> N \<Longrightarrow>
    fold (\<lambda>i. heap_agentic_object_C_update (\<lambda>h. h(P i := V i))) [0..<n] s =
    (if k < n then heap_agentic_object_C_update (\<lambda>h. h(P k := w)) s else s)"
proof (induction n)
  case 0
  show ?case by simp
next
  case (Suc n)
  then have n: "n < N" and IH: "fold (\<lambda>i. heap_agentic_object_C_update (\<lambda>h. h(P i := V i))) [0..<n] s =
      (if k < n then heap_agentic_object_C_update (\<lambda>h. h(P k := w)) s else s)"
    by (simp, intro Suc.IH, simp)
  have same: "heap_agentic_object_C_update (\<lambda>h. h(P n := heap_agentic_object_C s (P n))) s = s"
    by (cases s) simp
  have step: "fold F [0..<Suc n] s = F n (fold F [0..<n] s)" for F :: "nat \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals"
    by simp
  consider "n < k" | "n = k" | "k < n" by linarith
  then show ?case
  proof cases
    case 1
    then have "\<not> k < n" "\<not> k < Suc n" "n \<noteq> k" by simp_all
    then show ?thesis by (simp only: step IH V[OF n] same if_False)
  next
    case 2
    then have "\<not> k < n" "k < Suc n" "V n = w" "P n = P k" using V[OF n] by simp_all
    then show ?thesis by (simp only: step IH if_False if_True)
  next
    case 3
    then have ne: "P n \<noteq> P k" using inj n k by (auto dest: inj_onD)
    have "heap_agentic_object_C_update (\<lambda>h. h(P n := V n))
            (heap_agentic_object_C_update (\<lambda>h. h(P k := w)) s) =
          heap_agentic_object_C_update (\<lambda>h. h(P k := w)) s"
      using 3 V[OF n] ne by (cases s) (simp add: fun_eq_iff)
    moreover have "k < Suc n" using 3 by simp
    ultimately show ?thesis using 3 by (simp only: step IH if_True)
  qed
qed

lemma monitor_map_one_object:
  assumes ob: "ob < 32"
  shows "heap_agentic_monitor_C_map m
           (\<lambda>_. objects_C_update (fupdate (unat ob) f) (heap_agentic_monitor_C s m)) s =
         heap_agentic_object_C_update (\<lambda>h. h(obj_ptr m ob := f (h (obj_ptr m ob)))) s"
proof -
  let ?p = "PTR(agentic_object_C[32]) &(m\<rightarrow>[''objects_C''])"
  let ?new = "objects_C_update (fupdate (unat ob) f) (heap_agentic_monitor_C s m)"
  let ?P = "\<lambda>i. array_ptr_index ?p False i"
  have k: "unat ob < 32" using ob by unat_arith
  have P: "?P (unat ob) = obj_ptr m ob" by (rule array_ptr_index_obj_ptr[OF ob])
  have ded: "dedicated_heap_agentic_monitor_C_update
      (upd_fun m (\<lambda>old. merge_addressable_fields old ?new)) s = s"
  proof -
    have "dedicated_heap_agentic_monitor_C_update
        (upd_fun m (\<lambda>old. merge_addressable_fields old ?new)) s =
      dedicated_heap_agentic_monitor_C_update (upd_fun m (\<lambda>x. x)) s"
      by (rule dedicated_mon_upd_cong)
        (cases "dedicated_heap_agentic_monitor_C s m", simp add: heap_agentic_monitor_C_def)
    also have "\<dots> = s" by (cases s) (simp add: upd_fun_def)
    finally show ?thesis .
  qed
  have pds: "agentic_pd_C.heap_array_map (PTR(agentic_pd_C[16]) &(m\<rightarrow>[''pds_C'']))
      (\<lambda>_. pds_C ?new) s = s"
    by (simp add: heap_agentic_monitor_C_def agentic_pd_C.array.write_read)
  have inj: "inj_on ?P {..<32}"
  proof (rule inj_onI)
    fix i j assume "i \<in> {..<32}" "j \<in> {..<32}" and eq: "?P i = ?P j"
    then have i: "of_nat i < (32 :: 32 word)" "unat (of_nat i :: 32 word) = i"
      and j: "of_nat j < (32 :: 32 word)" "unat (of_nat j :: 32 word) = j"
      by (simp_all add: word_less_nat_alt unat_of_nat)
    have "obj_ptr m (of_nat i) = obj_ptr m (of_nat j)"
      using eq array_ptr_index_obj_ptr[OF i(1), of m] array_ptr_index_obj_ptr[OF j(1), of m]
      unfolding i(2) j(2) by simp
    then have "(of_nat i :: 32 word) = of_nat j" using obj_ptr_eq_iff[OF i(1) j(1)] by blast
    then show "i = j" using i(2) j(2) by metis
  qed
  have "agentic_object_C.heap_array_map ?p (\<lambda>_. objects_C ?new) s =
      heap_agentic_object_C_update (\<lambda>h. h(?P (unat ob) := f (heap_agentic_object_C s (?P (unat ob))))) s"
    unfolding agentic_object_C.heap_array_map_def
    using objects_fold_one[OF inj k, where n=32 and s=s and w="f (heap_agentic_object_C s (?P (unat ob)))"
        and V="\<lambda>i. (objects_C ?new).[i]"] k
    by (simp add: fupdate_def heap_agentic_monitor_C_def agentic_object_C.heap_array_index)
  also have "\<dots> = heap_agentic_object_C_update (\<lambda>h. h(obj_ptr m ob := f (h (obj_ptr m ob)))) s"
    unfolding P by (rule object_heap_upd_cong) simp
  finally show ?thesis unfolding heap_agentic_monitor_C_map_def ded pds .
qed

lemma phantom_object_commute:
  "phantom_machine_state_''_update k (heap_agentic_object_C_update f s) =
   heap_agentic_object_C_update f (phantom_machine_state_''_update k s)"
  by (cases s) simp

lemma heap_monitor_phantom [simp]:
  "heap_agentic_monitor_C (phantom_machine_state_''_update k s) = heap_agentic_monitor_C s"
  by (rule ext) (simp add: heap_agentic_monitor_C_def agentic_object_C.heap_array_def
      agentic_pd_C.heap_array_def heap_agentic_pd_C_def agentic_cap_C.heap_array_def)

lemma heap_pd_phantom [simp]:
  "heap_agentic_pd_C (phantom_machine_state_''_update k s) = heap_agentic_pd_C s"
  by (rule ext) (simp add: heap_agentic_pd_C_def agentic_cap_C.heap_array_def)

section \<open>Clean-up at a tool server\<close>

definition c_clean_up_endpoint ::
  "32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_clean_up_endpoint ob badge removed kept s =
    (let abort = removed AND 4 \<noteq> 0;
         drain = removed AND 2 \<noteq> 0 \<or> (abort \<and> kept AND 2 = 0)
     in if drain \<or> abort
        then s\<lparr>phantom_machine_state_'' :=
               plat_do_ask_server ob badge drain abort (phantom_machine_state_'' s)\<rparr>
        else s)"

lemma clean_up_endpoint'_ok:
  assumes pok: "plat_ok (phantom_machine_state_'' s)"
  shows "clean_up_endpoint' ob badge removed kept \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = c_clean_up_endpoint ob badge removed kept s \<rbrace>"
  unfolding clean_up_endpoint'_def c_clean_up_endpoint_def
    AGENTIC_RIGHT_CALL_def AGENTIC_RIGHT_WRITE_def
  supply agentic_plat_ask_server'_ok[OF pok, runs_to_vcg]
  apply (cases "removed AND 4 = 0"; cases "removed AND 2 = 0"; cases "kept AND 2 = 0")
  by (runs_to_vcg; simp add: Let_def)+

section \<open>Cutting a domain off from a server\<close>

definition c_reaches ::
  "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> bool" where
  "c_reaches s m pd sl srv \<longleftrightarrow>
    (let cc = get_c_cap s m pd sl; obc = get_c_obj s m (object_C cc) in
     live_C cc \<noteq> 0 \<and> to_kind (kind_C obc) \<notin> {Buffer, Store} \<and> server_C obc = srv \<and>
     rights_C cc AND MASK_WC \<noteq> 0)"

definition c_reaches_server ::
  "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> bool" where
  "c_reaches_server s m pd srv \<longleftrightarrow>
    (\<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<and> c_reaches s m pd sl srv)"

definition c_cut_endpoint ::
  "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_cut_endpoint m pd sl s =
    (let cc = get_c_cap s m pd sl; kept = rights_C cc AND NOT MASK_WC in
     c_clean_up_endpoint (object_C cc) (badge_C cc) (rights_C cc AND MASK_WC) kept
       (heap_agentic_cap_C_update
         (\<lambda>h. h(cap_ptr m pd sl := rights_C_update (\<lambda>_. kept) (h (cap_ptr m pd sl)))) s))"

text \<open>The first \<open>n\<close> slots, in the order in which the C loop visits them.\<close>

primrec c_cut_endpoints ::
  "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_cut_endpoints m pd srv 0 s = s"
| "c_cut_endpoints m pd srv (Suc n) s =
    (let t = c_cut_endpoints m pd srv n s; sl = of_nat (Suc n) in
     if c_reaches t m pd sl srv then c_cut_endpoint m pd sl t else t)"

text \<open>
  A domain that is already suspended, or has failed, is not suspended or resumed again.
\<close>

definition c_leave_server ::
  "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_leave_server m pd srv s =
    (let p = get_c_pd s m pd;
         stops = suspensions_C p = 0 \<and> failed_C p = 0;
         cut = c_cut_endpoints m pd srv (unat (slots_C p)) in
     if srv = 0xFFFFFFFF \<or> pd = srv \<or> \<not> c_reaches_server s m pd srv then s
     else if stops
     then cut (s\<lparr>phantom_machine_state_'' := plat_do_suspend pd (phantom_machine_state_'' s)\<rparr>)
            \<lparr>phantom_machine_state_'' := plat_do_resume pd (phantom_machine_state_''
              (cut (s\<lparr>phantom_machine_state_'' := plat_do_suspend pd (phantom_machine_state_'' s)\<rparr>)))\<rparr>
     else cut s)"

lemma c_clean_up_endpoint_frames [simp]:
  "mon_valid (c_clean_up_endpoint ob b removed kept s) m = mon_valid s m"
  "heap_agentic_monitor_C (c_clean_up_endpoint ob b removed kept s) = heap_agentic_monitor_C s"
  "heap_agentic_pd_C (c_clean_up_endpoint ob b removed kept s) = heap_agentic_pd_C s"
  "heap_agentic_object_C (c_clean_up_endpoint ob b removed kept s) = heap_agentic_object_C s"
  "heap_agentic_cap_C (c_clean_up_endpoint ob b removed kept s) = heap_agentic_cap_C s"
  "plat_ok (phantom_machine_state_'' (c_clean_up_endpoint ob b removed kept s)) =
     plat_ok (phantom_machine_state_'' s)"
  by (simp_all add: c_clean_up_endpoint_def Let_def heap_pd_phantom)

lemma c_cut_endpoint_frames [simp]:
  "mon_valid (c_cut_endpoint m pd sl s) m = mon_valid s m"
  "pd_cnt (c_cut_endpoint m pd sl s) m = pd_cnt s m"
  "taint_C (heap_agentic_pd_C (c_cut_endpoint m pd sl s) p) = taint_C (heap_agentic_pd_C s p)"
  "slots_C (heap_agentic_pd_C (c_cut_endpoint m pd sl s) p) = slots_C (heap_agentic_pd_C s p)"
  "suspensions_C (heap_agentic_pd_C (c_cut_endpoint m pd sl s) p) = suspensions_C (heap_agentic_pd_C s p)"
  "failed_C (heap_agentic_pd_C (c_cut_endpoint m pd sl s) p) = failed_C (heap_agentic_pd_C s p)"
  "heap_agentic_object_C (c_cut_endpoint m pd sl s) = heap_agentic_object_C s"
  "object_C (heap_agentic_cap_C (c_cut_endpoint m pd sl s) c) = object_C (heap_agentic_cap_C s c)"
  "plat_ok (phantom_machine_state_'' (c_cut_endpoint m pd sl s)) = plat_ok (phantom_machine_state_'' s)"
  by (simp_all add: c_cut_endpoint_def Let_def)

lemma c_cut_endpoints_frames [simp]:
  "mon_valid (c_cut_endpoints m pd srv n s) m = mon_valid s m"
  "pd_cnt (c_cut_endpoints m pd srv n s) m = pd_cnt s m"
  "taint_C (heap_agentic_pd_C (c_cut_endpoints m pd srv n s) p) = taint_C (heap_agentic_pd_C s p)"
  "slots_C (heap_agentic_pd_C (c_cut_endpoints m pd srv n s) p) = slots_C (heap_agentic_pd_C s p)"
  "suspensions_C (heap_agentic_pd_C (c_cut_endpoints m pd srv n s) p) = suspensions_C (heap_agentic_pd_C s p)"
  "failed_C (heap_agentic_pd_C (c_cut_endpoints m pd srv n s) p) = failed_C (heap_agentic_pd_C s p)"
  "heap_agentic_object_C (c_cut_endpoints m pd srv n s) = heap_agentic_object_C s"
  "object_C (heap_agentic_cap_C (c_cut_endpoints m pd srv n s) c) = object_C (heap_agentic_cap_C s c)"
  "plat_ok (phantom_machine_state_'' (c_cut_endpoints m pd srv n s)) = plat_ok (phantom_machine_state_'' s)"
  by (induction n) (simp_all add: Let_def)

text \<open>The cut does not read the suspension count, so it can be moved past a change to it.\<close>

lemma c_cut_endpoint_dedicated:
  "c_cut_endpoint m pd sl (dedicated_heap_agentic_pd_C_update f s) =
   dedicated_heap_agentic_pd_C_update f (c_cut_endpoint m pd sl s)"
  by (cases s) (simp add: c_cut_endpoint_def c_clean_up_endpoint_def Let_def)

lemma c_cut_endpoints_dedicated:
  "c_cut_endpoints m pd srv n (dedicated_heap_agentic_pd_C_update f s) =
   dedicated_heap_agentic_pd_C_update f (c_cut_endpoints m pd srv n s)"
  by (induction n) (simp_all add: Let_def c_cut_endpoint_dedicated c_reaches_def)

lemma c_leave_server_frames [simp]:
  "mon_valid (c_leave_server m pd srv s) m = mon_valid s m"
  "pd_cnt (c_leave_server m pd srv s) m = pd_cnt s m"
  "taint_C (heap_agentic_pd_C (c_leave_server m pd srv s) p) = taint_C (heap_agentic_pd_C s p)"
  "slots_C (heap_agentic_pd_C (c_leave_server m pd srv s) p) = slots_C (heap_agentic_pd_C s p)"
  "suspensions_C (heap_agentic_pd_C (c_leave_server m pd srv s) p) = suspensions_C (heap_agentic_pd_C s p)"
  "failed_C (heap_agentic_pd_C (c_leave_server m pd srv s) p) = failed_C (heap_agentic_pd_C s p)"
  "heap_agentic_object_C (c_leave_server m pd srv s) = heap_agentic_object_C s"
  "object_C (heap_agentic_cap_C (c_leave_server m pd srv s) c) = object_C (heap_agentic_cap_C s c)"
  "plat_ok (phantom_machine_state_'' (c_leave_server m pd srv s)) = plat_ok (phantom_machine_state_'' s)"
  by (simp_all add: c_leave_server_def Let_def)

section \<open>The C functions that cut a domain off\<close>

text \<open>Every slot in use names an object that exists, which @{const base_state_rel} gives.\<close>

definition caps_in_bounds :: "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> bool" where
  "caps_in_bounds s m pd \<longleftrightarrow> slots_C (get_c_pd s m pd) \<le> 64 \<and>
    (\<forall>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<longrightarrow> object_C (get_c_cap s m pd sl) < 32)"

lemma caps_in_boundsD:
  assumes "caps_in_bounds s m pd"
  shows "slots_C (get_c_pd s m pd) \<le> 64"
    and "1 \<le> sl \<Longrightarrow> sl \<le> slots_C (get_c_pd s m pd) \<Longrightarrow> object_C (get_c_cap s m pd sl) < 32"
  using assms unfolding caps_in_bounds_def by simp_all

lemma base_state_rel_caps_in_bounds:
  assumes "base_state_rel cfg m s st" "pd < pd_cnt s m"
  shows "caps_in_bounds s m pd"
  unfolding caps_in_bounds_def
  using base_state_rel_pdD(1)[OF assms] base_state_rel_capD(1)[OF assms] base_state_rel_parts(7)[OF assms(1)]
  by (auto intro: order.strict_trans2)

lemma reaches'_spec:
  assumes mv: "mon_valid s m" and pd: "pd < 16" and sl: "sl < 65"
    and ob: "object_C (get_c_cap s m pd sl) < 32"
  shows "reaches' m (cap_ptr m pd sl) srv \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> r = (if c_reaches s m pd sl srv then 1 else 0) \<rbrace>"
  unfolding reaches'_def c_reaches_def
  supply is_memory'_spec[OF mv ob, runs_to_vcg]
  apply runs_to_vcg
  by ((rule mon_validD(3)[OF mv pd sl] ob mon_validD(1)[OF mv] mon_validD(4)[OF mv ob]) |
      (simp only: array_ptr_index_obj_ptr[OF ob], runs_to_vcg) |
      (auto simp: Let_def mask_consts_eq mon_validD(4)[OF mv ob]; fail))+

lemma cut_endpoint'_ok:
  assumes mv: "mon_valid s m" and pd: "pd < 16" and sl: "sl < 65"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "cut_endpoint' (cap_ptr m pd sl) pd sl \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = c_cut_endpoint m pd sl s \<rbrace>"
  unfolding cut_endpoint'_def
  supply agentic_plat_cut_off'_ok[OF pok, runs_to_vcg]
  supply clean_up_endpoint'_ok[runs_to_vcg]
  apply runs_to_vcg
  using mon_validD(3)[OF mv pd sl] pok
  by (auto simp: c_cut_endpoint_def Let_def mask_consts_eq)

lemma c_cut_endpoints_step:
  fixes sl n :: "32 word"
  assumes "1 \<le> sl" "sl \<le> n" "n \<le> 64"
  shows "c_cut_endpoints m pd srv (unat (sl + 1) - 1) s =
    (let t = c_cut_endpoints m pd srv (unat sl - 1) s in
     if c_reaches t m pd sl srv then c_cut_endpoint m pd sl t else t)"
proof -
  have "sl \<le> 64" using assms(2,3) by (rule order_trans)
  then have "unat (sl + 1) - 1 = Suc (unat sl - 1)"
    using assms(1) unat_Suc_32[of sl] by (simp add: word_le_nat_alt)
  moreover have "(of_nat (Suc (unat sl - 1)) :: 32 word) = sl"
    using assms(1) by (simp add: word_le_nat_alt)
  ultimately show ?thesis by (simp only: c_cut_endpoints.simps Let_def)
qed

lemma cut_endpoints'_ok:
  assumes mv: "mon_valid s m" and pd: "pd < 16" and caps: "caps_in_bounds s m pd"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "cut_endpoints' m pd srv \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = c_cut_endpoints m pd srv (unat (slots_C (get_c_pd s m pd))) s \<rbrace>"
proof -
  let ?n = "slots_C (get_c_pd s m pd)"
  let ?t = "\<lambda>sl. c_cut_endpoints m pd srv (unat sl - Suc 0) s"
  let ?I = "\<lambda>(ok, sl) t. ok = (1 :: 8 word) \<and> 1 \<le> sl \<and> sl \<le> ?n + 1 \<and> t = ?t sl"
  note sl_b = caps_in_boundsD(1)[OF caps] and obj_b = caps_in_boundsD(2)[OF caps]
  have done_eq: "unat sl - Suc 0 = unat ?n" if "\<not> sl \<le> ?n" "sl \<le> ?n + 1" for sl
    using that unat_Suc_32[OF sl_b] by (simp add: word_le_nat_alt)
  show ?thesis
    unfolding cut_endpoints'_def
    apply runs_to_vcg
    subgoal using pd by simp
    subgoal using mon_validD(1)[OF mv] by simp
    subgoal using mon_validD(2)[OF mv pd] by simp
    apply (rule runs_to_whileLoop_res[where
        R="measure (\<lambda>((_, sl), _). Suc (unat ?n) - unat sl)" and I="?I"])
    subgoal for a t
      apply (cases a)
      subgoal for ok sl
        apply clarsimp
        subgoal premises p
        proof -
          have le: "sl \<le> ?n" and ge: "1 \<le> sl" using p by simp_all
          have sl65: "sl < 65" using loop_step(1)[OF le sl_b] by simp
          have mvt: "mon_valid (?t sl) m" and pokt: "plat_ok (phantom_machine_state_'' (?t sl))"
            using mv pok by simp_all
          have obt: "object_C (get_c_cap (?t sl) m pd sl) < 32" using obj_b[OF ge le] by simp
          note step = c_cut_endpoints_step[OF ge le sl_b, of m pd srv s, unfolded One_nat_def]
          note bounds = sl65 loop_step(2,3,5)[OF le sl_b]
          note hit = reaches'_spec[OF mvt pd sl65 obt]
          show ?thesis
          proof (cases "c_reaches (?t sl) m pd sl srv")
            case True
            show ?thesis
              unfolding field_lvalue_caps_nest[OF pd sl65]
              supply hit[unfolded if_P[OF True], runs_to_vcg]
              supply cut_endpoint'_ok[OF mvt pd sl65 pokt, runs_to_vcg]
              apply runs_to_vcg
              by (rule bounds | simp only: step Let_def True if_True simp_thms)+
          next
            case False
            have same: "?t sl = ?t (sl + 1)" by (simp add: step False)
            show ?thesis
              unfolding field_lvalue_caps_nest[OF pd sl65]
              supply hit[unfolded if_not_P[OF False], runs_to_vcg]
              apply runs_to_vcg
              by (rule bounds | rule same | erule notE[OF False])+
          qed
        qed
        done
      done
    subgoal for a t by (cases a) (auto simp: done_eq)
    subgoal by (rule wf_measure)
    subgoal using loop_start[OF sl_b] by simp
    done
qed

lemma reaches_server'_spec:
  assumes mv: "mon_valid s m" and pd: "pd < 16" and caps: "caps_in_bounds s m pd"
  shows "reaches_server' m pd srv \<bullet> s
    \<lbrace> \<lambda>Res r s'. s' = s \<and> (r \<noteq> 0 \<longleftrightarrow> c_reaches_server s m pd srv) \<rbrace>"
proof -
  let ?n = "slots_C (get_c_pd s m pd)"
  let ?hit = "\<lambda>sl. c_reaches s m pd sl srv"
  let ?I = "\<lambda>rv t. t = s \<and> (case rv of
      Result sl \<Rightarrow> 1 \<le> sl \<and> sl \<le> ?n + 1 \<and> (\<forall>k. 1 \<le> k \<and> k < sl \<longrightarrow> \<not> ?hit k)
    | Exn v \<Rightarrow> v = (1 :: 8 word) \<and> (\<exists>k. 1 \<le> k \<and> k \<le> ?n \<and> ?hit k))"
  note sl_b = caps_in_boundsD(1)[OF caps] and obj_b = caps_in_boundsD(2)[OF caps]
  note n = pds_C_heap_monitor_eq[OF pd]
  show ?thesis
    unfolding reaches_server'_def c_reaches_server_def
    apply runs_to_vcg
    subgoal using pd by simp
    subgoal using mon_validD(1)[OF mv] by simp
    apply (rule runs_to_whileLoop_exn'[where
        R="measure (\<lambda>(sl, _). Suc (unat ?n) - unat sl)" and I="?I"])
    subgoal for a t
      apply (clarsimp simp: n)
      subgoal premises p
      proof -
        have le: "a \<le> ?n" and ge: "1 \<le> a" using p by simp_all
        have a65: "a < 65" using loop_step(1)[OF le sl_b] by simp
        have miss: "\<not> ?hit k" if "1 \<le> k" "k < a" for k using p that by blast
        note bounds = a65 loop_step(2,3,5)[OF le sl_b]
        note hit = reaches'_spec[OF mv pd a65 obj_b[OF ge le], of srv]
        show ?thesis
        proof (cases "?hit a")
          case True
          show ?thesis
            supply hit[unfolded if_P[OF True], runs_to_vcg]
            apply runs_to_vcg
            by (rule bounds | (rule exI[of _ a], simp only: le ge True simp_thms))+
        next
          case False
          have miss': "\<not> ?hit k" if "1 \<le> k" "k < a + 1" for k
            using that miss False unfolding loop_step(4)[OF le sl_b] by blast
          show ?thesis
            supply hit[unfolded if_not_P[OF False], runs_to_vcg]
            apply runs_to_vcg
            by (rule bounds | rule miss', assumption, assumption)+
        qed
      qed
      done
    subgoal for a t by (clarsimp simp: n)
    subgoal for a t by auto
    subgoal by (rule wf_measure)
    subgoal using loop_start[OF sl_b] by (auto dest: order.strict_trans1)
    done
qed

text \<open>
  Suspending and resuming a domain in any state. @{thm [source] suspend'_ok} and
  @{thm [source] resume'_ok} cover only a domain that has not failed.
\<close>

lemma suspend'_any:
  assumes mv: "mon_valid s m" and pd: "pd < 16" and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "suspend' m pd \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and>
        s' = dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (suspensions_C_update (\<lambda>a. a + 1)))
          (if suspensions_C (get_c_pd s m pd) = 0 \<and> failed_C (get_c_pd s m pd) = 0
           then s\<lparr>phantom_machine_state_'' := plat_do_suspend pd (phantom_machine_state_'' s)\<rparr> else s) \<rbrace>"
  unfolding suspend'_def
  supply agentic_plat_suspend'_ok[OF pok, runs_to_vcg]
  apply runs_to_vcg
  by (rule pd pok mon_validD(1)[OF mv] mon_validD(2)[OF mv pd] | blast)+

lemma resume'_any:
  assumes mv: "mon_valid s m" and pd: "pd < 16" and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "resume' m pd 1 \<bullet> s
    \<lbrace> \<lambda>Res r s'. (r \<noteq> 0 \<longleftrightarrow> failed_C (get_c_pd s m pd) = 0) \<and>
        s' = dedicated_heap_agentic_pd_C_update (upd_fun (pd_ptr m pd) (suspensions_C_update (\<lambda>a. a - 1)))
          (if suspensions_C (get_c_pd s m pd) = 1 \<and> failed_C (get_c_pd s m pd) = 0
           then s\<lparr>phantom_machine_state_'' := plat_do_resume pd (phantom_machine_state_'' s)\<rparr> else s) \<rbrace>"
  unfolding resume'_def
  supply agentic_plat_resume'_ok[runs_to_vcg]
  apply runs_to_vcg
  by (rule pd pok mon_validD(1)[OF mv] mon_validD(2)[OF mv pd] | blast | simp, rule pok | simp only: phantom_dedicated_pd_commute)+

lemma suspension_undone:
  "dedicated_heap_agentic_pd_C_update (upd_fun p (suspensions_C_update (\<lambda>a. a - 1)))
     (dedicated_heap_agentic_pd_C_update (upd_fun p (suspensions_C_update (\<lambda>a. a + 1))) s) = s"
proof -
  let ?down = "suspensions_C_update (\<lambda>a. a - 1)" and ?up = "suspensions_C_update (\<lambda>a. a + 1)"
  have "?down (?up d) = d" for d by (cases d) simp
  then have "upd_fun p ?down (upd_fun p ?up h) = h" for h by (simp only: upd_fun_def fun_upd_same fun_upd_upd fun_upd_triv)
  then show ?thesis by (cases s) (simp only: lifted_globals.simps comp_apply)
qed

lemma caps_in_bounds_updates [simp]:
  "caps_in_bounds (phantom_machine_state_''_update k s) m pd = caps_in_bounds s m pd"
  "caps_in_bounds (heap_agentic_object_C_update g s) m pd = caps_in_bounds s m pd"
  "caps_in_bounds (dedicated_heap_agentic_pd_C_update (upd_fun p (suspensions_C_update f)) s) m pd =
     caps_in_bounds s m pd"
  by (simp_all add: caps_in_bounds_def)

text \<open>
  With every platform call succeeding, a domain that had already failed is cut off too, and that
  is not reported as a new failure.
\<close>

lemma phantom_after_pd_update:
  "phantom_machine_state_'' (dedicated_heap_agentic_pd_C_update f s) = phantom_machine_state_'' s"
  by simp

lemma leave_server'_ok:
  assumes mv: "mon_valid s m" and pd: "pd < 16" and caps: "caps_in_bounds s m pd"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "leave_server' m pd srv \<bullet> s \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = c_leave_server m pd srv s \<rbrace>"
  unfolding leave_server'_def
  supply reaches_server'_spec[OF mv pd caps, runs_to_vcg] suspend'_any[OF mv pd pok, runs_to_vcg]
  supply cut_endpoints'_ok[runs_to_vcg] resume'_any[runs_to_vcg]
  apply runs_to_vcg
  apply (rule mv pd caps pok mon_validD(1)[OF mv] | (simp add: c_leave_server_def; fail))+
  by (rule mv pd caps pok | blast | (simp only: pds_C_heap_monitor_eq[OF pd], blast) |
      (auto simp only: c_leave_server_def Let_def c_cut_endpoints_dedicated phantom_dedicated_pd_commute
         phantom_after_pd_update suspension_undone simp_thms if_True if_False; fail))+

section \<open>Clean-up after a domain loses rights\<close>

definition c_clear_mapping ::
  "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_clear_mapping m pd ob s =
    heap_agentic_object_C_update
      (\<lambda>h. h(obj_ptr m ob :=
        mapped_C_update (\<lambda>a. Arrays.update a (unat pd) 0) (h (obj_ptr m ob))))
      (s\<lparr>phantom_machine_state_'' := plat_do_unmap pd ob (phantom_machine_state_'' s)\<rparr>)"

text \<open>A domain that loses a buffer is also cut off from the buffer's server.\<close>

definition c_unmap ::
  "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_unmap m pd ob s =
    c_leave_server m pd (server_C (get_c_obj s m ob)) (c_clear_mapping m pd ob s)"

lemma c_clear_mapping_frames [simp]:
  "mon_valid (c_clear_mapping m pd ob s) m = mon_valid s m"
  "pd_cnt (c_clear_mapping m pd ob s) m = pd_cnt s m"
  "taint_C (heap_agentic_pd_C (c_clear_mapping m pd ob s) p) = taint_C (heap_agentic_pd_C s p)"
  "slots_C (heap_agentic_pd_C (c_clear_mapping m pd ob s) p) = slots_C (heap_agentic_pd_C s p)"
  "suspensions_C (heap_agentic_pd_C (c_clear_mapping m pd ob s) p) = suspensions_C (heap_agentic_pd_C s p)"
  "failed_C (heap_agentic_pd_C (c_clear_mapping m pd ob s) p) = failed_C (heap_agentic_pd_C s p)"
  "heap_agentic_cap_C (c_clear_mapping m pd ob s) = heap_agentic_cap_C s"
  "server_C (get_c_obj (c_clear_mapping m pd ob s) m ob) = server_C (get_c_obj s m ob)"
  "label_C (get_c_obj (c_clear_mapping m pd ob s) m ob) = label_C (get_c_obj s m ob)"
  "caps_in_bounds (c_clear_mapping m pd ob s) m q = caps_in_bounds s m q"
  "plat_ok (phantom_machine_state_'' (c_clear_mapping m pd ob s)) = plat_ok (phantom_machine_state_'' s)"
  by (simp_all add: c_clear_mapping_def)

lemma unmap'_ok:
  assumes mv: "mon_valid s m" and pd: "pd < 16" and ob: "ob < 32" and caps: "caps_in_bounds s m pd"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "unmap' m pd ob \<bullet> s \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = c_unmap m pd ob s \<rbrace>"
proof -
  let ?mapped = "heap_agentic_monitor_C_map m
      (\<lambda>_. objects_C_update (fupdate (unat ob) (mapped_C_update (\<lambda>a. Arrays.update a (unat pd) 0)))
        (heap_agentic_monitor_C s m)) s"
  have mapping: "?mapped\<lparr>phantom_machine_state_'' := plat_do_unmap pd ob (phantom_machine_state_'' s)\<rparr> =
      c_clear_mapping m pd ob s"
    by (simp only: c_clear_mapping_def monitor_map_one_object[OF ob] phantom_object_commute)
  have srv: "server_C (objects_C (heap_agentic_monitor_C ?mapped m).[unat ob]) = server_C (get_c_obj s m ob)"
    by (simp only: monitor_map_one_object[OF ob] objects_C_heap_monitor_eq[OF ob]) simp
  have mv': "mon_valid (c_clear_mapping m pd ob s) m"
    and caps': "caps_in_bounds (c_clear_mapping m pd ob s) m pd"
    and pok': "plat_ok (phantom_machine_state_'' (c_clear_mapping m pd ob s))"
    using mv caps pok by simp_all
  show ?thesis
    unfolding unmap'_def c_unmap_def
    supply agentic_plat_unmap'_ok[OF pok, runs_to_vcg]
    apply runs_to_vcg
       apply (rule pd ob mon_validD(1)[OF mv])+
    apply (simp only: mapping srv)
    apply (rule leave_server'_ok[OF mv' pd caps' pok'])
    done
qed

lemma c_unmap_frames [simp]:
  "mon_valid (c_unmap m pd ob s) m = mon_valid s m"
  "pd_cnt (c_unmap m pd ob s) m = pd_cnt s m"
  "taint_C (get_c_pd (c_unmap m pd ob s) m q) = taint_C (get_c_pd s m q)"
  "slots_C (get_c_pd (c_unmap m pd ob s) m q) = slots_C (get_c_pd s m q)"
  "suspensions_C (get_c_pd (c_unmap m pd ob s) m q) = suspensions_C (get_c_pd s m q)"
  "failed_C (get_c_pd (c_unmap m pd ob s) m q) = failed_C (get_c_pd s m q)"
  "server_C (get_c_obj (c_unmap m pd ob s) m ob) = server_C (get_c_obj s m ob)"
  "label_C (get_c_obj (c_unmap m pd ob s) m ob) = label_C (get_c_obj s m ob)"
  "plat_ok (phantom_machine_state_'' (c_unmap m pd ob s)) = plat_ok (phantom_machine_state_'' s)"
  by (simp_all add: c_unmap_def)

definition c_drop_mapping ::
  "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_drop_mapping m pd ob kept s =
    (if mapped_C (get_c_obj s m ob).[unat pd] = 0 then s
     else if kept = 0 then c_unmap m pd ob s
     else s\<lparr>phantom_machine_state_'' := plat_do_map pd ob kept (phantom_machine_state_'' s)\<rparr>)"

definition c_clean_up_buffer ::
  "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_clean_up_buffer m pd ob kept s =
    (let s1 = c_drop_mapping m pd ob kept s; obc = get_c_obj s m ob in
     if pd \<noteq> server_C obc \<and>
        \<not> (\<exists>q < pd_cnt s m. mapped_C (get_c_obj s1 m ob).[unat q] \<noteq> 0 \<and> q \<noteq> server_C obc) \<and>
        taint_C (get_c_pd s m pd) AND NOT (label_C obc) = 0
     then s1\<lparr>phantom_machine_state_'' := plat_do_wipe ob (phantom_machine_state_'' s1)\<rparr>
     else s1)"

lemma c_drop_mapping_frames [simp]:
  "mon_valid (c_drop_mapping m pd ob kept s) m = mon_valid s m"
  "pd_cnt (c_drop_mapping m pd ob kept s) m = pd_cnt s m"
  "taint_C (get_c_pd (c_drop_mapping m pd ob kept s) m q) = taint_C (get_c_pd s m q)"
  "server_C (get_c_obj (c_drop_mapping m pd ob kept s) m ob) = server_C (get_c_obj s m ob)"
  "label_C (get_c_obj (c_drop_mapping m pd ob kept s) m ob) = label_C (get_c_obj s m ob)"
  "plat_ok (phantom_machine_state_'' (c_drop_mapping m pd ob kept s)) = plat_ok (phantom_machine_state_'' s)"
  by (simp_all add: c_drop_mapping_def)

text \<open>
  What @{const memory_rights'} reports: valid rights, which are 0 exactly if the domain has no
  live grant to the object that lets it read or write.
\<close>

definition kept_rights ::
  "lifted_globals \<Rightarrow> agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> bool" where
  "kept_rights s m pd ob kept \<longleftrightarrow> valid_rights_word kept \<and>
    (kept \<noteq> 0 \<longleftrightarrow> (\<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<and>
      live_C (get_c_cap s m pd sl) \<noteq> 0 \<and>
      object_C (get_c_cap s m pd sl) = ob \<and>
      rights_C (get_c_cap s m pd sl) AND MASK_RW \<noteq> 0))"

lemma phantom_simps:
  "mon_valid (s\<lparr>phantom_machine_state_'' := ps\<rparr>) m = mon_valid s m"
  "pd_cnt (s\<lparr>phantom_machine_state_'' := ps\<rparr>) m = pd_cnt s m"
  "phantom_machine_state_'' (s\<lparr>phantom_machine_state_'' := ps\<rparr>) = ps"
  by simp_all

lemma heap_object_phantom:
  "heap_agentic_object_C (s\<lparr>phantom_machine_state_'' := ps\<rparr>) = heap_agentic_object_C s"
  by simp

lemma clean_up_buffer'_ok:
  assumes mv: "mon_valid s m" and pd: "pd < 16" and ob: "ob < 32"
    and caps: "caps_in_bounds s m pd" and pc_b: "pd_cnt s m \<le> 16"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "clean_up_buffer' m pd ob \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and> (\<exists>kept. kept_rights s m pd ob kept \<and>
        s' = c_clean_up_buffer m pd ob kept s) \<rbrace>"
proof -
  let ?hit = "\<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd s m pd) \<and>
      live_C (get_c_cap s m pd sl) \<noteq> 0 \<and> object_C (get_c_cap s m pd sl) = ob \<and>
      rights_C (get_c_cap s m pd sl) AND MASK_RW \<noteq> 0"
  define hit where "hit = ?hit"
  have rights: "memory_rights' m pd ob \<bullet> s
      \<lbrace> \<lambda>Res r s'. s' = s \<and> valid_rights_word r \<and> (r \<noteq> 0 \<longleftrightarrow> hit) \<rbrace>"
    unfolding hit_def by (rule memory_rights'_spec[OF mv pd caps_in_boundsD(1)[OF caps]])
  show ?thesis
    unfolding clean_up_buffer'_def kept_rights_def hit_def[symmetric] conj_assoc
    supply pds_C_heap_monitor_eq[OF pd, simp]
    apply runs_to_vcg
      apply (rule ob)
     apply (rule mon_validD(1)[OF mv])
    apply (rule runs_to_weaken[OF rights])
    apply (split exception_or_result_splits)
    apply (intro conjI allI impI)
     apply simp
    subgoal premises p for r t kept
    proof -
      have t: "t = s" and v: "valid_rights_word kept" and h: "(kept \<noteq> 0) = hit"
        using p by simp_all
      have goal: "\<exists>k. valid_rights_word k \<and> (k \<noteq> 0) = hit \<and> x = c_clean_up_buffer m q ob k s"
        if "pd = q" "x = c_clean_up_buffer m q ob kept s" for q x
        using that v h by blast
      show ?thesis
        unfolding t
        supply has_client'_spec[runs_to_vcg] agentic_plat_wipe'_ok[runs_to_vcg]
        supply unmap'_ok[OF mv pd ob caps pok, runs_to_vcg] agentic_plat_map'_ok[OF pok, runs_to_vcg]
        apply runs_to_vcg
        apply ((rule pd ob mv pc_b pok mon_validD(1)[OF mv] mon_validD(4)[OF mv ob] |
          (simp only: c_unmap_frames phantom_simps, rule mv pc_b pok) |
          (rule goal, (rule refl | assumption), simp only: c_clean_up_buffer_def c_drop_mapping_def Let_def c_unmap_frames
             phantom_simps heap_object_phantom, auto)))+
        done
    qed
    done
qed

lemma clean_up'_ok:
  assumes mv: "mon_valid s m" and pd: "pd < 16" and ob: "ob < 32"
    and caps: "caps_in_bounds s m pd" and pc_b: "pd_cnt s m \<le> 16"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "clean_up' m pd ob badge removed kept \<bullet> s
    \<lbrace> \<lambda>Res r s'. r = 1 \<and>
        (if to_kind (kind_C (get_c_obj s m ob)) \<notin> {Buffer, Store}
         then s' = c_clean_up_endpoint ob badge removed kept s
         else if to_kind (kind_C (get_c_obj s m ob)) = Buffer \<and> removed AND MASK_RW \<noteq> 0
         then \<exists>k. kept_rights s m pd ob k \<and> s' = c_clean_up_buffer m pd ob k s
         else s' = s) \<rbrace>"
proof -
  have buffer: "kind_C (get_c_obj s m ob) = AGENTIC_KIND_BUFFER \<longleftrightarrow>
      to_kind (kind_C (get_c_obj s m ob)) = Buffer"
    by (simp add: to_kind_def)
  show ?thesis
    unfolding clean_up'_def
    supply is_memory'_spec[OF mv ob, runs_to_vcg] clean_up_endpoint'_ok[OF pok, runs_to_vcg]
    supply clean_up_buffer'_ok[OF mv pd ob caps pc_b pok, runs_to_vcg]
    apply runs_to_vcg
    by (rule ob mon_validD(1)[OF mv] mon_validD(4)[OF mv ob] |
        blast | (simp only: buffer mask_consts_eq obj_kind.distinct simp_thms; blast?))+
qed

end
