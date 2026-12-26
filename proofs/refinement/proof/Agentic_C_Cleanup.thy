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

section \<open>Clean-up after a domain loses rights\<close>

definition c_unmap ::
  "agentic_monitor_C ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "c_unmap m pd ob s =
    heap_agentic_object_C_update
      (\<lambda>h. h(obj_ptr m ob :=
        mapped_C_update (\<lambda>a. Arrays.update a (unat pd) 0) (h (obj_ptr m ob))))
      (s\<lparr>phantom_machine_state_'' := plat_do_unmap pd ob (phantom_machine_state_'' s)\<rparr>)"

lemma unmap'_ok:
  assumes mv: "mon_valid s m" and pd: "pd < 16" and ob: "ob < 32"
    and pok: "plat_ok (phantom_machine_state_'' s)"
  shows "unmap' m pd ob \<bullet> s \<lbrace> \<lambda>Res r s'. r = 1 \<and> s' = c_unmap m pd ob s \<rbrace>"
  unfolding unmap'_def c_unmap_def
  supply agentic_plat_unmap'_ok[OF pok, runs_to_vcg]
  apply runs_to_vcg
     apply (rule pd ob mon_validD(1)[OF mv])+
  apply (simp only: heap_monitor_phantom monitor_map_one_object[OF ob] phantom_object_commute)
  done

lemma c_unmap_frames [simp]:
  "mon_valid (c_unmap m pd ob s) m = mon_valid s m"
  "pd_cnt (c_unmap m pd ob s) m = pd_cnt s m"
  "taint_C (get_c_pd (c_unmap m pd ob s) m q) = taint_C (get_c_pd s m q)"
  "slots_C (get_c_pd (c_unmap m pd ob s) m q) = slots_C (get_c_pd s m q)"
  "suspensions_C (get_c_pd (c_unmap m pd ob s) m q) = suspensions_C (get_c_pd s m q)"
  "failed_C (get_c_pd (c_unmap m pd ob s) m q) = failed_C (get_c_pd s m q)"
  "get_c_cap (c_unmap m pd ob s) m q sl = get_c_cap s m q sl"
  "server_C (get_c_obj (c_unmap m pd ob s) m ob) = server_C (get_c_obj s m ob)"
  "label_C (get_c_obj (c_unmap m pd ob s) m ob) = label_C (get_c_obj s m ob)"
  "plat_ok (phantom_machine_state_'' (c_unmap m pd ob s)) = plat_ok (phantom_machine_state_'' s)"
  by (simp_all add: c_unmap_def)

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
    and sl_b: "slots_C (get_c_pd s m pd) \<le> 64" and pc_b: "pd_cnt s m \<le> 16"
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
    unfolding hit_def by (rule memory_rights'_spec[OF mv pd sl_b])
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
        supply unmap'_ok[OF mv pd ob pok, runs_to_vcg] agentic_plat_map'_ok[OF pok, runs_to_vcg]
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
    and sl_b: "slots_C (get_c_pd s m pd) \<le> 64" and pc_b: "pd_cnt s m \<le> 16"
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
    supply clean_up_buffer'_ok[OF mv pd ob sl_b pc_b pok, runs_to_vcg]
    apply runs_to_vcg
    by (rule ob mon_validD(1)[OF mv] mon_validD(4)[OF mv ob] |
        blast | (simp only: buffer mask_consts_eq obj_kind.distinct simp_thms; blast?))+
qed

end
