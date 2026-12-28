(*
 * Which parts of the C state an update leaves alone.
 *)

theory Agentic_C_Frames
  imports Agentic_C_Relation
begin

section \<open>Updates to scalar fields\<close>

lemma monitor_scalar_frames [simp]:
  "pd_count_C (heap_agentic_monitor_C (heap_agentic_cap_C_update f s) m) = pd_cnt s m"
  "object_count_C (heap_agentic_monitor_C (heap_agentic_cap_C_update f s) m) = obj_cnt s m"
  "pd_count_C (heap_agentic_monitor_C (heap_agentic_object_C_update g s) m) = pd_cnt s m"
  "object_count_C (heap_agentic_monitor_C (heap_agentic_object_C_update g s) m) = obj_cnt s m"
  "pd_count_C (heap_agentic_monitor_C (dedicated_heap_agentic_pd_C_update h s) m) = pd_cnt s m"
  "object_count_C (heap_agentic_monitor_C (dedicated_heap_agentic_pd_C_update h s) m) = obj_cnt s m"
  "pd_count_C (heap_agentic_monitor_C (phantom_machine_state_''_update k s) m) = pd_cnt s m"
  "object_count_C (heap_agentic_monitor_C (phantom_machine_state_''_update k s) m) = obj_cnt s m"
  by (simp_all add: heap_agentic_monitor_C_def)

lemma pd_scalar_frames [simp]:
  "taint_C (heap_agentic_pd_C (heap_agentic_cap_C_update f s) p) = taint_C (heap_agentic_pd_C s p)"
  "slots_C (heap_agentic_pd_C (heap_agentic_cap_C_update f s) p) = slots_C (heap_agentic_pd_C s p)"
  "suspensions_C (heap_agentic_pd_C (heap_agentic_cap_C_update f s) p) = suspensions_C (heap_agentic_pd_C s p)"
  "failed_C (heap_agentic_pd_C (heap_agentic_cap_C_update f s) p) = failed_C (heap_agentic_pd_C s p)"
  "taint_C (heap_agentic_pd_C (heap_agentic_object_C_update g s) p) = taint_C (heap_agentic_pd_C s p)"
  "slots_C (heap_agentic_pd_C (heap_agentic_object_C_update g s) p) = slots_C (heap_agentic_pd_C s p)"
  "suspensions_C (heap_agentic_pd_C (heap_agentic_object_C_update g s) p) = suspensions_C (heap_agentic_pd_C s p)"
  "failed_C (heap_agentic_pd_C (heap_agentic_object_C_update g s) p) = failed_C (heap_agentic_pd_C s p)"
  "taint_C (heap_agentic_pd_C (phantom_machine_state_''_update k s) p) = taint_C (heap_agentic_pd_C s p)"
  "slots_C (heap_agentic_pd_C (phantom_machine_state_''_update k s) p) = slots_C (heap_agentic_pd_C s p)"
  "suspensions_C (heap_agentic_pd_C (phantom_machine_state_''_update k s) p) = suspensions_C (heap_agentic_pd_C s p)"
  "failed_C (heap_agentic_pd_C (phantom_machine_state_''_update k s) p) = failed_C (heap_agentic_pd_C s p)"
  by (simp_all add: heap_agentic_pd_C_def)

lemma typ_uinfo_mon_ne_pd [simp]:
  "typ_uinfo_t TYPE(agentic_monitor_C) \<noteq> typ_uinfo_t TYPE(agentic_pd_C)"
  "typ_uinfo_t TYPE(agentic_pd_C) \<noteq> typ_uinfo_t TYPE(agentic_monitor_C)"
proof -
  have "size_td (typ_uinfo_t TYPE(agentic_monitor_C)) \<noteq> size_td (typ_uinfo_t TYPE(agentic_pd_C))"
    by (simp add: typ_uinfo_t_def export_uinfo_size agentic_monitor_C_size_of agentic_pd_C_size_of)
  then show "typ_uinfo_t TYPE(agentic_monitor_C) \<noteq> typ_uinfo_t TYPE(agentic_pd_C)"
    and "typ_uinfo_t TYPE(agentic_pd_C) \<noteq> typ_uinfo_t TYPE(agentic_monitor_C)"
    by auto
qed

lemma merge_addr_agentic_pd_C [simp]:
  "merge_addressable_fields (old :: agentic_pd_C) new = caps_C_update (\<lambda>_. caps_C old) new"
proof -
  have fg: "fg_cons caps_C (\<lambda>x. caps_C_update (\<lambda>_. x))"
    by (simp add: fg_cons_def)
  show ?thesis
    unfolding core.addressable_fields_def
    by (simp add: \<T>_def typ_uinfo_t_def[symmetric]
        field_ti_def fl_Some_simps(11) merge_ti_list_def fg comp_def)
qed

lemma merge_addr_agentic_monitor_C [simp]:
  "merge_addressable_fields (old :: agentic_monitor_C) new =
     objects_C_update (\<lambda>_. objects_C old) (pds_C_update (\<lambda>_. pds_C old) new)"
proof -
  have fg_p: "fg_cons pds_C (\<lambda>x. pds_C_update (\<lambda>_. x))"
    by (simp add: fg_cons_def)
  have fg_o: "fg_cons objects_C (\<lambda>x. objects_C_update (\<lambda>_. x))"
    by (simp add: fg_cons_def)
  show ?thesis
    unfolding core.addressable_fields_def
    by (simp add: \<T>_def typ_uinfo_t_def[symmetric]
        field_ti_def fl_Some_simps(5,6) merge_ti_list_def fg_p fg_o comp_def)
qed

lemma keep_caps_C: "caps_C y = caps_C x \<Longrightarrow> caps_C_update (\<lambda>_. caps_C x) y = y"
  by (cases x; cases y) simp

lemma keep_monitor_arrays:
  "pds_C y = pds_C x \<Longrightarrow> objects_C y = objects_C x \<Longrightarrow>
   objects_C_update (\<lambda>_. objects_C x) (pds_C_update (\<lambda>_. pds_C x) y) = y"
  by (cases x; cases y) simp

lemma dedicated_pd_upd_cong:
  assumes "f (dedicated_heap_agentic_pd_C s p) = g (dedicated_heap_agentic_pd_C s p)"
  shows "dedicated_heap_agentic_pd_C_update (upd_fun p f) s =
         dedicated_heap_agentic_pd_C_update (upd_fun p g) s"
  using assms by (cases s) (simp add: upd_fun_def fun_eq_iff)

lemma dedicated_mon_upd_cong:
  assumes "f (dedicated_heap_agentic_monitor_C s p) = g (dedicated_heap_agentic_monitor_C s p)"
  shows "dedicated_heap_agentic_monitor_C_update (upd_fun p f) s =
         dedicated_heap_agentic_monitor_C_update (upd_fun p g) s"
  using assms by (cases s) (simp add: upd_fun_def fun_eq_iff)

lemma pd_heap_map_taint_eq [simp]:
  "heap_agentic_pd_C_map p (\<lambda>_. taint_C_update f (heap_agentic_pd_C s p)) s =
   dedicated_heap_agentic_pd_C_update (upd_fun p (taint_C_update f)) s"
  by (subst heap_agentic_pd_C_map_scalar, simp)
     (rule dedicated_pd_upd_cong, simp add: heap_agentic_pd_C_def keep_caps_C)

lemma pd_heap_map_slots_eq [simp]:
  "heap_agentic_pd_C_map p (\<lambda>_. slots_C_update f (heap_agentic_pd_C s p)) s =
   dedicated_heap_agentic_pd_C_update (upd_fun p (slots_C_update f)) s"
  by (subst heap_agentic_pd_C_map_scalar, simp)
     (rule dedicated_pd_upd_cong, simp add: heap_agentic_pd_C_def keep_caps_C)

lemma pd_heap_map_suspensions_eq [simp]:
  "heap_agentic_pd_C_map p (\<lambda>_. suspensions_C_update f (heap_agentic_pd_C s p)) s =
   dedicated_heap_agentic_pd_C_update (upd_fun p (suspensions_C_update f)) s"
  by (subst heap_agentic_pd_C_map_scalar, simp)
     (rule dedicated_pd_upd_cong, simp add: heap_agentic_pd_C_def keep_caps_C)

lemma pd_heap_map_failed_eq [simp]:
  "heap_agentic_pd_C_map p (\<lambda>_. failed_C_update f (heap_agentic_pd_C s p)) s =
   dedicated_heap_agentic_pd_C_update (upd_fun p (failed_C_update f)) s"
  by (subst heap_agentic_pd_C_map_scalar, simp)
     (rule dedicated_pd_upd_cong, simp add: heap_agentic_pd_C_def keep_caps_C)

lemma monitor_heap_map_pd_count_eq [simp]:
  "heap_agentic_monitor_C_map m (\<lambda>_. pd_count_C_update f (heap_agentic_monitor_C s m)) s =
   dedicated_heap_agentic_monitor_C_update (upd_fun m (pd_count_C_update f)) s"
  by (subst heap_agentic_monitor_C_map_scalar, simp, simp)
     (rule dedicated_mon_upd_cong, simp add: heap_agentic_monitor_C_def keep_monitor_arrays)

lemma monitor_heap_map_object_count_eq [simp]:
  "heap_agentic_monitor_C_map m (\<lambda>_. object_count_C_update f (heap_agentic_monitor_C s m)) s =
   dedicated_heap_agentic_monitor_C_update (upd_fun m (object_count_C_update f)) s"
  by (subst heap_agentic_monitor_C_map_scalar, simp, simp)
     (rule dedicated_mon_upd_cong, simp add: heap_agentic_monitor_C_def keep_monitor_arrays)

lemma dedicated_pd_upd_frames [simp]:
  "heap_agentic_cap_C (dedicated_heap_agentic_pd_C_update f s) = heap_agentic_cap_C s"
  "heap_agentic_object_C (dedicated_heap_agentic_pd_C_update f s) = heap_agentic_object_C s"
  "heap_agentic_cap_C (dedicated_heap_agentic_monitor_C_update g s) = heap_agentic_cap_C s"
  "heap_agentic_object_C (dedicated_heap_agentic_monitor_C_update g s) = heap_agentic_object_C s"
  "dedicated_heap_agentic_pd_C (dedicated_heap_agentic_monitor_C_update g s) = dedicated_heap_agentic_pd_C s"
  by simp_all

lemma dedicated_pd_upd_self [simp]:
  "taint_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p (taint_C_update f1)) s) q) =
     (if q = p then f1 (taint_C (heap_agentic_pd_C s p)) else taint_C (heap_agentic_pd_C s q))"
  "slots_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p (slots_C_update f2)) s) q) =
     (if q = p then f2 (slots_C (heap_agentic_pd_C s p)) else slots_C (heap_agentic_pd_C s q))"
  "suspensions_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p (suspensions_C_update f3)) s) q) =
     (if q = p then f3 (suspensions_C (heap_agentic_pd_C s p)) else suspensions_C (heap_agentic_pd_C s q))"
  "failed_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p (failed_C_update f4)) s) q) =
     (if q = p then f4 (failed_C (heap_agentic_pd_C s p)) else failed_C (heap_agentic_pd_C s q))"
  by (simp_all add: heap_agentic_pd_C_def upd_fun_def)

lemma dedicated_pd_upd_other [simp]:
  "taint_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p (slots_C_update f2)) s) q) =
     taint_C (heap_agentic_pd_C s q)"
  "taint_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p (suspensions_C_update f3)) s) q) =
     taint_C (heap_agentic_pd_C s q)"
  "taint_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p (failed_C_update f4)) s) q) =
     taint_C (heap_agentic_pd_C s q)"
  "slots_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p (taint_C_update f1)) s) q) =
     slots_C (heap_agentic_pd_C s q)"
  "slots_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p (suspensions_C_update f3)) s) q) =
     slots_C (heap_agentic_pd_C s q)"
  "slots_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p (failed_C_update f4)) s) q) =
     slots_C (heap_agentic_pd_C s q)"
  "suspensions_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p (taint_C_update f1)) s) q) =
     suspensions_C (heap_agentic_pd_C s q)"
  "suspensions_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p (slots_C_update f2)) s) q) =
     suspensions_C (heap_agentic_pd_C s q)"
  "suspensions_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p (failed_C_update f4)) s) q) =
     suspensions_C (heap_agentic_pd_C s q)"
  "failed_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p (taint_C_update f1)) s) q) =
     failed_C (heap_agentic_pd_C s q)"
  "failed_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p (slots_C_update f2)) s) q) =
     failed_C (heap_agentic_pd_C s q)"
  "failed_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p (suspensions_C_update f3)) s) q) =
     failed_C (heap_agentic_pd_C s q)"
  by (simp_all add: heap_agentic_pd_C_def upd_fun_def)

lemma dedicated_mon_upd_self [simp]:
  "pd_count_C (heap_agentic_monitor_C (dedicated_heap_agentic_monitor_C_update (upd_fun m (pd_count_C_update f)) s) m) =
     f (pd_cnt s m)"
  "object_count_C (heap_agentic_monitor_C (dedicated_heap_agentic_monitor_C_update (upd_fun m (pd_count_C_update f)) s) m) =
     obj_cnt s m"
  "pd_count_C (heap_agentic_monitor_C (dedicated_heap_agentic_monitor_C_update (upd_fun m (object_count_C_update f)) s) m) =
     pd_cnt s m"
  "object_count_C (heap_agentic_monitor_C (dedicated_heap_agentic_monitor_C_update (upd_fun m (object_count_C_update f)) s) m) =
     f (obj_cnt s m)"
  by (simp_all add: heap_agentic_monitor_C_def upd_fun_def)

lemma phantom_dedicated_pd_commute:
  "phantom_machine_state_''_update k (dedicated_heap_agentic_pd_C_update f s) =
   dedicated_heap_agentic_pd_C_update f (phantom_machine_state_''_update k s)"
  by (cases s) simp

text \<open>
  Reads of a domain's scalar fields after an update. The second set turns reads of the
  dedicated heap, which the first set leaves, back into reads of the domain.
\<close>

lemma pd_scalars_upd:
  "taint_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p f) s) q) =
     (if q = p then taint_C (f (dedicated_heap_agentic_pd_C s p)) else taint_C (heap_agentic_pd_C s q))"
  "slots_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p f) s) q) =
     (if q = p then slots_C (f (dedicated_heap_agentic_pd_C s p)) else slots_C (heap_agentic_pd_C s q))"
  "suspensions_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p f) s) q) =
     (if q = p then suspensions_C (f (dedicated_heap_agentic_pd_C s p))
      else suspensions_C (heap_agentic_pd_C s q))"
  "failed_C (heap_agentic_pd_C (dedicated_heap_agentic_pd_C_update (upd_fun p f) s) q) =
     (if q = p then failed_C (f (dedicated_heap_agentic_pd_C s p)) else failed_C (heap_agentic_pd_C s q))"
  by (simp_all add: heap_agentic_pd_C_def upd_fun_def)

lemma pd_scalars_dedicated:
  "taint_C (dedicated_heap_agentic_pd_C s p) = taint_C (heap_agentic_pd_C s p)"
  "slots_C (dedicated_heap_agentic_pd_C s p) = slots_C (heap_agentic_pd_C s p)"
  "suspensions_C (dedicated_heap_agentic_pd_C s p) = suspensions_C (heap_agentic_pd_C s p)"
  "failed_C (dedicated_heap_agentic_pd_C s p) = failed_C (heap_agentic_pd_C s p)"
  by (simp_all add: heap_agentic_pd_C_def)

lemma suspensions_upd_const:
  assumes "f (suspensions_C (heap_agentic_pd_C s p)) = c"
  shows "dedicated_heap_agentic_pd_C_update (upd_fun p (suspensions_C_update f)) s =
         dedicated_heap_agentic_pd_C_update (upd_fun p (suspensions_C_update (\<lambda>_. c))) s"
proof (rule dedicated_pd_upd_cong)
  show "suspensions_C_update f (dedicated_heap_agentic_pd_C s p) =
        suspensions_C_update (\<lambda>_. c) (dedicated_heap_agentic_pd_C s p)"
    using assms unfolding pd_scalars_dedicated(3)[symmetric]
    by (cases "dedicated_heap_agentic_pd_C s p") simp
qed

end
