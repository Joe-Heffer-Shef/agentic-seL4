(*
 * A C state and a reachable abstract state that satisfy the refinement relations,
 * so that the theorems about them do not hold only for want of such a state.
 *)

theory Agentic_C_Witness
  imports Agentic_C_Taint
begin

text \<open>
  The witness has two domains and three objects. Domain 0 is a client and domain 1 is a server of all
  three objects. The client holds

  \<^item> slot 1: a buffer, with read and write
  \<^item> slot 2: a tool, with write and call
  \<^item> slot 3: a second buffer, with write alone.

  A taint takes write and call from a domain and leaves read. So the client keeps the first buffer
  when a taint is too high for it, and loses the second, which cuts it off from the server's tool.
\<close>

section \<open>A monitor in valid memory\<close>

abbreviation w_mon :: "agentic_monitor_C ptr" where
  "w_mon \<equiv> PTR(agentic_monitor_C) 0x10000"

lemma w_mon_guard: "c_guard w_mon"
  apply (simp add: c_guard_def c_null_guard_def ptr_aligned_def agentic_monitor_C_align_of)
  apply (simp add: intvl_def)
  apply (intro allI impI notI)
  subgoal for k
    using ptr_val_eq_nat_inj[of "65536 + k" 0 0] by simp
  done

lemma w_mon_root: "root_ptr_valid (ptr_force_type w_mon h) w_mon"
  unfolding root_ptr_valid_def valid_root_footprint_def ptr_force_type_def
  using w_mon_guard by (auto simp: Let_def htd_upd_at addr_card typ_slices_def size_of_def[symmetric])

lemma array_element_addressable:
  assumes "i < CARD('n)" "(typ_uinfo_t TYPE('a::mem_type['n::finite]), array_fields CARD('n)) \<in> set \<T>"
  shows "core.addressable_field (typ_uinfo_t TYPE('a['n])) [replicate i CHR ''1''] (typ_uinfo_t TYPE('a))"
proof (rule core.addressable_field_single)
  show "map_of \<T> (typ_uinfo_t TYPE('a['n])) = Some (array_fields CARD('n))"
    using assms(2) core.distinct_\<T> by (rule map_of_is_SomeI[rotated])
  show "[replicate i CHR ''1''] \<in> set (array_fields CARD('n))"
    using assms(1) by (auto simp: array_fields_def)
  show "field_lookup (typ_uinfo_t TYPE('a['n])) [replicate i CHR ''1''] 0 = Some (typ_uinfo_t TYPE('a), i * size_of TYPE('a))"
    using field_lookup_export_uinfo_Some[OF field_lookup_array[OF assms(1), of 0, where 'a = 'a]]
    by (simp add: typ_uinfo_t_def assms(1))
qed

lemma monitor_arrays_addressable:
  "core.addressable_field (typ_uinfo_t TYPE(agentic_monitor_C)) [''pds_C''] (typ_uinfo_t TYPE(agentic_pd_C[16]))"
  "core.addressable_field (typ_uinfo_t TYPE(agentic_monitor_C)) [''objects_C''] (typ_uinfo_t TYPE(agentic_object_C[32]))"
  "core.addressable_field (typ_uinfo_t TYPE(agentic_pd_C)) [''caps_C''] (typ_uinfo_t TYPE(agentic_cap_C[65]))"
  subgoal by (rule core.addressable_field_single, simp add: \<T>_def, simp, simp add: field_lookup_typ_uinfo_t_Some fl_Some_simps)
  subgoal by (rule core.addressable_field_single, simp add: \<T>_def, simp, simp add: field_lookup_typ_uinfo_t_Some fl_Some_simps)
  subgoal by (rule core.addressable_field_single, simp add: \<T>_def, simp, simp add: field_lookup_typ_uinfo_t_Some fl_Some_simps)
  done

lemma monitor_elements_addressable:
  "p < 16 \<Longrightarrow> core.addressable_field (typ_uinfo_t TYPE(agentic_monitor_C)) [''pds_C'', replicate p CHR ''1'']
    (typ_uinfo_t TYPE(agentic_pd_C))"
  "ob < 32 \<Longrightarrow> core.addressable_field
    (typ_uinfo_t TYPE(agentic_monitor_C)) [''objects_C'', replicate ob CHR ''1''] (typ_uinfo_t TYPE(agentic_object_C))"
  "sl < 65 \<Longrightarrow> core.addressable_field (typ_uinfo_t TYPE(agentic_pd_C)) [''caps_C'', replicate sl CHR ''1'']
    (typ_uinfo_t TYPE(agentic_cap_C))"
  by (rule core.addressable_field_append[of _ "[_]" _ "[_]", simplified], rule monitor_arrays_addressable,
    rule array_element_addressable; simp add: \<T>_def)+

lemma w_mon_valid:
  assumes "heap_typing s = ptr_force_type w_mon h"
  shows "mon_valid s w_mon"
proof -
  have m: "IS_VALID(agentic_monitor_C) s w_mon"
    unfolding assms by (rule core.root_ptr_valid_ptr_valid[OF w_mon_root])
  note sub = core.ptr_valid_addressable_field_field_lvalue
  have pd: "IS_VALID(agentic_pd_C) s (pd_ptr w_mon pd)" if "pd < 16" for pd :: "32 word"
    by (rule sub[OF m monitor_elements_addressable(1)]) (use that in unat_arith)
  have "IS_VALID(agentic_cap_C) s (cap_ptr w_mon pd sl)" if "pd < 16" "sl < 65" for pd sl :: "32 word"
    unfolding field_lvalue_caps_nest[OF that, symmetric]
    by (rule sub[OF pd[OF that(1)] monitor_elements_addressable(3)]) (use that in unat_arith)
  moreover have "IS_VALID(agentic_object_C) s (obj_ptr w_mon ob)" if "ob < 32" for ob :: "32 word"
    by (rule sub[OF m monitor_elements_addressable(2)]) (use that in unat_arith)
  ultimately show ?thesis unfolding mon_valid_def using m pd by blast
qed

section \<open>The abstract state\<close>

text \<open>
  The names of the domains, objects and labels are those that @{text w_cfg} below gives them.
\<close>

definition w_object :: "obj_id \<Rightarrow> obj_kind \<Rightarrow> label \<Rightarrow> obj_state" where
  "w_object x k l \<equiv> a_store\<lparr>o_name := x, o_kind := k, o_label := l, o_server := Some ''d1''\<rparr>"

definition w_pd :: "pd_id \<Rightarrow> label \<Rightarrow> nat \<Rightarrow> pd_state" where
  "w_pd p l n \<equiv> \<lparr>p_name = p, p_taint = l, p_running = True, p_slots = n\<rparr>"

definition w_original :: "nat \<Rightarrow> obj_id \<Rightarrow> cap" where
  "w_original n x \<equiv> \<lparr>c_id = n, c_slot = n, c_holder = monitor_pd, c_obj = x, c_rights = UNIV, c_issued = UNIV,
     c_badge = None, c_parent = None\<rparr>"

definition w_cap :: "nat \<Rightarrow> obj_id \<Rightarrow> right set \<Rightarrow> badge option \<Rightarrow> cap" where
  "w_cap n x r b \<equiv> \<lparr>c_id = n + 3, c_slot = n, c_holder = ''d'', c_obj = x, c_rights = r, c_issued = r,
     c_badge = b, c_parent = Some n\<rparr>"

definition w_buffer :: "obj_id \<Rightarrow> pd_id set \<Rightarrow> string \<Rightarrow> obj_state" where
  "w_buffer x ps c \<equiv> (w_object x Buffer {''l''})\<lparr>o_mapped := ps, o_contents := c\<rparr>"

definition w_tool :: "badge set \<Rightarrow> (badge \<times> pd_id \<times> string) list \<Rightarrow>
  (badge \<times> pd_id \<times> string) list \<Rightarrow> obj_state" where
  "w_tool bs q i \<equiv> (w_object ''o1'' Tool {})\<lparr>o_badges := bs, o_queue := q, o_inflight := i\<rparr>"

definition w_monitor :: "pd_state option \<Rightarrow> obj_state \<Rightarrow> obj_state \<Rightarrow>
  obj_state \<Rightarrow> cap option \<Rightarrow> cap option \<Rightarrow> cap option \<Rightarrow> nat \<Rightarrow>
  monitor_state" where
  "w_monitor p b0 t b1 c1 c2 c3 n \<equiv> \<lparr>m_objects = [''o'' \<mapsto> b0, ''o1'' \<mapsto> t, ''o11'' \<mapsto> b1],
     m_pds = (Map.empty(''d'' := p))(monitor_pd \<mapsto> w_pd monitor_pd {} 3, ''d1'' \<mapsto> w_pd ''d1'' {} 0),
     m_caps = ([1 \<mapsto> w_original 1 ''o'', 2 \<mapsto> w_original 2 ''o1'', 3 \<mapsto>
       w_original 3 ''o11''])(4 := c1, 5 := c2, 6 := c3),
     m_originals = [''o'' \<mapsto> 1, ''o1'' \<mapsto> 2, ''o11'' \<mapsto> 3], m_next_id = n\<rparr>"

lemmas w_defs = w_object_def w_pd_def w_original_def w_cap_def w_buffer_def w_tool_def w_monitor_def a_store_def monitor_pd_def

abbreviation "wc1 \<equiv> w_cap 1 ''o'' {Read, Write} None"

abbreviation "wc2 \<equiv> w_cap 2 ''o1'' {Write, Call} (Some 7)"

abbreviation "wc3 \<equiv> w_cap 3 ''o11'' {Write} None"

abbreviation "wb0 \<equiv> w_buffer ''o'' {''d1''} ''''"

abbreviation "wb1 \<equiv> w_buffer ''o11'' {''d1''} ''''"

definition w_state :: monitor_state where
  "w_state \<equiv> w_monitor (Some (w_pd ''d'' {''l''} 3)) (w_buffer ''o'' {''d'', ''d1''} ''a'')
    (w_tool {7} [(7, ''d'', ''q'')] [(7, ''d'', ''c'')]) (w_buffer ''o11'' {''d'', ''d1''} ''b'')
    (Some wc1) (Some wc2) (Some wc3) 7"

section \<open>The abstract state is reachable\<close>

definition w_boot :: monitor_state where
  "w_boot \<equiv> the (add_object (w_object ''o11'' Buffer {''l''})
    (the (add_object (w_object ''o1'' Tool {}) (the (add_object (w_object ''o'' Buffer {''l''}) init_state)))))"

lemma w_boot_eq: "w_boot = w_monitor None wb0 (w_tool {} [] []) wb1 None None None 4"
  by (auto simp: w_boot_def add_object_def init_state_def Let_def ensure_pd_def slot_defs w_defs fun_eq_iff numeral_eq_Suc)

lemma boot_step:
  assumes "booted s" "m_objects s (o_name ob) = None"
  shows "booted (the (add_object ob s))"
    and "m_objects s x = None \<Longrightarrow> x \<noteq> o_name ob \<Longrightarrow> m_objects (the (add_object ob s)) x = None"
proof -
  have "\<exists>t. add_object ob s = Some t \<and> (m_objects s x =
    None \<longrightarrow> x \<noteq> o_name ob \<longrightarrow> m_objects t x = None)"
    using assms(2) by (auto simp: add_object_def Let_def ensure_pd_def use_slot_def domIff split: option.splits)
  then show "booted (the (add_object ob s))"
    and "m_objects s x = None \<Longrightarrow> x \<noteq> o_name ob \<Longrightarrow> m_objects (the (add_object ob s)) x = None"
    using booted_add[OF assms(1)] by auto
qed

lemma w_boot_reachable: "reachable w_boot"
proof -
  have n: "o_name (w_object x k l) = x" for x k l by (simp add: w_object_def)
  have "booted w_boot"
    unfolding w_boot_def
    by (intro boot_step booted_init) (simp_all add: n init_state_def)
  then show ?thesis unfolding reachable_def by blast
qed

lemmas w_exec = exec_raw_def ensure_pd_def new_cap_def slot_defs change_client_def server_set_def
  badge_free_def use_badge_def admits_def eff_clearance_def Let_def map_buffer_if_rw_def do_taint_def taint_cut_one_def

text \<open>The monitor issues the three capabilities. No step takes one away, so no server is left.\<close>

lemma w_grant:
  "exec_raw (OpGrant monitor_pd ''d'' ''o'' {Read, Write}) (w_monitor None wb0 (w_tool {} [] []) wb1 None None None 4) =
  Some (RetCap 4, w_monitor (Some (w_pd ''d'' {''l''} 1)) (w_buffer ''o'' {''d'', ''d1''} '''') (w_tool {} [] []) wb1
    (Some wc1) None None 5)"
  apply (simp add: w_exec w_defs upt_rec)
  apply (auto simp: fun_eq_iff)
  done

text \<open>If no badge selects a buffer, a domain needs no buffer for any badge.\<close>

lemma no_badge_selects:
  assumes "\<And>x ob. m_objects s x = Some ob \<Longrightarrow> o_selected_by ob = {}"
  shows "has_selected s h endpoint b"
  using assms by (auto simp: has_selected_def split: option.split)

lemma w_no_range: "o_selected_by (w_buffer x ps c) = {}"
  by (simp add: w_buffer_def w_object_def a_store_def)

lemma w_mint:
  assumes b: "o_selected_by b = {}"
  shows "exec_raw (OpMint monitor_pd ''d'' ''o1'' {Write, Call} 7)
   (w_monitor (Some (w_pd ''d'' {''l''} 1)) b (w_tool {} [] []) wb1 (Some wc1) None None 5) =
  Some (RetCap 5, w_monitor (Some (w_pd ''d'' {''l''} 2)) b (w_tool {7} [] []) wb1 (Some wc1) (Some wc2) None 6)"
proof -
  have "\<forall>e bd. has_selected (w_monitor (Some (w_pd ''d'' {''l''} 1)) b (w_tool {} [] []) wb1 (Some wc1) None None 5) ''d'' e bd"
    by (intro allI no_badge_selects) (auto simp: w_defs b split: if_split_asm)
  then show ?thesis
    apply (simp add: w_exec w_defs upt_rec)
    apply (auto simp: fun_eq_iff)
    done
qed

lemma w_grant_out: "exec_raw (OpGrant monitor_pd ''d'' ''o11'' {Write})
   (w_monitor (Some (w_pd ''d'' {''l''} 2)) b t wb1 (Some wc1) (Some wc2) None 6) =
  Some (RetCap 6, w_monitor (Some (w_pd ''d'' {''l''} 3)) b t (w_buffer ''o11'' {''d'', ''d1''} '''') (Some wc1) (Some wc2)
    (Some wc3) 7)"
  apply (simp add: w_exec w_defs upt_rec)
  apply (auto simp: fun_eq_iff)
  done

lemma leave_kept_caps:
  assumes "bounded s" "bounded t"
    and "\<And>cid c. m_caps s cid = Some c \<Longrightarrow> c_holder c \<noteq> monitor_pd \<Longrightarrow> m_caps t cid = Some c"
  shows "leave_servers s t = t"
proof (rule lost_buffer_none)
  show "\<not> lost_buffer s t pd srv" for pd srv
    unfolding lost_buffer_def set_live_caps[OF assms(1)] has_rw_cap_iff[OF assms(2)] Bex_def
    using assms(3) by blast
qed

lemma w_bounded: "bounded (w_monitor p b0 t b1 None None None 4)"
  "bounded (w_monitor p b0 t b1 (Some c1) None None 5)"
  "bounded (w_monitor p b0 t b1 (Some c1) (Some c2) None 6)"
  "bounded (w_monitor p b0 t b1 (Some c1) (Some c2) (Some c3) 7)"
  by (auto simp: bounded_def w_monitor_def split: if_split_asm)

lemma w_leave:
  "leave_servers (w_monitor p b0 t b1 None None None 4) (w_monitor p' b0' t' b1' (Some c1) None None 5) =
    w_monitor p' b0' t' b1' (Some c1) None None 5"
  "leave_servers (w_monitor p b0 t b1 (Some c1) None None 5) (w_monitor p' b0' t' b1' (Some c1) (Some c2) None 6) =
    w_monitor p' b0' t' b1' (Some c1) (Some c2) None 6"
  "leave_servers (w_monitor p b0 t b1 (Some c1) (Some c2) None 6) (w_monitor p' b0' t' b1' (Some c1) (Some c2)
    (Some c3) 7) = w_monitor p' b0' t' b1' (Some c1) (Some c2) (Some c3) 7"
  subgoal by (rule leave_kept_caps[OF w_bounded(1,2)]) (auto simp: w_monitor_def w_original_def split: if_split_asm)
  subgoal by (rule leave_kept_caps[OF w_bounded(2,3)]) (auto simp: w_monitor_def w_original_def split: if_split_asm)
  subgoal by (rule leave_kept_caps[OF w_bounded(3,4)]) (auto simp: w_monitor_def w_original_def split: if_split_asm)
  done

text \<open>The client then writes to both buffers, queues a message for the tool and starts a call.\<close>

lemma w_write: "exec_action (ActWrite ''d'' 4 ''a'')
   (w_monitor (Some (w_pd ''d'' {''l''} 3)) (w_buffer ''o'' ps c) t b (Some wc1) (Some wc2) (Some wc3) 7) =
  Some (RetUnit, w_monitor (Some (w_pd ''d'' {''l''} 3)) (w_buffer ''o'' ps ''a'') t b (Some wc1) (Some wc2) (Some wc3) 7)"
  by (rule exec_via[OF _ leave_same_caps]) (simp_all add: w_exec w_defs fun_eq_iff)

lemma w_write_out: "exec_action (ActWrite ''d'' 6 ''b'')
   (w_monitor (Some (w_pd ''d'' {''l''} 3)) b t (w_buffer ''o11'' ps c) (Some wc1) (Some wc2) (Some wc3) 7) =
  Some (RetUnit, w_monitor (Some (w_pd ''d'' {''l''} 3)) b t (w_buffer ''o11'' ps ''b'') (Some wc1) (Some wc2) (Some wc3) 7)"
  by (rule exec_via[OF _ leave_same_caps]) (simp_all add: w_exec w_defs fun_eq_iff)

lemma w_send: "exec_action (ActSend ''d'' 5 ''q'')
   (w_monitor (Some (w_pd ''d'' {''l''} 3)) b (w_tool bs [] i) b' (Some wc1) (Some wc2) (Some wc3) 7) =
  Some (RetUnit, w_monitor (Some (w_pd ''d'' {''l''} 3)) b (w_tool bs [(7, ''d'', ''q'')] i) b' (Some wc1) (Some wc2) (Some wc3) 7)"
  by (rule exec_via[OF _ leave_same_caps]) (simp_all add: w_exec w_defs fun_eq_iff)

lemma w_call: "exec_action (ActCall ''d'' 5 ''c'' True)
   (w_monitor (Some (w_pd ''d'' {''l''} 3)) b (w_tool bs q []) b' (Some wc1) (Some wc2) (Some wc3) 7) =
  Some (RetStrOpt None, w_monitor (Some (w_pd ''d'' {''l''} 3)) b (w_tool bs q [(7, ''d'', ''c'')]) b' (Some wc1)
    (Some wc2) (Some wc3) 7)"
  by (rule exec_via[OF _ leave_same_caps]) (simp_all add: w_exec w_defs fun_eq_iff)

lemma w_reachable: "reachable w_state"
proof -
  note r0 = w_boot_reachable[unfolded w_boot_eq]
  note r1 = reachable_exec[OF r0 exec_via[OF w_grant w_leave(1)]]
  note r2 = reachable_exec[OF r1 exec_via[OF w_mint[OF w_no_range] w_leave(2)]]
  note r3 = reachable_exec[OF r2 exec_via[OF w_grant_out w_leave(3)]]
  note r4 = reachable_exec[OF reachable_exec[OF r3 w_write] w_write_out]
  show ?thesis unfolding w_state_def by (rule reachable_exec[OF reachable_exec[OF r4 w_send] w_call])
qed

section \<open>The C state\<close>

definition w_cfg :: c_cfg where
  "w_cfg \<equiv> \<lparr>c_pd_name = \<lambda>pd. CHR ''d'' # replicate (unat pd) CHR ''1'',
    c_obj_name = \<lambda>ob. CHR ''o'' # replicate (unat ob) CHR ''1'',
    c_lbl_name = \<lambda>i. CHR ''l'' # replicate i CHR ''1''\<rparr>"

lemma w_cfg_ok: "c_cfg_ok w_cfg"
proof -
  have "m = n" if "replicate m x = replicate n x" for m n :: nat and x :: char
    using arg_cong[OF that, of length] by simp
  then show ?thesis
    by (auto simp: c_cfg_ok_def w_cfg_def inj_on_def monitor_pd_def)
qed

definition w_plat :: plat_state where
  "w_plat \<equiv> \<lparr>plat_ok = True, plat_can_stop = True, plat_running = \<lambda>_. True,
    plat_contents = (\<lambda>_. '''')(0 := ''a'', 2 := ''b''),
    plat_queue = (\<lambda>_. [])(1 := [(7, ''d'', ''q'')]),
    plat_inflight = (\<lambda>_. [])(1 := [(7, ''d'', ''c'')]),
    plat_access = \<lambda>ob pd. if pd = 0 then if ob = 0 then 3 else if ob = 2 then 2 else 0 else 0,
    plat_caps = \<lambda>pd sl. if pd = 0 then ([1 \<mapsto> (0, 3, 0), 2 \<mapsto> (1, 6, 7), 3 \<mapsto>
      (2, 2, 0)]) sl else None\<rparr>"

definition w_c_buffer :: agentic_object_C where
  "w_c_buffer \<equiv> agentic_object_C AGENTIC_KIND_BUFFER 1 (-1) 1 (ARRAY i. if i < 2 then 1 else 0) (ARRAY _. 0) 0 0"

definition w_c_tool :: agentic_object_C where
  "w_c_tool \<equiv> agentic_object_C AGENTIC_KIND_TOOL 0 (-1) 1 (ARRAY _. 0) (ARRAY i. if i = 7 then 1 else 0) 0 0"

definition w_c_state :: lifted_globals where
  "w_c_state \<equiv> undefined\<lparr>phantom_machine_state_'' := w_plat,
    heap_typing := ptr_force_type w_mon undefined,
    heap_agentic_cap_C := (\<lambda>_. agentic_cap_C 0 0 0 0 0)
      (cap_ptr w_mon 0 1 := agentic_cap_C 1 0 3 3 0,
       cap_ptr w_mon 0 2 := agentic_cap_C 1 1 6 6 7,
       cap_ptr w_mon 0 3 := agentic_cap_C 1 2 2 2 0),
    heap_agentic_object_C := (\<lambda>_. w_c_buffer)(obj_ptr w_mon 1 := w_c_tool),
    dedicated_heap_agentic_pd_C := (\<lambda>_. agentic_pd_C 0 0 0 0 (ARRAY _. undefined))
      (pd_ptr w_mon 0 := agentic_pd_C 1 0 0 3 (ARRAY _. undefined)),
    dedicated_heap_agentic_monitor_C := \<lambda>_. agentic_monitor_C 2 3 (ARRAY _. undefined) (ARRAY _. undefined)\<rparr>"

text \<open>Reading the fields of this state.\<close>

lemma w_plat_in: "phantom_machine_state_'' w_c_state = w_plat" by (simp add: w_c_state_def)

lemma w_counts: "pd_cnt w_c_state w_mon = 2" "obj_cnt w_c_state w_mon = 3"
  by (simp_all add: heap_agentic_monitor_C_def w_c_state_def)

lemma w_pds:
  "get_c_pd w_c_state w_mon 0 = caps_C_update (\<lambda>_. caps_C (get_c_pd w_c_state
    w_mon 0)) (agentic_pd_C 1 0 0 3 (ARRAY _. undefined))"
  "get_c_pd w_c_state w_mon 1 = caps_C_update (\<lambda>_. caps_C (get_c_pd w_c_state
    w_mon 1)) (agentic_pd_C 0 0 0 0 (ARRAY _. undefined))"
  using pd_ptr_eq_iff[of 1 0 w_mon] by (simp_all add: heap_agentic_pd_C_def w_c_state_def)

lemma w_pd_fields: "taint_C (get_c_pd w_c_state w_mon 0) = 1" "suspensions_C (get_c_pd w_c_state w_mon 0) = 0"
  "failed_C (get_c_pd w_c_state w_mon 0) = 0" "slots_C (get_c_pd w_c_state w_mon 0) = 3"
  "taint_C (get_c_pd w_c_state w_mon 1) = 0" "suspensions_C (get_c_pd w_c_state w_mon 1) = 0"
  "failed_C (get_c_pd w_c_state w_mon 1) = 0" "slots_C (get_c_pd w_c_state w_mon 1) = 0"
  by (subst w_pds, simp)+

lemma w_objs:
  "get_c_obj w_c_state w_mon 0 = w_c_buffer" "get_c_obj w_c_state w_mon 1 = w_c_tool" "get_c_obj w_c_state w_mon 2 = w_c_buffer"
  using obj_ptr_eq_iff[of 0 1 w_mon] obj_ptr_eq_iff[of 2 1 w_mon] by (simp_all add: w_c_state_def)

lemma w_caps: "get_c_cap w_c_state w_mon 0 1 = agentic_cap_C 1 0 3 3 0"
  "get_c_cap w_c_state w_mon 0 2 = agentic_cap_C 1 1 6 6 7"
  "get_c_cap w_c_state w_mon 0 3 = agentic_cap_C 1 2 2 2 0"
  using cap_ptr_eq_iff[of 0 0 1 2 w_mon] cap_ptr_eq_iff[of 0 0 1 3 w_mon] cap_ptr_eq_iff[of 0 0 2 3 w_mon]
  by (simp_all add: w_c_state_def)

lemma word_cases:
  "(x :: 32 word) < 2 \<longleftrightarrow> x = 0 \<or> x = 1" "x < 3 \<longleftrightarrow> x = 0 \<or> x = 1 \<or> x = 2"
  "1 \<le> x \<and> x \<le> 3 \<longleftrightarrow> x = 1 \<or> x = 2 \<or> x = 3"
  by (unat_arith; auto)+

lemmas w_reads = w_plat_in w_counts w_pd_fields w_objs w_caps

lemmas w_reads' = w_reads w_reads[simplified]

lemma w_names: "c_pd_name w_cfg 0 = ''d''" "c_pd_name w_cfg 1 = ''d1''"
  "c_obj_name w_cfg 0 = ''o''" "c_obj_name w_cfg 1 = ''o1''" "c_obj_name w_cfg 2 = ''o11''"
proof -
  have two: "unat (2 :: 32 word) = Suc (Suc 0)" by simp
  show "c_pd_name w_cfg 0 = ''d''" "c_pd_name w_cfg 1 = ''d1''"
    "c_obj_name w_cfg 0 = ''o''" "c_obj_name w_cfg 1 = ''o1''" "c_obj_name w_cfg 2 = ''o11''"
    by (simp_all add: w_cfg_def two del: unat_numeral)
qed

lemma w_labels: "bits_to_label (c_lbl_name w_cfg) 1 = {''l''}" "bits_to_label (c_lbl_name w_cfg) 2 = {''l1''}"
  by (auto simp: bits_to_label_def w_cfg_def bit_1_iff bit_2_iff)

lemma w_rights: "bits_to_rights 3 = {Read, Write}" "bits_to_rights 6 = {Write, Call}" "bits_to_rights 2 = {Write}"
  "valid_rights_word 3" "valid_rights_word 6" "valid_rights_word 2"
  by (auto simp: bits_to_rights_def valid_rights_word_def)

section \<open>The relation holds\<close>

lemma w_look: "m_objects w_state ''o'' = Some (w_buffer ''o'' {''d'', ''d1''} ''a'')"
  "m_objects w_state ''o1'' = Some (w_tool {7} [(7, ''d'', ''q'')] [(7, ''d'', ''c'')])"
  "m_objects w_state ''o11'' = Some (w_buffer ''o11'' {''d'', ''d1''} ''b'')"
  "m_pds w_state ''d'' = Some (w_pd ''d'' {''l''} 3)" "m_pds w_state ''d1'' = Some (w_pd ''d1'' {} 0)"
  "m_caps w_state 4 = Some wc1" "m_caps w_state 5 = Some wc2" "m_caps w_state 6 = Some wc3"
  "m_originals w_state ''o'' = Some 1" "m_originals w_state ''o1'' = Some 2" "m_originals w_state ''o11'' = Some 3"
  by (simp_all add: w_state_def w_monitor_def monitor_pd_def)

lemma w_cap_cases:
  assumes "m_caps w_state cid = Some c"
  shows "(cid \<in> {1, 2, 3} \<and> c_holder c = monitor_pd \<and> c_id c = cid \<and> c_badge c = None) \<or> (cid =
    4 \<and> c = wc1) \<or> (cid = 5 \<and> c = wc2) \<or> (cid = 6 \<and> c = wc3)"
  using assms by (auto simp: w_state_def w_monitor_def w_original_def split: if_split_asm)

lemma w_named:
  assumes "m_caps w_state cid = Some c"
  shows "c_id c = cid \<and> cid < 7" and "c_badge c = Some b \<Longrightarrow> cid = 5"
    and "c_holder c \<noteq> monitor_pd \<Longrightarrow> cid = c_slot c + 3"
  using w_cap_cases[OF assms] by (elim disjE; force simp: w_cap_def)+

lemma w_caps_named: "caps_named w_state"
  unfolding caps_named_def using w_named(1) by (simp add: w_state_def w_monitor_def)

lemma w_badge_owner: "badge_owner w_state"
  unfolding badge_owner_def using w_named(2) by blast

lemma w_slot_order: "slot_order w_state"
  unfolding slot_order_def
proof (intro allI impI, elim conjE)
  fix i c j d
  assume "m_caps w_state i = Some c" "m_caps w_state j = Some d" "c_holder c = c_holder d" "c_holder c \<noteq> monitor_pd"
  then have "i = c_slot c + 3" "j = c_slot d + 3" using w_named(3) by simp_all
  then show "i < j \<longleftrightarrow> c_slot c < c_slot d" by simp
qed

lemma w_queue_has_write: "queue_has_write w_state"
proof -
  have b: "bounded w_state" unfolding w_state_def by (rule w_bounded)
  have "has_badge_right w_state ''o1'' 7 Write"
    unfolding has_badge_right_iff[OF b] using w_look(7) by (intro exI[of _ 5] exI[of _ wc2]) (simp add: w_cap_def)
  then show ?thesis
    unfolding queue_has_write_def by (auto simp: w_state_def w_monitor_def w_buffer_def w_tool_def
      w_object_def a_store_def split: if_split_asm)
qed

lemma w_doms: "dom (m_pds w_state) = insert monitor_pd (c_pd_name w_cfg ` {pd. pd < 2})"
  "dom (m_objects w_state) = c_obj_name w_cfg ` {ob. ob < 3}"
proof -
  have "{pd :: 32 word. pd < 2} = {0, 1}" "{ob :: 32 word. ob < 3} = {0, 1, 2}" using word_cases by auto
  then show "dom (m_pds w_state) = insert monitor_pd (c_pd_name w_cfg ` {pd. pd < 2})"
    "dom (m_objects w_state) = c_obj_name w_cfg ` {ob. ob < 3}"
    by (auto simp: w_names w_names[simplified] w_state_def w_monitor_def split: if_split_asm)
qed

lemma w_memory: "c_memory_rights w_c_state w_mon 0 0 = 3" "c_memory_rights w_c_state w_mon 0 2 = 2"
proof -
  have three: "unat (slots_C (get_c_pd w_c_state w_mon 0)) = Suc (Suc (Suc 0))" by (simp add: w_reads')
  show "c_memory_rights w_c_state w_mon 0 0 = 3" "c_memory_rights w_c_state w_mon 0 2 = 2"
    unfolding c_memory_rights_def three by (simp_all add: Let_def w_reads')
qed

lemma w_kernel: "kernel_rel {} w_mon w_c_state"
  unfolding kernel_rel_def w_reads(1-3) Let_def word_cases
  apply (intro conjI allI impI)
  subgoal for pd sl by (elim disjE) (auto simp: w_reads' w_plat_def word_cases)
  subgoal for ob pd by (elim disjE) (auto simp: w_reads' w_plat_def word_cases w_memory w_memory[simplified] w_c_tool_def
    w_c_buffer_def)
  subgoal for ob pd by (elim disjE) (auto simp: w_reads' w_plat_def word_cases w_memory w_memory[simplified] w_c_tool_def
    w_c_buffer_def)
  done

lemma w_pd_rel:
  "pd < 2 \<Longrightarrow> \<exists>ap. m_pds w_state (c_pd_name w_cfg pd) =
    Some ap \<and> pd_rel w_cfg w_plat (pd \<in> {}) pd (get_c_pd w_c_state w_mon pd) ap"
  unfolding word_cases by (elim disjE) (simp_all add: w_names w_names[simplified] w_look pd_rel_def w_reads' w_pd_def
    w_plat_def w_labels w_labels[simplified])

lemma w_obj_rel:
  "ob < 3 \<Longrightarrow> \<exists>ao. m_objects w_state (c_obj_name w_cfg ob) =
    Some ao \<and> obj_rel w_cfg w_plat 2 ob (get_c_obj w_c_state w_mon ob) ao"
proof -
  have less: "unat pd < 16 \<and> \<not> unat pd < 2" if "2 \<le> pd" "pd < 16" for pd :: "32 word" using that by unat_arith
  have im: "c_pd_name w_cfg ` {pd. pd < 2} = {''d'', ''d1''}"
    using w_names(1,2) by (auto simp: word_cases image_def)
  have b: "obj_rel w_cfg w_plat 2 ob w_c_buffer (w_buffer (c_obj_name w_cfg ob) {''d'', ''d1''} (plat_contents w_plat ob))"
    if "ob = 0 \<or> ob = 2" for ob
    unfolding obj_rel_def im unfolding word_cases
    using that by (auto simp: w_c_buffer_def w_buffer_def w_object_def a_store_def w_names w_names[simplified] w_labels
      w_labels[simplified] less
       to_clearance_def to_server_def valid_kind_word_def w_plat_def)
  have badge: "(b \<in> {7}) = (badge_used_C w_c_tool.[b] \<noteq> 0)" if "b \<le> 255" for b :: nat
    using that by (simp add: w_c_tool_def)
  have t: "obj_rel w_cfg w_plat 2 1 w_c_tool (w_tool {7} [(7, ''d'', ''q'')] [(7, ''d'', ''c'')])"
    unfolding obj_rel_def im unfolding word_cases
    using badge by (simp add: w_tool_def w_object_def a_store_def)
      (auto simp: w_c_tool_def w_names w_names[simplified] w_labels w_labels[simplified] less
       to_clearance_def to_server_def valid_kind_word_def w_plat_def)
  assume "ob < 3"
  then show ?thesis using b[of 0] b[of 2] t
    unfolding word_cases by (elim disjE) (simp_all add: w_names w_names[simplified] w_look w_reads' w_plat_def)
qed

lemma w_cap_matches: "cap_matches w_cfg w_state 0 1 (agentic_cap_C 1 0 3 3 0) wc1"
  "cap_matches w_cfg w_state 0 2 (agentic_cap_C 1 1 6 6 7) wc2"
  "cap_matches w_cfg w_state 0 3 (agentic_cap_C 1 2 2 2 0) wc3"
  by (simp_all add: cap_matches_def w_cap_def w_names w_names[simplified] w_look w_rights)

lemma w_live: "live_C (get_c_cap w_c_state w_mon 0 1) \<noteq> 0" "live_C (get_c_cap w_c_state w_mon 0 2) \<noteq> 0"
  "live_C (get_c_cap w_c_state w_mon 0 3) \<noteq> 0"
  unfolding w_caps by simp_all

lemma w_slots_rel:
  assumes "pd < 2" "1 \<le> sl" "sl \<le> slots_C (get_c_pd w_c_state w_mon pd)"
  shows "let cc = get_c_cap w_c_state w_mon pd sl in
       object_C cc < 3 \<and> valid_rights_word (rights_C cc) \<and> valid_rights_word (issued_C cc) \<and> badge_C cc \<le> 255 \<and>
       (live_C cc \<noteq> 0 \<longrightarrow>
         ((badge_C cc = 0) \<longleftrightarrow> to_kind (kind_C (get_c_obj w_c_state
           w_mon (object_C cc))) \<in> {Buffer, Store}) \<and>
         (\<exists>cid ac. m_caps w_state cid = Some ac \<and> cap_matches w_cfg w_state pd sl cc ac))"
proof -
  have "pd = 0 \<and> (sl = 1 \<or> sl = 2 \<or> sl =
    3)" using assms word_cases(1)[of pd] word_cases(3)[of sl] by (auto simp: w_reads')
  then show ?thesis using w_cap_matches w_look(6-8)
    by (elim conjE disjE) (auto simp: Let_def w_reads' w_rights w_c_buffer_def w_c_tool_def intro: exI)
qed

lemma w_caps_in_slots:
  assumes "m_caps w_state cid = Some ac" "c_holder ac \<noteq> monitor_pd"
  shows "\<exists>pd < 2. \<exists>sl. 1 \<le> sl \<and> sl \<le> slots_C (get_c_pd w_c_state w_mon pd) \<and>
        live_C (get_c_cap w_c_state w_mon pd sl) \<noteq> 0 \<and>
        cap_matches w_cfg w_state pd sl (get_c_cap w_c_state w_mon pd sl) ac"
proof -
  have "\<exists>sl. (sl = 1 \<or> sl = 2 \<or> sl = 3) \<and> live_C (get_c_cap w_c_state w_mon 0 sl) \<noteq> 0 \<and>
    cap_matches w_cfg w_state 0 sl (get_c_cap w_c_state w_mon 0 sl) ac"
    using w_cap_cases[OF assms(1)] assms(2) w_cap_matches[folded w_caps] w_live by blast
  then obtain sl where "1 \<le> sl" "sl \<le> slots_C (get_c_pd w_c_state w_mon 0)" "live_C (get_c_cap w_c_state
    w_mon 0 sl) \<noteq> 0"
    "cap_matches w_cfg w_state 0 sl (get_c_cap w_c_state w_mon 0 sl) ac"
    unfolding w_pd_fields word_cases(3)[symmetric] by blast
  moreover have "(0 :: 32 word) < 2" by simp
  ultimately show ?thesis by blast
qed

lemma w_op: "op_state_rel w_cfg w_mon {} {} w_c_state w_state"
  unfolding op_state_rel_def w_counts w_plat_in
  apply (intro conjI w_kernel w_cfg_ok w_caps_named w_badge_owner w_slot_order w_doms)
  subgoal by (rule w_mon_valid[of _ undefined]) (simp add: w_c_state_def)
  subgoal by simp
  subgoal by simp
  subgoal by (intro allI impI) (rule w_pd_rel)
  subgoal by (intro allI impI) (rule w_obj_rel)
  subgoal by (intro allI impI, elim conjE) (rule w_slots_rel)
  subgoal by (intro allI impI, elim conjE) (rule w_caps_in_slots)
  done

lemma w_state_rel: "state_rel w_cfg w_mon w_c_state w_state"
  using w_op w_queue_has_write reachable_core[OF w_reachable] unfolding state_rel_def core_inv_def by (blast intro: base_state_relI)

section \<open>What a taint does to the witness\<close>

lemma w_admits: "admits (w_tool bs q i) l"
  "admits (w_buffer x ps c) l \<longleftrightarrow> l \<subseteq> {''l''}"
  by (simp_all add: admits_def eff_clearance_def w_tool_def w_buffer_def w_object_def a_store_def)

lemma w_ruled_out: "ruled_out ''d'' {''l'', ''l1''} w_state = {4, 6}"
proof -
  have "cid \<in> {4, 6}" if "cid \<in> ruled_out ''d'' {''l'', ''l1''} w_state" for cid
  proof -
    from that obtain c ob where c: "m_caps w_state cid = Some c" "c_holder c = ''d''"
      "m_objects w_state (c_obj c) = Some ob" "\<not> admits ob {''l'', ''l1''}" unfolding ruled_out_def by blast
    show ?thesis using w_cap_cases[OF c(1)] c(2-) by (elim disjE) (auto simp: monitor_pd_def w_cap_def w_look w_admits)
  qed
  moreover have "4 \<in> ruled_out ''d'' {''l'', ''l1''} w_state" "6 \<in> ruled_out ''d'' {''l'', ''l1''} w_state"
    using w_look unfolding ruled_out_def by (auto simp: w_cap_def w_admits)
  ultimately show ?thesis by blast
qed

lemma w_after:
  assumes "state_rel w_cfg w_mon w_c_state w_state"
  defines "t \<equiv> do_taint ''d'' {''l1''} w_state"
  shows "lost_buffer w_state t ''d'' ''d1''" "m_caps (leave_servers w_state t) 4 = Some (wc1\<lparr>c_rights := {Read}\<rparr>)"
    "m_caps (leave_servers w_state t) 5 = Some (wc2\<lparr>c_rights := {}\<rparr>)"
    "m_caps (leave_servers w_state t) 6 = Some (wc3\<lparr>c_rights := {}\<rparr>)"
proof -
  have b: "bounded w_state" unfolding w_state_def by (rule w_bounded)
  have t: "t = cut_caps ''d'' {4, 6} (raise ''d'' {''l1''} w_state)"
    using do_taint_cut_caps[OF base_state_rel_cut_inv[OF state_rel_base[OF assms(1)]] state_rel_flow[OF assms(1)] w_look(4)]
    unfolding t_def by (simp add: monitor_pd_def w_pd_def w_ruled_out insert_commute)
  have caps: "m_caps t cid = (if cid \<in> {4, 6} then map_option disarm (m_caps w_state cid) else m_caps w_state cid)" for cid
    unfolding t cut_caps_cap by simp
  have bt: "bounded t" using b unfolding bounded_def caps by (auto simp: t cut_caps_def split: if_split_asm)
  have live: "wc3 \<in> set (live_caps w_state)" unfolding set_live_caps[OF b] using w_look(8) by blast
  have "\<not> has_rw_cap t ''d'' ''o11''"
    unfolding has_rw_cap_iff[OF bt] caps
    by (auto simp: w_look w_cap_def monitor_pd_def split: if_split_asm dest!: w_cap_cases)
  then show lost: "lost_buffer w_state t ''d'' ''d1''"
    unfolding lost_buffer_def using live w_look(3)
    by (auto simp: monitor_pd_def w_cap_def w_buffer_def w_object_def intro!: bexI[of _ wc3])
  have obj: "m_objects t x = map_option (cut_obj ''d'' {4, 6} (raise ''d'' {''l1''} w_state) x) (m_objects w_state x)" for x
    unfolding t cut_caps_object by simp
  show "m_caps (leave_servers w_state t) 4 = Some (wc1\<lparr>c_rights := {Read}\<rparr>)"
    "m_caps (leave_servers w_state t) 5 = Some (wc2\<lparr>c_rights := {}\<rparr>)"
    "m_caps (leave_servers w_state t) 6 = Some (wc3\<lparr>c_rights := {}\<rparr>)"
    unfolding leave_caps caps using lost
    by (auto simp: w_look cut_client_def cut_off_def obj w_cap_def cut_obj_def w_tool_def w_buffer_def w_object_def)
qed

section \<open>The relations are not vacuous\<close>

text \<open>
  The capabilities are given with the facts that @{thm [source] cut_off'_refines} assumes about them.
  The last part says that some taint is too high for both buffers and not for the tool, and that the
  client loses a buffer of the server to it.
\<close>

theorem state_rel_witness:
  "\<exists>cfg m s st buf tool out c_buf c_tool c_out.
    reachable st \<and> state_rel cfg m s st \<and> plat_ok (phantom_machine_state_'' s) \<and>
    pd_cnt s m = 2 \<and> obj_cnt s m = 3 \<and> slots_C (get_c_pd s m 0) = 3 \<and>
    (\<forall>sl \<in> {1, 2, 3}. live_C (get_c_cap s m 0 sl) \<noteq> 0) \<and>
    m_objects st (c_obj_name cfg 0) = Some buf \<and> o_kind buf = Buffer \<and>
    m_objects st (c_obj_name cfg 1) = Some tool \<and> o_kind tool = Tool \<and>
    m_objects st (c_obj_name cfg 2) = Some out \<and> o_kind out = Buffer \<and>
    (\<forall>ob \<in> {buf, tool, out}. o_server ob = Some (c_pd_name cfg 1)) \<and>
    o_contents buf \<noteq> '''' \<and> o_contents out \<noteq> '''' \<and> o_queue tool \<noteq> [] \<and>
      o_inflight tool \<noteq> [] \<and>
    m_caps st 4 = Some c_buf \<and> cap_matches cfg st 0 1 (get_c_cap s m 0 1) c_buf \<and> c_rights c_buf = {Read, Write} \<and>
    m_caps st 5 = Some c_tool \<and> cap_matches cfg st 0 2 (get_c_cap s m 0 2) c_tool \<and> c_rights c_tool = {Write, Call} \<and>
    m_caps st 6 = Some c_out \<and> cap_matches cfg st 0 3 (get_c_cap s m 0 3) c_out \<and> c_rights c_out = {Write} \<and>
    (\<exists>ls. let l = bits_to_label (c_lbl_name cfg) ls in
      \<not> admits buf l \<and> \<not> admits out l \<and> admits tool l \<and>
      lost_buffer st (do_taint (c_pd_name cfg 0) l st) (c_pd_name cfg 0) (c_pd_name cfg 1))"
proof -
  let ?buf = "w_buffer ''o'' {''d'', ''d1''} ''a''" and ?out = "w_buffer ''o11'' {''d'', ''d1''} ''b''"
  let ?tool = "w_tool {7} [(7, ''d'', ''q'')] [(7, ''d'', ''c'')]"
  have taint: "let l = bits_to_label (c_lbl_name w_cfg) 2 in
      \<not> admits ?buf l \<and> \<not> admits ?out l \<and> admits ?tool l \<and>
      lost_buffer w_state (do_taint (c_pd_name w_cfg 0) l w_state) (c_pd_name w_cfg 0) (c_pd_name w_cfg 1)"
    unfolding Let_def w_labels w_names using w_after(1)[OF w_state_rel] by (simp add: w_admits)
  have kinds: "o_kind ?buf = Buffer" "o_kind ?tool = Tool" "o_kind ?out = Buffer"
    "\<forall>ob \<in> {?buf, ?tool, ?out}. o_server ob = Some ''d1''"
    "o_contents ?buf \<noteq> ''''" "o_contents ?out \<noteq> ''''" "o_queue ?tool \<noteq> []" "o_inflight ?tool \<noteq> []"
    by (simp_all add: w_buffer_def w_tool_def w_object_def)
  have rights: "c_rights wc1 = {Read, Write}" "c_rights wc2 = {Write, Call}" "c_rights wc3 = {Write}"
    by (simp_all add: w_cap_def)
  have live: "\<forall>sl \<in> {1, 2, 3}. live_C (get_c_cap w_c_state w_mon 0 sl) \<noteq> 0" using w_live by blast
  have ok: "plat_ok w_plat" by (simp add: w_plat_def)
  show ?thesis
    apply (rule exI[of _ w_cfg], rule exI[of _ w_mon], rule exI[of _ w_c_state], rule exI[of _ w_state],
        rule exI[of _ ?buf], rule exI[of _ ?tool], rule exI[of _ ?out], rule exI[of _ wc1], rule exI[of _ wc2], rule exI[of _ wc3])
    unfolding w_counts w_pd_fields w_plat_in w_names w_caps
    by (intro conjI w_reachable w_state_rel ok refl live w_look kinds w_cap_matches rights exI[of _ 2] taint[unfolded w_names])
qed

text \<open>
  The theorem about @{const agentic_taint'} applies to the witness, and the state it promises differs
  from the one before. The client is cut off from the tool only because it lost the second buffer.
\<close>

theorem agentic_taint'_refines_witness:
  "\<exists>cfg m s st st'. reachable st \<and> state_rel cfg m s st \<and>
    (agentic_taint' m 0 2 \<bullet> s \<lbrace> \<lambda>Res r s'. status_C r =
      AGENTIC_OK \<and> state_rel cfg m s' st' \<rbrace>) \<and>
    map (\<lambda>cid. map_option c_rights (m_caps st cid)) [4, 5, 6] = [Some {Read, Write}, Some {Write, Call}, Some {Write}] \<and>
    map (\<lambda>cid. map_option c_rights (m_caps st' cid)) [4, 5, 6] = [Some {Read}, Some {}, Some {}]"
proof -
  let ?st' = "leave_servers w_state (do_taint ''d'' {''l1''} w_state)"
  have "agentic_taint' w_mon 0 2 \<bullet> w_c_state
      \<lbrace> \<lambda>Res r s'. status_C r = AGENTIC_OK \<and> state_rel w_cfg w_mon s' ?st' \<rbrace>"
  proof (rule runs_to_weaken[OF agentic_taint'_refines[OF w_state_rel]])
    show "0 < pd_cnt w_c_state w_mon" unfolding w_counts by simp
    show "plat_ok (phantom_machine_state_'' w_c_state)" unfolding w_plat_in by (simp add: w_plat_def)
  qed (auto simp: w_names[simplified] w_labels[simplified] exec_action_def exec_raw_def Let_def
    split: exception_or_result_splits option.splits if_split_asm)
  then show ?thesis
    using w_reachable w_state_rel w_look(6-8) w_after(2-4)[OF w_state_rel]
    by (intro exI[of _ w_cfg] exI[of _ w_mon] exI[of _ w_c_state] exI[of _ w_state] exI[of _ ?st']) (simp add: w_cap_def)
qed

end
