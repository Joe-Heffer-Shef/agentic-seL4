(*
 * What one call of the monitor to map or unmap a page does.
 *
 * It changes the capability to the page and what one address space shows there, and nothing else
 * that the monitor's proofs look at. Proved from seL4's abstract specification, for issue 120.
 *)

theory Agentic_Page_Calls
  imports Agentic_Grants
begin

section \<open>What a domain sees\<close>

context Arch begin

text \<open>
  \<open>page_at ptes pt va\<close> is what the processor finds at the address \<open>va\<close> in the tables that start at
  \<open>pt\<close>: where the page starts, how large it is, its attributes, and the rights. \<open>ptes\<close> has every
  entry of every table.
\<close>

type_synonym page = "machine_word \<times> nat \<times> vm_attributes \<times> vm_rights"

definition page_at :: "ptes_of \<Rightarrow> obj_ref \<Rightarrow> vspace_ref \<Rightarrow> page option" where
  "page_at ptes pt va = (if va \<in> user_region
     then (case pt_lookup_slot pt va ptes of None \<Rightarrow> None
       | Some (level, slot) \<Rightarrow> (case ptes (level_type level) slot of None \<Rightarrow> None | Some pte \<Rightarrow> pte_info level pte))
     else None)"

lemma page_at_info: "get_page_info (aobjs_of s) pt va = page_at (ptes_of s) pt va"
  unfolding get_page_info_def page_at_def
  by (auto simp: obind_def oassert_def oapply2_def split: option.splits prod.splits)

text \<open>What the address space with the number \<open>asid\<close> shows at \<open>va\<close>.\<close>

definition shown :: "ptes_of \<Rightarrow> (asid \<Rightarrow> obj_ref option) \<Rightarrow> asid \<Rightarrow> vspace_ref \<Rightarrow> page option" where
  "shown ptes roots asid va = (case roots asid of None \<Rightarrow> None | Some pt \<Rightarrow> page_at ptes pt va)"

abbreviation roots :: "det_state \<Rightarrow> asid \<Rightarrow> obj_ref option" where
  "roots s \<equiv> \<lambda>asid. vspace_for_asid asid s"

abbreviation space_shows :: "det_state \<Rightarrow> asid \<Rightarrow> vspace_ref \<Rightarrow> page option" where
  "space_shows s \<equiv> shown (ptes_of s) (roots s)"

section \<open>What a new entry in a table changes\<close>

text \<open>An entry that leads to no other table can be replaced by another such entry without a change to
  any walk through the tables.\<close>

lemma walk_same:
  assumes "ptes t q = Some old" "\<not> is_PageTablePTE old" "\<not> is_PageTablePTE new"
  shows "pt_walk level bot_level p va (ptes (t, q \<mapsto> new)) = pt_walk level bot_level p va ptes"
  using assms
  apply (induct level arbitrary: p)
   apply (subst pt_walk.simps, subst (2) pt_walk.simps, simp)
  apply (subst pt_walk.simps, subst (2) pt_walk.simps)
  apply (clarsimp simp: obind_def fun_upd2_def oapply2_def split: option.splits)
  done

lemma lookup_same:
  assumes "ptes t q = Some old" "\<not> is_PageTablePTE old" "\<not> is_PageTablePTE new"
  shows "pt_lookup_slot p va (ptes (t, q \<mapsto> new)) = pt_lookup_slot p va ptes"
  unfolding pt_lookup_slot_def pt_lookup_slot_from_level_def
  by (simp add: obind_def walk_same[where ptes=ptes, OF assms] oreturn_def split: option.splits prod.splits)

text \<open>Two addresses in one page are looked up in the same place.\<close>

lemma walk_place:
  "pt_walk lv 0 p v ptes = Some (level, q) \<Longrightarrow> vref_for_level va level = vref_for_level v level
    \<Longrightarrow> pt_walk lv 0 p va ptes = Some (level, q)"
proof (induct lv arbitrary: p)
  case 0
  then show ?case by (simp add: pt_walk.simps)
next
  case (minus lv)
  have "level \<le> lv" by (rule pt_walk_max_level[OF minus(3)])
  then have "vref_for_level va lv = vref_for_level v lv" by (rule vref_for_level_eq_mono[OF minus(4)])
  then have slot: "pt_slot_offset lv p va = pt_slot_offset lv p v" by (rule vref_for_level_pt_slot_offset)
  show ?case
    using minus(1,3,4)
    apply (subst pt_walk.simps, subst (asm) (3) pt_walk.simps)
    apply (auto simp: slot obind_def oapply2_def split: option.splits if_splits)
    done
qed

lemma lookup_place:
  assumes "pt_lookup_slot p v ptes = Some (level, slot)" "vref_for_level va level = vref_for_level v level"
  shows "pt_lookup_slot p va ptes = Some (level, slot)"
proof -
  from assms(1) obtain q where q: "pt_walk max_pt_level 0 p v ptes = Some (level, q)" "slot = pt_slot_offset level q v"
    unfolding pt_lookup_slot_def pt_lookup_slot_from_level_def by (auto simp: in_omonad)
  show ?thesis
    unfolding pt_lookup_slot_def pt_lookup_slot_from_level_def
    using walk_place[OF q(1) assms(2)] q(2) vref_for_level_pt_slot_offset[OF assms(2)] by (simp add: in_omonad)
qed

lemma not_a_table:
  assumes "invs s" "vspace_for_asid asid s = Some pt" "va \<in> user_region"
    and "pt_lookup_slot pt va (ptes_of s) = Some (level, slot)"
  obtains old where "ptes_of s (level_type level) slot = Some old" "\<not> is_PageTablePTE old"
proof -
  from assms(4) obtain q where walk: "pt_walk max_pt_level 0 pt va (ptes_of s) = Some (level, q)"
      "slot = pt_slot_offset level q va"
    unfolding pt_lookup_slot_def pt_lookup_slot_from_level_def by (auto simp: in_omonad)
  have table: "vs_lookup_table 0 asid va s = Some (level, q)"
    by (rule pt_lookup_vs_lookupI[OF assms(2) walk(1)]) simp
  have at: "pte_at (level_type level) slot s"
    by (rule pt_lookup_slot_pte_at[OF assms(2,4,3,1)])
  then obtain old where old: "ptes_of s (level_type level) slot = Some old" by (auto simp: pte_at_eq)
  have "\<not> is_PageTablePTE old"
  proof (cases "level = 0")
    case False
    then have "0 < level" using vm_level_not_less_zero by blast
    from pt_walk_stopped[OF walk(1) this] show ?thesis using old walk(2) by auto
  next
    case True
    show ?thesis
    proof
      assume t: "is_PageTablePTE old"
      have l: "vs_lookup_table 0 asid va s = Some (0, q)" using table True by simp
      have ok: "valid_vspace_objs s" "valid_asid_table s" "pspace_aligned s"
        using assms(1) by (auto simp: invs_def valid_state_def valid_pspace_def valid_arch_state_def)
      from valid_vspace_objs_strongD[OF ok(1) l assms(3) _ ok(2,3)]
      obtain tab where tab: "pts_of s q = Some tab" "valid_vspace_obj 0 (PageTable tab) s" "pt_type tab = level_type 0"
        by fastforce
      have "is_aligned q (pt_bits (level_type 0))"
        using vs_lookup_table_is_aligned[OF l _ assms(3) ok(3,2,1)] by simp
      then have "pte \<in> pt_range tab" if "ptes_of s (level_type level) slot = Some pte" for pte
        using that tab unfolding walk(2) True by (auto simp: level_pte_of_def in_omonad pt_range_def)
      then have "valid_pte 0 old s" using tab(2,3) old by (cases tab) (auto simp: pt_range_def)
      then show False using ptpte_level_0_valid_pte[OF t] by blast
    qed
  qed
  with old show thesis by (rule that)
qed

text \<open>
  The effect of one new entry: the address space \<open>asid\<close> shows it at every address of one page, and
  everything else stays as it was, in this address space and in every other.
\<close>

definition same_place :: "vm_level \<Rightarrow> vspace_ref \<Rightarrow> vspace_ref \<Rightarrow> bool" where
  "same_place level va va' \<longleftrightarrow> va && ~~ mask (pt_bits_left level) = va' && ~~ mask (pt_bits_left level)"

lemma entry_shown:
  assumes inv: "invs s" and root: "vspace_for_asid asid s = Some pt" and v: "v \<in> user_region"
    and slot: "pt_lookup_slot pt v (ptes_of s) = Some (level, slot)" and new: "\<not> is_PageTablePTE new"
  shows "shown ((ptes_of s) (level_type level, slot \<mapsto> new)) (roots s) a va =
    (if a = asid \<and> same_place level va v then pte_info level new else space_shows s a va)"
proof -
  obtain old where old: "ptes_of s (level_type level) slot = Some old" "\<not> is_PageTablePTE old"
    by (rule not_a_table[OF inv root v slot])
  note same = lookup_same[where ptes="ptes_of s", OF old new]
  note here = pt_lookup_slot_vs_lookup_slotI[OF root slot]
  show ?thesis
  proof (cases "a = asid \<and> same_place level va v")
    case True
    then have place: "vref_for_level va level = vref_for_level v level" by (simp add: same_place_def vref_for_level_def)
    have va: "va \<in> user_region"
      using vref_for_level_user_region[OF v, of level] vref_for_level_user_regionD[of va level] here place by simp
    have "pt_lookup_slot pt va (ptes_of s) = Some (level, slot)" by (rule lookup_place[OF slot place])
    then show ?thesis using True root va
      unfolding shown_def page_at_def same by (simp add: fun_upd2_def)
  next
    case False
    have "pt_lookup_slot p va (ptes_of s) \<noteq> Some (level', slot) \<or> level_type level' \<noteq> level_type level"
      if p: "vspace_for_asid a s = Some p" "va \<in> user_region" for p level'
    proof (rule ccontr)
      assume "\<not> ?thesis"
      then have l: "pt_lookup_slot p va (ptes_of s) = Some (level', slot)" by simp
      note there = pt_lookup_slot_vs_lookup_slotI[OF p(1) l]
      from vs_lookup_slot_unique_level[OF conjunct1[OF here] conjunct1[OF there] refl _ _ v p(2) inv] here there
      show False using False by (simp add: same_place_def vref_for_level_def)
    qed
    then show ?thesis
      using False unfolding shown_def page_at_def same
      by (auto simp: fun_upd2_def split: option.splits)
  qed
qed

end

section \<open>Tables, address spaces and mapped frames stay as they are\<close>

text \<open>
  \<open>frozen F T s\<close> is about what says who can reach which memory: the capabilities to frames and
  tables, which objects are threads, the entries of every table, and the table that each address space starts with. \<open>F\<close> has
  this for every object, and \<open>T\<close> is the kernel's table of address spaces. As \<open>calm\<close> in
  \<open>Agentic_Monitor_Bounds.thy\<close>, it is about one object at a time.
\<close>

context Arch begin

type_synonym part = "(cnode_index \<Rightarrow> arch_cap option) \<times> pt option \<times> (asid_low_index \<Rightarrow> obj_ref option) option \<times> bool"

definition arch_part :: "cap option \<Rightarrow> arch_cap option" where
  "arch_part c = (case c of Some (ArchObjectCap a) \<Rightarrow> Some a | _ \<Rightarrow> None)"

definition memory_part :: "kernel_object \<Rightarrow> part" where
  "memory_part ko = (case ko of
       CNode n c \<Rightarrow> (\<lambda>i. arch_part (c i), None, None, False)
     | TCB tcb \<Rightarrow> (\<lambda>i. arch_part (tcb_cnode_map tcb i), None, None, True)
     | ArchObj (PageTable t) \<Rightarrow> (\<lambda>_. None, Some t, None, False)
     | ArchObj (ASIDPool entries) \<Rightarrow> (\<lambda>_. None, None, Some (\<lambda>i. map_option ap_vspace (entries i)), False)
     | _ \<Rightarrow> (\<lambda>_. None, None, None, False))"

definition parts :: "det_state \<Rightarrow> obj_ref \<Rightarrow> part option" where
  "parts s p = map_option memory_part (kheap s p)"

definition frozen :: "(obj_ref \<Rightarrow> part option) \<Rightarrow> (asid_high_index \<Rightarrow> obj_ref option) \<Rightarrow> det_state \<Rightarrow> bool" where
  "frozen F T s \<longleftrightarrow> parts s = F \<and> arm_asid_table (arch_state s) = T"

text \<open>What \<open>F\<close> says about the capability in one slot.\<close>

definition part_at :: "(obj_ref \<Rightarrow> part option) \<Rightarrow> cslot_ptr \<Rightarrow> arch_cap option" where
  "part_at F slot = (case F (fst slot) of Some (f, _) \<Rightarrow> f (snd slot) | None \<Rightarrow> None)"

lemma arch_part_simps [simp]:
  "arch_part (Some (ArchObjectCap a)) = Some a" "arch_part None = None" "arch_part (Some NullCap) = None"
  "arch_part (Some (UntypedCap d q b f)) = None" "arch_part (Some (EndpointCap e bd R)) = None"
  "arch_part (Some (NotificationCap e bd R)) = None" "arch_part (Some (ReplyCap t mr R)) = None"
  by (simp_all add: arch_part_def)

lemma part_at_slot: "frozen F T s \<Longrightarrow> caps_of_state s slot = Some c \<Longrightarrow> part_at F slot = arch_part (Some c)"
  unfolding frozen_def part_at_def parts_def
  by (cases slot) (auto simp: caps_of_state_cte_wp_at cte_wp_at_cases memory_part_def tcb_cnode_map_tcb_cap_cases split: if_split_asm)

end

context begin interpretation Arch .
requalify_consts frozen parts part_at arch_part memory_part
requalify_facts frozen_def parts_def part_at_def part_at_slot memory_part_def arch_part_def
end

lemmas arch_part_simps [simp] = Arch.arch_part_simps

lemma frozen_same:
  "kheap s' = kheap s \<Longrightarrow> AARCH64_A.arm_asid_table (arch_state s') = AARCH64_A.arm_asid_table (arch_state s)
    \<Longrightarrow> frozen F T s' = frozen F T s"
  by (simp add: frozen_def parts_def fun_eq_iff)

lemma frozen_simps [simp]:
  "frozen F T (trans_state w s) = frozen F T s" "frozen F T (exst_update v s) = frozen F T s"
  "frozen F T (cdt_update a s) = frozen F T s" "frozen F T (cdt_list_update b s) = frozen F T s"
  "frozen F T (is_original_cap_update c s) = frozen F T s"
  "frozen F T (scheduler_action_update d s) = frozen F T s"
  "frozen F T (ready_queues_update e s) = frozen F T s"
  "frozen F T (cur_thread_update f s) = frozen F T s"
  "frozen F T (machine_state_update j2 s) = frozen F T s"
  "frozen F T (interrupt_states_update h s) = frozen F T s"
  "frozen F T (domain_time_update i s) = frozen F T s"
  "frozen F T (domain_index_update j s) = frozen F T s"
  "frozen F T (cur_domain_update k s) = frozen F T s"
  "frozen F T (work_units_completed_update l s) = frozen F T s"
  by (rule frozen_same; simp)+

lemma new_object_frozen:
  "\<lbrace>\<lambda>s. frozen F T s \<and> F x = Some (memory_part ko)\<rbrace> set_object x ko \<lbrace>\<lambda>_. frozen F T\<rbrace>"
  unfolding set_object_def by (wpsimp wp: get_object_wp simp: frozen_def parts_def fun_eq_iff)

lemma frozen_thread: "frozen F T s \<Longrightarrow> kheap s t = Some ko \<Longrightarrow> F t = Some (memory_part ko)"
  unfolding frozen_def parts_def by auto

lemma frozen_put:
  "frozen F T s \<Longrightarrow> F x = Some (memory_part ko) \<Longrightarrow> frozen F T (s\<lparr>kheap := \<lambda>a. if a = x then Some ko else kheap s a\<rparr>)"
  by (auto simp: frozen_def parts_def fun_eq_iff)

lemma typed_object_frozen:
  "\<lbrace>\<lambda>s. frozen F T s \<and> (\<forall>ko. a_type ko = a_type ko' \<longrightarrow> F x = Some (memory_part ko) \<longrightarrow> memory_part ko = memory_part ko')\<rbrace>
   set_object x ko' \<lbrace>\<lambda>_. frozen F T\<rbrace>"
  unfolding set_object_def fun_upd_def
  apply (wpsimp wp: get_object_wp simp_del: fun_upd_apply)
  apply (rule frozen_put, assumption)
  apply (clarsimp simp: obj_at_def)
  apply (drule(1) frozen_thread, drule spec, drule(1) mp, drule(1) mp, simp)
  done

lemma memory_part_plain [simp]:
  "memory_part (kernel_object.Endpoint e) = (\<lambda>_. None, None, None, False)"
  "memory_part (kernel_object.Notification n) = (\<lambda>_. None, None, None, False)"
  by (simp_all add: memory_part_def)

lemma set_simple_ko_frozen:
  "\<lbrace>\<lambda>s. frozen F T s \<and> (\<forall>w. memory_part (C w) = (\<lambda>_. None, None, None, False))\<rbrace> set_simple_ko C q v \<lbrace>\<lambda>_. frozen F T\<rbrace>"
  unfolding set_simple_ko_def
  apply (wpsimp wp: new_object_frozen get_object_wp)
  apply (clarsimp simp: obj_at_def)
  apply (drule(1) frozen_thread)
  apply (rename_tac ko, case_tac ko; simp add: a_type_def split: if_split_asm)
  done

lemma machine_frozen [wp]: "do_machine_op f \<lbrace>frozen F T\<rbrace>"
  unfolding do_machine_op_def by wpsimp

lemma same_slots:
  "tcb_cnode_map tcb' = tcb_cnode_map tcb \<Longrightarrow> memory_part (TCB tcb') = memory_part (TCB tcb)"
  by (simp add: memory_part_def)

lemma set_thread_frozen:
  "\<lbrace>\<lambda>s. frozen F T s \<and> (\<exists>tcb. get_tcb t s = Some tcb \<and> tcb_cnode_map tcb' = tcb_cnode_map tcb)\<rbrace>
   set_object t (TCB tcb') \<lbrace>\<lambda>_. frozen F T\<rbrace>"
  apply (rule hoare_weaken_pre, rule new_object_frozen)
  apply (elim conjE exE, drule get_tcb_SomeD, frule(1) frozen_thread, drule same_slots, simp)
  done

lemma thread_set_frozen:
  assumes "\<And>tcb. tcb_cnode_map (f tcb) = tcb_cnode_map tcb"
  shows "thread_set f t \<lbrace>frozen F T\<rbrace>"
  unfolding thread_set_def by (wpsimp wp: set_thread_frozen simp: assms)

lemma set_action_frozen [wp]: "set_thread_state_act t \<lbrace>frozen F T\<rbrace>"
  unfolding set_thread_state_act_def set_scheduler_action_def by (wpsimp wp: hoare_drop_imps)

lemma plain_sets_frozen [wp]:
  "as_user t g \<lbrace>frozen F T\<rbrace>"
  "set_thread_state t x \<lbrace>frozen F T\<rbrace>" "set_bound_notification t n \<lbrace>frozen F T\<rbrace>"
  "set_simple_ko kernel_object.Endpoint q ep \<lbrace>frozen F T\<rbrace>"
  "set_simple_ko kernel_object.Notification q ntfn \<lbrace>frozen F T\<rbrace>" "thread_set (tcb_fault_update h) t \<lbrace>frozen F T\<rbrace>"
  "thread_set_time_slice t k \<lbrace>frozen F T\<rbrace>" "thread_set_priority t pr \<lbrace>frozen F T\<rbrace>"
  "thread_set_domain t d \<lbrace>frozen F T\<rbrace>"
proof -
  show "as_user t g \<lbrace>frozen F T\<rbrace>" unfolding as_user_def by (wpsimp wp: set_thread_frozen simp: tcb_cnode_map_def)
  show "set_thread_state t x \<lbrace>frozen F T\<rbrace>" unfolding set_thread_state_def by (wpsimp wp: set_thread_frozen simp: tcb_cnode_map_def)
  show "set_bound_notification t n \<lbrace>frozen F T\<rbrace>" unfolding set_bound_notification_def by (wpsimp wp: set_thread_frozen simp: tcb_cnode_map_def)
  show "set_simple_ko kernel_object.Endpoint q ep \<lbrace>frozen F T\<rbrace>"
    "set_simple_ko kernel_object.Notification q ntfn \<lbrace>frozen F T\<rbrace>"
    by (rule hoare_weaken_pre, rule set_simple_ko_frozen, simp)+
qed (simp_all add: thread_set_time_slice_def thread_set_priority_def thread_set_domain_def thread_set_frozen tcb_cnode_map_def)

text \<open>A slot may take a capability that is not about memory, if it did not hold one that is.\<close>

lemma set_cap_frozen:
  "\<lbrace>\<lambda>s. frozen F T s \<and> part_at F slot = arch_part (Some c)\<rbrace> set_cap c slot \<lbrace>\<lambda>_. frozen F T\<rbrace>"
  unfolding set_cap_def
  apply (wpsimp wp: new_object_frozen get_object_wp)
  apply (intro conjI impI allI; clarsimp simp: obj_at_def; drule(1) frozen_thread;
         clarsimp simp: part_at_def memory_part_def tcb_cnode_map_def fun_eq_iff split: if_splits)
  done


context Arch begin

text \<open>So the tables stay as well, and the table that each address space starts with.\<close>

definition table_in :: "kernel_object option \<Rightarrow> pt option" where
  "table_in k = (case k of Some (ArchObj (PageTable t)) \<Rightarrow> Some t | _ \<Rightarrow> None)"

lemma tables_in: "pts_of s p = table_in (kheap s p)"
  by (auto simp: table_in_def opt_map_def split: option.splits kernel_object.splits arch_kernel_obj.splits)

lemma frozen_self: "frozen (parts s) (AARCH64_A.arm_asid_table (arch_state s)) s"
  by (simp add: frozen_def)

lemma parts_tables:
  assumes "parts s = parts st" "arm_asid_table (arch_state s) = arm_asid_table (arch_state st)"
  shows "ptes_of s = ptes_of st" "roots s = roots st"
proof -
  have t: "pts_of x p = (case parts x p of None \<Rightarrow> None | Some (_, t, _) \<Rightarrow> t)" for x p
    unfolding tables_in table_in_def parts_def memory_part_def
    by (auto split: option.splits kernel_object.splits arch_kernel_obj.splits)
  have "pts_of s = pts_of st" by (rule ext) (simp add: t assms(1))
  then show "ptes_of s = ptes_of st" by (intro ext) (simp add: level_pte_of_def)
  have r: "vspace_for_asid a x = (if 0 < a then
      (case arm_asid_table (arch_state x) (asid_high_bits_of a) of None \<Rightarrow> None
       | Some p \<Rightarrow> (case parts x p of Some (_, _, Some entries, _) \<Rightarrow> entries (asid_low_bits_of a) | _ \<Rightarrow> None)) else None)" for x a
    unfolding vspace_for_asid_def entry_for_asid_def pool_for_asid_def entry_for_pool_def parts_def memory_part_def
    by (auto simp: obind_def oassert_def opt_map_def split: option.splits kernel_object.splits arch_kernel_obj.splits)
  show "roots s = roots st" by (rule ext) (simp add: r assms)
qed

lemma frozen_tables:
  assumes "\<And>F T. f \<lbrace>frozen F T\<rbrace>"
  shows "f \<lbrace>\<lambda>s. P (ptes_of s)\<rbrace>" "f \<lbrace>\<lambda>s. P2 (vspace_for_asid a s)\<rbrace>"
proof -
  have same: "ptes_of s' = ptes_of s" "roots s' = roots s" if "(r, s') \<in> fst (f s)" for s r s'
    using parts_tables[of s' s] use_valid[OF that assms frozen_self] by (simp_all add: frozen_def)
  show "f \<lbrace>\<lambda>s. P (ptes_of s)\<rbrace>" by (rule validI) (use same(1) in metis)
  show "f \<lbrace>\<lambda>s. P2 (vspace_for_asid a s)\<rbrace>" by (rule validI) (use same(2) in \<open>metis (mono_tags)\<close>)
qed

end

text \<open>What single operations of the kernel do to \<open>frozen\<close>.\<close>

lemma no_op_frozen [wp]:
  "set_original q b \<lbrace>frozen F T\<rbrace>" "set_cdt g \<lbrace>frozen F T\<rbrace>" "do_extended_op (modify (cdt_list_update h)) \<lbrace>frozen F T\<rbrace>"
  unfolding set_original_def set_cdt_def by (wpsimp wp: dxo_wp_weak)+

lemma list_update_frozen [wp]:
  "cap_insert_ext a b c d e \<lbrace>frozen F T\<rbrace>" "empty_slot_ext q r \<lbrace>frozen F T\<rbrace>"
  unfolding cap_insert_ext_def empty_slot_ext_def update_cdt_list_def set_cdt_list_def by wpsimp+

crunch possible_switch_to, tcb_sched_action, reschedule_required
  for frozen[wp]: "frozen F T"
  (wp: crunch_wps simp: crunch_simps)

lemma empty_frozen:
  "\<lbrace>\<lambda>s. frozen F T s \<and> part_at F slot = None\<rbrace> empty_slot slot NullCap \<lbrace>\<lambda>_. frozen F T\<rbrace>"
  unfolding empty_slot_def post_cap_deletion_def by (wpsimp wp: set_cap_frozen get_cap_wp)

lemma full_untyped_frozen:
  "\<lbrace>\<lambda>s. frozen F T s \<and> cte_wp_at ((=) c) slot s\<rbrace> set_untyped_cap_as_full c d slot \<lbrace>\<lambda>_. frozen F T\<rbrace>"
  unfolding set_untyped_cap_as_full_def
  apply (wpsimp wp: set_cap_frozen)
  apply (clarsimp simp: cte_wp_at_caps_of_state is_cap_simps)
  apply (drule(1) part_at_slot, simp)
  done

lemma insert_frozen: "\<lbrace>frozen F T and K (\<not> about_memory c)\<rbrace> cap_insert c src dest \<lbrace>\<lambda>_. frozen F T\<rbrace>"
proof (rule hoare_gen_asm)
  assume c: "\<not> about_memory c"
  then have none: "arch_part (Some c) = None" by (cases c) (simp_all add: arch_part_def)
  have links: "\<lbrace>\<lambda>s. frozen F T s \<and> P\<rbrace> update_cdt g \<lbrace>\<lambda>_ s. frozen F T s \<and> P\<rbrace>" for P g
    unfolding update_cdt_def by wpsimp
  have links [wp]: "update_cdt g \<lbrace>frozen F T\<rbrace>" for g
    unfolding update_cdt_def by wpsimp
  show "\<lbrace>frozen F T\<rbrace> cap_insert c src dest \<lbrace>\<lambda>_. frozen F T\<rbrace>"
    unfolding cap_insert_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>d s. frozen F T s \<and> cte_wp_at ((=) d) src s"])
     apply (wpsimp wp: get_cap_wp simp: cte_wp_at_caps_of_state)
    apply (rename_tac sc)
    apply (rule_tac Q'="\<lambda>_ s. frozen F T s \<and> cte_wp_at ((=) sc) src s" in bind_wp_fwd, wpsimp)
    apply (rule_tac Q'="\<lambda>old s. frozen F T s \<and> cte_wp_at ((=) sc) src s \<and> part_at F dest = arch_part (Some old)" in bind_wp_fwd)
     apply (wpsimp wp: get_cap_wp, clarsimp simp: cte_wp_at_caps_of_state part_at_slot)
    apply (rule_tac Q'="\<lambda>_ s. frozen F T s \<and> cte_wp_at ((=) sc) src s \<and> part_at F dest = None" in bind_wp_fwd)
     apply (wpsimp)[1]
    apply (wpsimp wp: set_cap_frozen full_untyped_frozen dxo_wp_weak simp: none split_del: if_split)
    done
qed

lemma word_offs_frozen [wp]: "store_word_offs q x v \<lbrace>frozen F T\<rbrace>"
  unfolding store_word_offs_def by wpsimp

lemma set_mrs_frozen [wp]: "set_mrs t buf msgs \<lbrace>frozen F T\<rbrace>"
  unfolding set_mrs_def
  by (wpsimp wp: mapM_x_wp' set_thread_frozen simp: zipWithM_x_mapM_x split_def split_del: if_split)
     (auto simp: tcb_cnode_map_def)

crunch cancel_all_ipc, cancel_all_signals, unbind_maybe_notification, blocked_cancel_ipc, cancel_signal,
    set_message_info, update_waiting_ntfn, do_nbrecv_failed_transfer, fast_finalise, copy_mrs,
    reply_from_kernel
  for frozen[wp]: "frozen F T"
  (wp: crunch_wps mapM_x_wp' set_thread_frozen simp: crunch_simps tcb_cnode_map_def zipWithM_x_mapM_x split_def)

lemma delete_one_frozen [wp]: "cap_delete_one slot \<lbrace>frozen F T\<rbrace>"
  unfolding cap_delete_one_def
  apply (rule bind_wp_fwd[where Q'="\<lambda>c s. frozen F T s \<and> part_at F slot = arch_part (Some c)"])
   apply (wpsimp wp: get_cap_wp, clarsimp simp: cte_wp_at_caps_of_state part_at_slot)
  apply (rename_tac c, case_tac "\<exists>a. c = ArchObjectCap a")
   apply (clarsimp simp: unless_def when_def, wpsimp)
  apply (rule_tac S="part_at F slot = None" in hoare_gen_asm_spec)
   apply (clarsimp simp: arch_part_def split: cap.splits)
  apply (wpsimp wp: empty_frozen hoare_drop_imps)
  done

crunch cancel_ipc, send_signal, delete_caller_cap, complete_signal
  for frozen[wp]: "frozen F T"
  (wp: crunch_wps thread_set_frozen simp: crunch_simps tcb_cnode_map_def)

lemma receive_signal_frozen [wp]: "receive_signal t cap b \<lbrace>frozen F T\<rbrace>"
  unfolding receive_signal_def by (wpsimp wp: get_simple_ko_wp)

lemma caller_frozen [wp]: "setup_caller_cap q r g \<lbrace>frozen F T\<rbrace>"
  unfolding setup_caller_cap_def by (wpsimp wp: insert_frozen)

context Arch begin

lemma arch_thread_set_frozen [wp]: "arch_thread_set g t \<lbrace>frozen F T\<rbrace>"
  unfolding arch_thread_set_def by (wpsimp wp: set_thread_frozen simp: tcb_cnode_map_def)

lemma set_vcpu_frozen [wp]: "set_vcpu v x \<lbrace>frozen F T\<rbrace>"
  unfolding set_vcpu_def
  apply (wpsimp wp: typed_object_frozen)
  apply (auto simp: memory_part_def a_type_def split: kernel_object.splits arch_kernel_obj.splits if_splits)
  done

lemma kernel_words_frozen [simp]:
  "frozen F T (s\<lparr>arch_state := arch_state s\<lparr>arm_asid_map := a2\<rparr>\<rparr>) = frozen F T s"
  "frozen F T (s\<lparr>arch_state := arch_state s\<lparr>arm_vmid_table := a\<rparr>\<rparr>) = frozen F T s"
  "frozen F T (s\<lparr>arch_state := arch_state s\<lparr>arm_next_vmid := b\<rparr>\<rparr>) = frozen F T s"
  "frozen F T (s\<lparr>arch_state := arch_state s\<lparr>arm_current_vcpu := c\<rparr>\<rparr>) = frozen F T s"
  "frozen F T (s\<lparr>arch_state := arch_state s\<lparr>arm_current_fpu_owner := d\<rparr>\<rparr>) = frozen F T s"
  by (rule frozen_same; simp)+

lemma number_frozen [wp]:
  "\<lbrace>frozen F T and K (\<forall>e. \<exists>e'. f e = Some e' \<and> ap_vspace e' = ap_vspace e)\<rbrace> update_asid_pool_entry f asid \<lbrace>\<lambda>_. frozen F T\<rbrace>"
  unfolding update_asid_pool_entry_def set_asid_pool_def
  apply (wpsimp wp: new_object_frozen get_object_wp)
  apply (clarsimp simp: in_omonad asid_pools_of_ko_at obj_at_def)
  apply (drule(1) frozen_thread)
  apply (clarsimp simp: memory_part_def fun_eq_iff)
  apply (metis option.map(2))
  done

crunch arch_prepare_next_domain, arch_switch_to_thread, arch_switch_to_idle_thread, arch_activate_idle_thread, prepare_thread_delete
  for frozen[wp]: "frozen F T"
  (wp: crunch_wps simp: crunch_simps)

end

lemmas arch_frozen [wp] = Arch.arch_prepare_next_domain_frozen Arch.arch_switch_to_thread_frozen
  Arch.arch_switch_to_idle_thread_frozen Arch.arch_activate_idle_thread_frozen

lemma next_domain_frozen [wp]: "next_domain \<lbrace>frozen F T\<rbrace>"
  unfolding next_domain_def by (wpsimp wp: dxo_wp_weak simp: Let_def)

crunch Schedule_A.schedule, activate_thread, timer_tick, handle_yield, suspend, restart, set_priority
  for frozen[wp]: "frozen F T"
  (wp: crunch_wps dxo_wp_weak simp: crunch_simps)

lemma transfer_frozen [wp]: "do_ipc_transfer q ep b False r \<lbrace>frozen F T\<rbrace>"
  unfolding do_ipc_transfer_def do_normal_transfer_def do_fault_transfer_def transfer_caps_def if_False return_bind transfer_caps_loop.simps
  by (wpsimp wp: hoare_drop_imps)

lemma fault_reply_frozen [wp]: "handle_fault_reply f t l msg \<lbrace>frozen F T\<rbrace>"
  by (cases f; wpsimp simp: AARCH64_A.handle_arch_fault_reply_def)+

section \<open>What the kernel's functions change\<close>

text \<open>
  \<open>layout\<close> is everything here that decides who sees which memory: the tables, the table that each
  address space starts with, and the slots.
\<close>

context Arch begin

type_synonym layout = "ptes_of \<times> (asid \<Rightarrow> obj_ref option) \<times> slots_view"

definition layout :: "det_state \<Rightarrow> layout" where
  "layout s = (ptes_of s, roots s, view s)"

lemma roots_lift:
  fixes f :: "(det_state, 'r) nondet_monad"
  assumes "\<And>P a. f \<lbrace>\<lambda>s. P (vspace_for_asid a s)\<rbrace>"
  shows "f \<lbrace>\<lambda>s. P (roots s)\<rbrace>"
proof (rule validI)
  fix s r s' assume p: "P (roots s)" and step: "(r, s') \<in> fst (f s)"
  have "vspace_for_asid a s' = vspace_for_asid a s" for a by (rule use_valid[OF step assms refl])
  then show "P (roots s')" using p by simp
qed

lemma layout_lift:
  fixes f :: "(det_state, 'r) nondet_monad"
  assumes "\<And>P. f \<lbrace>\<lambda>s. P (ptes_of s)\<rbrace>" "\<And>P a. f \<lbrace>\<lambda>s. P (vspace_for_asid a s)\<rbrace>" "\<And>P. f \<lbrace>\<lambda>s. P (view s)\<rbrace>"
  shows "f \<lbrace>\<lambda>s. P (layout s)\<rbrace>"
proof (rule validI)
  fix s r s' assume p: "P (layout s)" and step: "(r, s') \<in> fst (f s)"
  have "ptes_of s' = ptes_of s" by (rule use_valid[OF step assms(1) refl])
  moreover have "roots s' = roots s" by (rule use_valid[OF step roots_lift[OF assms(2)] refl])
  moreover have "view s' = view s" by (rule use_valid[OF step assms(3) refl])
  ultimately show "P (layout s')" using p by (simp add: layout_def)
qed

text \<open>The entry in every table after \<open>store_pte\<close>.\<close>

lemma store_changes:
  "\<lbrace>\<lambda>s. ptes_of s = ptes \<and> roots s = rs \<and> Q (view s)\<rbrace> store_pte t p pte
   \<lbrace>\<lambda>_ s. ptes_of s = ptes (t, p \<mapsto> pte) \<and> roots s = rs \<and> Q (view s)\<rbrace>"
  apply (rule hoare_weaken_pre)
   apply (rule hoare_vcg_conj_lift[OF store_pte_ptes_of_full[where P="\<lambda>x. x = ptes (t, p \<mapsto> pte)"]
        hoare_vcg_conj_lift[OF roots_lift[OF store_pte_vspace_for_asid] page_views(2)]])
  apply simp
  done

lemma flush_keeps:
  "do_machine_op m \<lbrace>\<lambda>s. ptes_of s = ptes \<and> roots s = rs \<and> Q (view s)\<rbrace>"
  "invalidate_tlb_by_asid_va a v \<lbrace>\<lambda>s. ptes_of s = ptes \<and> roots s = rs \<and> Q (view s)\<rbrace>"
  by (rule hoare_vcg_conj_lift, wp, rule hoare_vcg_conj_lift, rule roots_lift, wp, wp)+

lemma set_cap_changes:
  "\<lbrace>\<lambda>s. ptes_of s = ptes \<and> roots s = rs \<and> view s = v\<rbrace> set_cap c slot
   \<lbrace>\<lambda>_ s. ptes_of s = ptes \<and> roots s = rs \<and> view s = ((fst v)(slot \<mapsto> c), snd v)\<rbrace>"
  apply (rule hoare_weaken_pre)
   apply (rule hoare_vcg_conj_lift, wp, rule hoare_vcg_conj_lift, rule roots_lift, wp,
      rule set_cap_view[where Q="\<lambda>w. w = ((fst v)(slot \<mapsto> c), snd v)"])
  apply (auto simp: view_def)
  done

text \<open>A request to map writes one entry and notes the place in the capability.\<close>

lemma map_changes:
  "\<lbrace>\<lambda>s. ptes_of s = ptes \<and> roots s = rs \<and> view s = v\<rbrace> perform_pg_inv_map cap slot pte p level
   \<lbrace>\<lambda>_ s. ptes_of s = ptes (level_type level, p \<mapsto> pte) \<and> roots s = rs
      \<and> view s = ((fst v)(slot \<mapsto> ArchObjectCap cap), snd v)\<rbrace>"
  unfolding perform_pg_inv_map_def fun_app_def
  apply (rule bind_wp_fwd, rule get_pte_inv)
  apply (rule bind_wp_fwd, rule set_cap_changes)
  apply (simp only: K_bind_def)?
  apply (rule bind_wp_fwd, rule store_changes[where Q="\<lambda>w. w = ((fst v)(slot \<mapsto> ArchObjectCap cap), snd v)"])
  apply (simp only: K_bind_def)?
  apply (rule bind_wp_fwd, rule flush_keeps(1)[where Q="\<lambda>w. w = ((fst v)(slot \<mapsto> ArchObjectCap cap), snd v)"])
  apply (wpsimp wp: flush_keeps(2)[where Q="\<lambda>w. w = ((fst v)(slot \<mapsto> ArchObjectCap cap), snd v)"])
  done

text \<open>
  A request to unmap empties one entry, if it leads to the page \<open>q\<close>, and otherwise leaves every
  table as it was.
\<close>

definition unmapped :: "vmpage_size \<Rightarrow> asid \<Rightarrow> vspace_ref \<Rightarrow> obj_ref \<Rightarrow> (asid \<Rightarrow> obj_ref option) \<Rightarrow> ptes_of \<Rightarrow> ptes_of \<Rightarrow> bool" where
  "unmapped sz a va q rs ptes ptes' \<longleftrightarrow>
     (\<exists>pt level p pte. rs a = Some pt \<and> pt_lookup_slot pt va ptes = Some (level, p) \<and> pt_bits_left level = pageBitsForSize sz
        \<and> ptes (level_type level) p = Some pte \<and> is_PagePTE pte \<and> pptr_from_pte pte = q
        \<and> ptes' = ptes (level_type level, p \<mapsto> InvalidPTE))
   \<or> \<not> (\<exists>pt level p pte. rs a = Some pt \<and> pt_lookup_slot pt va ptes = Some (level, p) \<and> pt_bits_left level = pageBitsForSize sz
        \<and> ptes (level_type level) p = Some pte \<and> is_PagePTE pte \<and> pptr_from_pte pte = q) \<and> ptes' = ptes"

lemma unmap_store:
  assumes "rs a = Some pt" "pt_lookup_slot pt va ptes = Some (level, p)" "pt_bits_left level = pageBitsForSize sz"
    "ptes (level_type level) p = Some pte" "is_PagePTE pte" "pptr_from_pte pte = q"
  shows "\<lbrace>\<lambda>s. ptes_of s = ptes \<and> roots s = rs \<and> view s = v\<rbrace> store_pte (level_type level) p InvalidPTE
   \<lbrace>\<lambda>_ s. unmapped sz a va q rs ptes (ptes_of s) \<and> roots s = rs \<and> view s = v\<rbrace>"
  apply (rule hoare_strengthen_post[OF store_changes[where ptes=ptes and rs=rs and Q="\<lambda>w. w = v"]])
  using assms by (auto simp: unmapped_def)

lemma unmapped_keeps:
  "do_machine_op m \<lbrace>\<lambda>s. unmapped sz a va q rs ptes (ptes_of s) \<and> roots s = rs \<and> view s = v\<rbrace>"
  "invalidate_tlb_by_asid_va b w \<lbrace>\<lambda>s. unmapped sz a va q rs ptes (ptes_of s) \<and> roots s = rs \<and> view s = v\<rbrace>"
  by (rule hoare_vcg_conj_lift, wp, rule hoare_vcg_conj_lift, rule roots_lift, wp, wp)+

lemma unmap_page_changes:
  "\<lbrace>\<lambda>s. ptes_of s = ptes \<and> roots s = rs \<and> view s = v\<rbrace> unmap_page sz a va q
   \<lbrace>\<lambda>_ s. unmapped sz a va q rs ptes (ptes_of s) \<and> roots s = rs \<and> view s = v\<rbrace>"
proof -
  let ?I = "\<lambda>s. ptes_of s = ptes \<and> roots s = rs \<and> view s = v"
  let ?R = "\<lambda>s. unmapped sz a va q rs ptes (ptes_of s) \<and> roots s = rs \<and> view s = v"
  let ?L = "\<lambda>level p. \<exists>pt. rs a = Some pt \<and> pt_lookup_slot pt va ptes = Some (level, p)"
  have "\<lbrace>?I\<rbrace> unmap_page sz a va q \<lbrace>\<lambda>_. ?R\<rbrace>"
    unfolding unmap_page_def fun_app_def K_bind_def
    apply (rule catch_wp[where E="\<lambda>_. ?R"])
     apply (wpsimp)[1]
    apply (rule bindE_wp_fwd[where Q'="\<lambda>pt s. ?I s \<and> rs a = Some pt"])
     apply (rule hoare_weaken_preE, rule find_vspace_for_asid_wp, clarsimp simp: unmapped_def)
    apply (rule bindE_wp_fwd[where Q'="\<lambda>x s. ?I s \<and> ?L (fst x) (snd x)"])
     apply (wpsimp simp: split_def; fastforce)[1]
    apply (simp only: prod.case_eq_if)
    apply (rename_tac pt x)
    apply (rule_tac Q'="\<lambda>_ s. ?I s \<and> ?L (fst x) (snd x) \<and> pt_bits_left (fst x) = pageBitsForSize sz" in bindE_wp_fwd)
     apply (wpsimp, auto simp: unmapped_def)[1]
    apply (rule_tac Q'="\<lambda>pte s. ?I s \<and> ?L (fst x) (snd x) \<and> pt_bits_left (fst x) = pageBitsForSize sz
        \<and> ptes (level_type (fst x)) (snd x) = Some pte" in bindE_wp_fwd)
     apply (rule liftE_wp, rule hoare_weaken_pre, rule gets_map_wp, fastforce)
    apply (rename_tac u pte)
    apply (rule_tac Q'="\<lambda>_ s. ?I s \<and> ?L (fst x) (snd x) \<and> pt_bits_left (fst x) = pageBitsForSize sz
        \<and> ptes (level_type (fst x)) (snd x) = Some pte \<and> is_PagePTE pte \<and> pptr_from_pte pte = q" in bindE_wp_fwd)
     apply (wpsimp, auto simp: unmapped_def)[1]
    apply (rule bindE_wp_fwd[where Q'="\<lambda>_. ?R"])
     apply (rule hoare_assume_preE, clarsimp)
     apply (rule unmap_store; simp)
    apply (rule bindE_wp_fwd[where Q'="\<lambda>_. ?R"])
     apply (rule liftE_wp, rule unmapped_keeps)
    apply (rule liftE_wp, rule unmapped_keeps)
    done
  then show ?thesis .
qed

end

section \<open>From the message to the answer\<close>

context Arch begin

text \<open>The kernel's paths around a request leave the layout alone.\<close>

lemma around_layout:
  "set_thread_state t x \<lbrace>\<lambda>s. Q (layout s)\<rbrace>" "reply_from_kernel t y \<lbrace>\<lambda>s. Q (layout s)\<rbrace>"
  "Schedule_A.schedule \<lbrace>\<lambda>s. Q (layout s)\<rbrace>" "activate_thread \<lbrace>\<lambda>s. Q (layout s)\<rbrace>"
  by (rule layout_lift; (rule frozen_tables)?; wpsimp)+

lemma page_states: "perform_page_invocation i \<lbrace>\<lambda>s. P (states s)\<rbrace>"
  by (rule states_lift_simple; wp)

text \<open>
  A request to map or unmap is carried out without interruption. \<open>Eff\<close> says what a request does
  to the layout, for each request that the kernel can find in the message.
\<close>

lemma page_call_handled:
  fixes Eff :: "layout \<Rightarrow> bool" and st :: det_state
  defines "t \<equiv> cur_thread st"
  assumes finds: "finds_capabilities st"
    and only: "\<And>j. asks st j \<Longrightarrow> \<exists>i. j = InvokeArchObject (InvokePage i) \<and> Good i"
    and refuses: "\<And>info ptr found. \<not> refusable \<Longrightarrow> message info ptr st \<Longrightarrow> (Inr found, st) \<in> fst (look_up t info ptr st)
      \<Longrightarrow> \<lbrace>\<lambda>s. s = st\<rbrace> decode t info ptr found \<lbrace>\<lambda>_ _. True\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    and perform: "\<And>i. Good i \<Longrightarrow> \<lbrace>\<lambda>s. layout s = layout st\<rbrace> perform_page_invocation i \<lbrace>\<lambda>r s. r = [] \<and> Eff (layout s)\<rbrace>"
    and running: "ct_running st"
  shows "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event (SyscallEvent SysCall)
    \<lbrace>\<lambda>_ s. states s t = Some Structures_A.Running
       \<and> (answered t 0 s \<and> Eff (layout s) \<or> refusable \<and> \<not> answered t 0 s \<and> layout s = layout st)\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof -
  let ?Done = "\<lambda>s. states s t = Some Structures_A.Running
       \<and> (answered t 0 s \<and> Eff (layout s) \<or> refusable \<and> \<not> answered t 0 s \<and> layout s = layout st)"
  let ?good = "\<lambda>j. \<exists>i. j = InvokeArchObject (InvokePage i) \<and> Good i"
  have now: "states st t = Some Structures_A.Running" using running by (auto simp: ct_in_state_def states_st t_def)
  have refuse: "\<lbrace>\<lambda>s. s = st \<and> refusable\<rbrace> reply_from_kernel t (msg_from_syscall_error err) \<lbrace>\<lambda>_. ?Done\<rbrace>" for err
    by (rule hoare_strengthen_post[OF hoare_weaken_pre[OF hoare_vcg_conj_lift[OF refusal_answers
          hoare_vcg_conj_lift[OF around_layout(2)[where Q="\<lambda>v. v = layout st \<and> refusable"] reply_states[where P="\<lambda>f. f t = Some Structures_A.Running"]]]]])
       (use now in auto)
  have ready: "\<lbrace>\<lambda>s. s = st\<rbrace> set_thread_state t Structures_A.Restart
      \<lbrace>\<lambda>_ s. layout s = layout st \<and> states s t = Some Structures_A.Restart\<rbrace>"
    by (rule hoare_weaken_pre, rule hoare_vcg_conj_lift[OF around_layout(1) set_state]) simp
  have work: "\<lbrace>\<lambda>s. layout s = layout st \<and> states s t = Some Structures_A.Restart\<rbrace>
      perform_invocation True True (InvokeArchObject (InvokePage i))
      \<lbrace>\<lambda>r s. r = [] \<and> Eff (layout s) \<and> states s t = Some Structures_A.Restart\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>" if "Good i" for i
    unfolding perform_invocation.simps arch_perform_invocation_def fun_app_def arch_invocation.case
    apply (rule liftE_wp)
    apply (rule hoare_strengthen_post, rule hoare_vcg_conj_lift[OF perform[OF that] page_states])
    apply simp
    done
  have finished: "\<lbrace>\<lambda>s. Eff (layout s) \<and> states s t = Some Structures_A.Restart\<rbrace>
      do state \<leftarrow> get_thread_state t;
         case state of
               Structures_A.Restart \<Rightarrow> do
                   when True $ reply_from_kernel t (0, []);
                   set_thread_state t Structures_A.Running
               od
             | _ \<Rightarrow> return ()
      od \<lbrace>\<lambda>_. ?Done\<rbrace>"
  proof -
    have tell: "\<lbrace>\<lambda>s. Eff (layout s)\<rbrace> reply_from_kernel t (0, []) \<lbrace>\<lambda>_ s. answered t 0 s \<and> Eff (layout s)\<rbrace>"
      by (rule hoare_weaken_pre[OF hoare_vcg_conj_lift[OF reply_answers around_layout(2)[where Q=Eff]]]) simp
    have go: "\<lbrace>\<lambda>s. answered t 0 s \<and> Eff (layout s)\<rbrace> set_thread_state t Structures_A.Running \<lbrace>\<lambda>_. ?Done\<rbrace>"
      by (rule hoare_strengthen_post[OF hoare_weaken_pre[OF hoare_vcg_conj_lift[OF answer_lift[OF set_thread_state_registers]
            hoare_vcg_conj_lift[OF around_layout(1)[where Q=Eff] set_state[where P="\<lambda>f. f t = Some Structures_A.Running"]]]]]) auto
    show ?thesis
      apply (rule bind_wp[OF _ gts_sp])
      apply (rename_tac y, case_tac "y = Structures_A.Restart")
       prefer 2
       apply (rule hoare_pre_cont[THEN hoare_weaken_pre], clarsimp simp: states_st)
      apply (simp add: when_def)
      apply (rule hoare_weaken_pre, rule bind_wp_fwd[OF tell], (simp only: K_bind_def)?, rule go, simp)
      done
  qed
  have carry_out: "\<lbrace>\<lambda>s. s = st\<rbrace>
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
       odE \<lbrace>\<lambda>_. ?Done\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>" if "?good j" for j
  proof -
    from that obtain i where i: "j = InvokeArchObject (InvokePage i)" "Good i" by blast
    show ?thesis unfolding i(1)
      apply (rule bindE_wp_fwd, subst fun_app_def, rule without_preemption_wp, rule ready)
      apply (simp only: K_bind_def)
      apply (rule bindE_wp_fwd, rule work[OF i(2)])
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
       odE) \<lbrace>\<lambda>_. ?Done\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    if m: "message info ptr st" for info ptr
  proof (rule syscall_valid[where P_flt="\<lambda>_ _. False" and P_err="\<lambda>_ s. s = st \<and> refusable"
          and P_no_err="\<lambda>j s. s = st \<and> ?good j"
          and P_no_flt="\<lambda>found s. s = st \<and> (Inr found, st) \<in> fst (look_up t info ptr st)"])
    show "\<lbrace>\<lambda>s. s = st \<and> refusable\<rbrace> when True $ reply_from_kernel t $ msg_from_syscall_error err \<lbrace>\<lambda>_. ?Done\<rbrace>" for err
      by (simp only: when_def if_True fun_app_def, rule refuse)
    show "\<lbrace>\<lambda>s. s = st \<and> (Inr found, st) \<in> fst (look_up t info ptr st)\<rbrace>
        decode t info ptr found \<lbrace>\<lambda>j s. s = st \<and> ?good j\<rbrace>, \<lbrace>\<lambda>_ s. s = st \<and> refusable\<rbrace>" for found
    proof (rule known(2))
      assume f: "(Inr found, st) \<in> fst (look_up t info ptr st)"
      have a: "\<lbrace>\<lambda>s. s = st\<rbrace> decode t info ptr found
          \<lbrace>\<lambda>j s. (j, s) \<in> {(j, s). s = st \<and> asks st j}\<rbrace>, \<lbrace>\<lambda>_ s. s = st\<rbrace>"
        by (rule hoare_strengthen_postE[OF hoare_weaken_preE[OF remember_both[where st=st, OF decode_inv hoareE_R_TrueI[where P=\<top>]]]])
           (use m f in \<open>unfold asks_def t_def, blast+\<close>)
      show "\<lbrace>\<lambda>s. s = st\<rbrace> decode t info ptr found \<lbrace>\<lambda>j s. s = st \<and> ?good j\<rbrace>, \<lbrace>\<lambda>_ s. s = st \<and> refusable\<rbrace>"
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
        \<lbrace>\<lambda>found s. s = st \<and> (Inr found, st) \<in> fst (look_up t info ptr st)\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
      by (rule hoare_weaken_preE[OF hoare_strengthen_postE[OF remember_both[OF look_up_inv hoareE_R_TrueI[where P=\<top>]]]])
         (use m finds in \<open>auto simp: finds_capabilities_def t_def\<close>)
    show "\<lbrace>\<lambda>s. s = st \<and> ?good j\<rbrace>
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
       odE \<lbrace>\<lambda>_. ?Done\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>" for j
      by (rule known(2)) (rule carry_out)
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

lemma page_call_done:
  fixes st :: det_state
  assumes handled: "\<lbrace>\<lambda>s. s = st\<rbrace> handle_event ev
      \<lbrace>\<lambda>_ s. states s t = Some Structures_A.Running
         \<and> (answered t 0 s \<and> Eff (layout s) \<or> refusable \<and> \<not> answered t 0 s \<and> layout s = layout st)\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    and step: "(r, s) \<in> fst (call_kernel ev st)"
  shows "answered t 0 s \<and> Eff (layout s) \<or> refusable \<and> \<not> answered t 0 s \<and> layout s = layout st"
proof -
  let ?Fin = "\<lambda>r v. (\<exists>f. r = Some f \<and> f AARCH64_A.msg_info_register = 0) \<and> Eff v
      \<or> refusable \<and> \<not> (\<exists>f. r = Some f \<and> f AARCH64_A.msg_info_register = 0) \<and> v = layout st"
  let ?Done = "\<lambda>s. states s t = Some Structures_A.Running \<and> ?Fin (registers_in t s) (layout s)"
  have choose: "\<lbrace>?Done\<rbrace> Schedule_A.schedule \<lbrace>\<lambda>_. ?Done\<rbrace>"
  proof (rule validI)
    fix s r s' assume p: "?Done s" and step: "(r, s') \<in> fst (Schedule_A.schedule s)"
    have "states s' = states s" by (rule use_valid[OF step schedule_states refl])
    moreover have "registers_in t s' = registers_in t s" by (rule use_valid[OF step schedule_its_registers refl])
    moreover have "layout s' = layout s" by (rule use_valid[OF step around_layout(3) refl])
    ultimately show "?Done s'" using p by simp
  qed
  have run: "\<lbrace>?Done\<rbrace> activate_thread \<lbrace>\<lambda>_ s. ?Fin (registers_in t s) (layout s)\<rbrace>"
  proof (rule validI)
    fix s r s' assume d: "?Done s" and step: "(r, s') \<in> fst (activate_thread s)"
    have "layout s' = layout s" by (rule use_valid[OF step around_layout(4) refl])
    moreover have "registers_in t s' = registers_in t s"
      by (rule use_valid[OF step activate_running[where P="\<lambda>x. x = registers_in t s" and t=t]]) (use d in simp)
    ultimately show "?Fin (registers_in t s') (layout s')" using d by simp
  qed
  have "\<lbrace>\<lambda>s. s = st\<rbrace> call_kernel ev \<lbrace>\<lambda>_ s. ?Fin (registers_in t s) (layout s)\<rbrace>"
    unfolding call_kernel_def
    apply (rule bind_wp_fwd[where Q'="\<lambda>_. ?Done"])
     apply (rule validE_valid, rule handleE_wp[where F="\<lambda>_ _. False"], simp)
     apply (rule hoare_strengthen_postE[OF handled]; simp add: answered_def)
    apply (simp only: K_bind_def)
    apply (rule bind_wp_fwd, rule choose)
    apply (rule run)
    done
  from use_valid[OF step this refl] show ?thesis by (simp add: answered_def)
qed

end

section \<open>One call to map or unmap\<close>

context Arch begin

text \<open>\<open>same_page\<close>: two addresses in one page of the size \<open>sz\<close>.\<close>

definition same_page :: "vmpage_size \<Rightarrow> vspace_ref \<Rightarrow> vspace_ref \<Rightarrow> bool" where
  "same_page sz va va' \<longleftrightarrow> va && ~~ mask (pageBitsForSize sz) = va' && ~~ mask (pageBitsForSize sz)"

text \<open>The request that the kernel makes of the monitor's call to map.\<close>

lemma checked: "\<lbrace>\<lambda>s. P \<longrightarrow> Q () s\<rbrace> if P then returnOk () else throwError e \<lbrace>Q\<rbrace>, -"
  by (cases P; wpsimp)

lemma map_decodes:
  assumes cap: "cap = ArchObjectCap (FrameCap q R sz dev m)"
  shows "decodes_to (Map f space va rights attributes) cap slot look st
    (\<lambda>i. \<exists>pt asid x level p attrs. i = InvokeArchObject (InvokePage (PageMap (FrameCap q R sz dev (Some (asid, va))) slot
          (PagePTE (addrFromPPtr q) (sz = ARMSmallPage) attrs (mask_vm_rights R (data_to_rights rights)), p, level)))
       \<and> fst (look space) = ArchObjectCap (PageTableCap pt VSRootPT_T (Some (asid, x)))
       \<and> roots st asid = Some pt \<and> pt_lookup_slot pt va (ptes_of st) = Some (level, p)
       \<and> pt_bits_left level = pageBitsForSize sz \<and> is_aligned va (pageBitsForSize sz)
       \<and> (m = None \<and> va + mask (pageBitsForSize sz) \<le> user_vtop \<or> m = Some (asid, va)))"
    (is "decodes_to _ _ _ _ _ ?Good")
proof (intro allI impI, elim conjE)
  fix args :: "machine_word list" and extra ptr
  assume args: "args = snd (snd (snd (sends (Map f space va rights attributes))))
      \<or> args = take 4 (snd (snd (snd (sends (Map f space va rights attributes)))))"
    and extra: "extra = map look (fst (snd (snd (sends (Map f space va rights attributes))))) \<or> extra = []"
  have a: "args = [va, rights, attributes]" using args by auto
  have none: "\<lbrace>P\<rbrace> throwError e \<lbrace>Q\<rbrace>, -" for P e Q by (rule throwError_R')
  show "\<lbrace>\<lambda>s. s = st\<rbrace> decode_invocation (fst (snd (sends (Map f space va rights attributes)))) args ptr slot cap extra
      \<lbrace>\<lambda>i _. ?Good i\<rbrace>, -"
  proof (cases "extra = []")
    case True
    then show ?thesis
      by (simp add: a cap decode_simps arch_decode_invocation_def decode_frame_invocation_def decode_fr_inv_map_def none)
  next
    case False
    then have e: "extra = [look space]" using extra by auto
    show ?thesis
    proof (cases "\<exists>pt asid x. fst (look space) = ArchObjectCap (PageTableCap pt VSRootPT_T (Some (asid, x)))")
      case False
      then have "check_vspace_root (fst (look space)) 1 = (throwError (InvalidCapability 1) :: (obj_ref \<times> asid, det_ext) se_monad)"
        by (auto simp: check_vspace_root_def split: cap.splits arch_cap.splits pt_type.splits option.splits)
      then show ?thesis
        by (simp add: a e cap decode_simps arch_decode_invocation_def decode_frame_invocation_def decode_fr_inv_map_def Let_def none)
    next
      case True
      then obtain pt asid x where s: "fst (look space) = ArchObjectCap (PageTableCap pt VSRootPT_T (Some (asid, x)))" by blast
      show ?thesis
        apply (simp add: a e cap decode_simps arch_decode_invocation_def decode_frame_invocation_def decode_fr_inv_map_def Let_def
            s check_vspace_root_def make_user_pte_def check_vp_alignment_def split del: if_split)
        apply (wpsimp wp: whenE_throwError_wp checked find_vspace_for_asid_wp simp: lookup_error_on_failure_def)
        apply (auto simp: is_aligned_mask)
        done
    qed
  qed
qed

lemma unmap_decodes:
  assumes cap: "cap = ArchObjectCap (FrameCap q R sz dev m)"
  shows "decodes_to (Unmap f) cap slot look st (\<lambda>i. i = InvokeArchObject (InvokePage (PageUnmap (FrameCap q R sz dev m) slot)))"
    and "\<lbrace>\<lambda>s. s = st\<rbrace> decode_invocation 41 args ptr slot cap extra \<lbrace>\<lambda>_ _. True\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
proof -
  have "decode_invocation 41 args ptr slot cap extra = (returnOk (InvokeArchObject (InvokePage (PageUnmap (FrameCap q R sz dev m) slot))) :: (_, det_ext) se_monad)"
    for args ptr extra
    by (simp add: cap decode_simps arch_decode_invocation_def decode_frame_invocation_def)
  then show "decodes_to (Unmap f) cap slot look st (\<lambda>i. i = InvokeArchObject (InvokePage (PageUnmap (FrameCap q R sz dev m) slot)))"
    and "\<lbrace>\<lambda>s. s = st\<rbrace> decode_invocation 41 args ptr slot cap extra \<lbrace>\<lambda>_ _. True\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    by (simp_all add: pure_result) (wpsimp)
qed

text \<open>What the monitor's call to unmap leaves of a view: the page of the frame is gone.\<close>

definition leads_to :: "page option \<Rightarrow> obj_ref \<Rightarrow> vmpage_size \<Rightarrow> bool" where
  "leads_to info q sz \<longleftrightarrow> (\<exists>attrs R. info = Some (addrFromPPtr q, pageBitsForSize sz, attrs, R))"

definition without_page :: "obj_ref \<Rightarrow> vmpage_size \<Rightarrow> (asid \<times> vspace_ref) option
    \<Rightarrow> (asid \<Rightarrow> vspace_ref \<Rightarrow> page option) \<Rightarrow> asid \<Rightarrow> vspace_ref \<Rightarrow> page option" where
  "without_page q sz m f = (\<lambda>a x. if (\<exists>va. m = Some (a, va) \<and> same_page sz x va \<and> leads_to (f a va) q sz) then None else f a x)"

lemma unmapped_shown:
  assumes inv: "invs st" and va: "va \<in> user_region"
    and u: "unmapped sz a va q (roots st) (ptes_of st) ptes'"
  shows "shown ptes' (roots st) = without_page q sz (Some (a, va)) (space_shows st)"
proof -
  let ?there = "\<lambda>pt level p pte. roots st a = Some pt \<and> pt_lookup_slot pt va (ptes_of st) = Some (level, p)
      \<and> pt_bits_left level = pageBitsForSize sz
      \<and> ptes_of st (level_type level) p = Some pte \<and> is_PagePTE pte \<and> pptr_from_pte pte = q"
  have there: "leads_to (space_shows st a va) q sz \<longleftrightarrow> (\<exists>pt level p pte. ?there pt level p pte)"
  proof
    assume "leads_to (space_shows st a va) q sz"
    then obtain pt level p pte attrs R where t: "roots st a = Some pt" "pt_lookup_slot pt va (ptes_of st) = Some (level, p)"
        "ptes_of st (level_type level) p = Some pte" "pte_info level pte = Some (addrFromPPtr q, pageBitsForSize sz, attrs, R)"
      unfolding leads_to_def shown_def page_at_def by (auto split: option.splits if_splits)
    from t(4) have "pt_bits_left level = pageBitsForSize sz" "is_PagePTE pte" "pptr_from_pte pte = q"
      by (cases pte; auto simp: pte_info_def)+
    then show "\<exists>pt level p pte. ?there pt level p pte" using t(1-3) by blast
  next
    assume "\<exists>pt level p pte. ?there pt level p pte"
    then obtain pt level p pte where t: "?there pt level p pte" by blast
    then obtain paddr small attrs R where pte: "pte = PagePTE paddr small attrs R" by (cases pte) auto
    then have "paddr = addrFromPPtr q" using t by (auto simp: pptr_from_pte_def pte_base_addr_def)
    then show "leads_to (space_shows st a va) q sz"
      using t pte va by (auto simp: leads_to_def shown_def page_at_def pte_info_def)
  qed
  show ?thesis
  proof (cases "\<exists>pt level p pte. ?there pt level p pte")
    case True
    then obtain pt level p pte where t: "?there pt level p pte" "ptes' = (ptes_of st) (level_type level, p \<mapsto> InvalidPTE)"
      using u unfolding unmapped_def by blast
    have same: "same_place level x va \<longleftrightarrow> same_page sz x va" for x using t(1) by (simp add: same_place_def same_page_def)
    from t(1) have r: "vspace_for_asid a st = Some pt" and l: "pt_lookup_slot pt va (ptes_of st) = Some (level, p)" by blast+
    show ?thesis
      apply (rule ext, rule ext)
      apply (simp only: t(2))
      apply (subst entry_shown[OF inv r va l], simp)
      apply (use there True in \<open>auto simp: same without_page_def pte_info_def\<close>)
      done
  next
    case False
    then have e: "ptes' = ptes_of st" using u unfolding unmapped_def by blast
    show ?thesis using False there unfolding e by (auto simp: without_page_def fun_eq_iff)
  qed
qed

end

context Arch begin

lemma layout_simps [simp]:
  "fst (layout s) = ptes_of s" "fst (snd (layout s)) = roots s" "snd (snd (layout s)) = view s"
  by (simp_all add: layout_def)

lemma same_layout:
  assumes "layout s = layout st"
  shows "ptes_of s = ptes_of st" "roots s = roots st" "view s = view st" "space_shows s = space_shows st"
proof -
  show p: "ptes_of s = ptes_of st" using arg_cong[OF assms, of fst] by simp
  show r: "roots s = roots st" using arg_cong[OF assms, of "\<lambda>l. fst (snd l)"] by simp
  show "view s = view st" using arg_cong[OF assms, of "\<lambda>l. snd (snd l)"] by simp
  show "space_shows s = space_shows st" by (simp only: p r)
qed

text \<open>What the monitor's call to map adds to a view.\<close>

definition with_page :: "asid \<Rightarrow> vspace_ref \<Rightarrow> vmpage_size \<Rightarrow> page
    \<Rightarrow> (asid \<Rightarrow> vspace_ref \<Rightarrow> page option) \<Rightarrow> asid \<Rightarrow> vspace_ref \<Rightarrow> page option" where
  "with_page a va sz info f = (\<lambda>a' x. if a' = a \<and> same_page sz x va then Some info else f a' x)"

context
  fixes aag :: "'a PAS" and U :: "'a set" and use :: "cptr \<Rightarrow> slot_use" and cn :: obj_ref and bits :: nat
    and mt :: obj_ref and st :: det_state and c :: kernel_call and r s and u and q R sz dev m f
  assumes u: "u \<in> U" and run: "may_run aag U st" and plan: "on_plan aag U use cn bits mt st"
    and step: "(r, s) \<in> fst (call_kernel (call_event c) st)" and running: "ct_running st" "cur_thread st = mt"
    and vcpu: "no_vcpu_active (arch_state st)" and call: "listed use c" "carries c st"
    and frame: "caps_of_state st (cn, place bits f) = Some (ArchObjectCap (FrameCap q R sz dev m))"
begin

private lemmas now = entry_facts[OF u run plan step running vcpu call]

lemma frame_facts:
  "m = Some (a, va) \<Longrightarrow> va \<in> user_region \<and> is_aligned va (pageBitsForSize sz)" "is_aligned q (pageBitsForSize sz)"
proof -
  have "valid_cap (ArchObjectCap (FrameCap q R sz dev m)) st" by (rule caps_of_state_valid[OF now(2) frame])
  then show "m = Some (a, va) \<Longrightarrow> va \<in> user_region \<and> is_aligned va (pageBitsForSize sz)" "is_aligned q (pageBitsForSize sz)"
    by (auto simp: valid_cap_def cap_aligned_def wellformed_mapdata_def vmsz_aligned_def)
qed

theorem map_call:
  assumes c: "c = Map f space va rights attributes"
  shows "answered mt 0 s \<and> (\<exists>pt a x attrs.
        caps_of_state st (cn, place bits space) = Some (ArchObjectCap (PageTableCap pt VSRootPT_T (Some (a, x))))
      \<and> roots st a = Some pt \<and> va \<in> user_region \<and> (m = None \<or> m = Some (a, va)) \<and> roots s = roots st
      \<and> space_shows s = with_page a va sz (addrFromPPtr q, pageBitsForSize sz, attrs, mask_vm_rights R (data_to_rights rights))
          (space_shows st)
      \<and> view s = ((fst (view st))((cn, place bits f) \<mapsto> ArchObjectCap (FrameCap q R sz dev (Some (a, va)))), snd (view st)))
    \<or> \<not> answered mt 0 s \<and> layout s = layout st"
proof -
  let ?slot = "(cn, place bits f)" and ?R = "mask_vm_rights R (data_to_rights rights)"
  let ?Good = "\<lambda>i. \<exists>pt asid x level p attrs. i = PageMap (FrameCap q R sz dev (Some (asid, va))) ?slot
          (PagePTE (addrFromPPtr q) (sz = ARMSmallPage) attrs ?R, p, level)
       \<and> fst (found_at st cn bits space) = ArchObjectCap (PageTableCap pt VSRootPT_T (Some (asid, x)))
       \<and> roots st asid = Some pt \<and> pt_lookup_slot pt va (ptes_of st) = Some (level, p)
       \<and> pt_bits_left level = pageBitsForSize sz \<and> is_aligned va (pageBitsForSize sz)
       \<and> (m = None \<and> va + mask (pageBitsForSize sz) \<le> user_vtop \<or> m = Some (asid, va))"
  let ?Eff = "\<lambda>l. \<exists>pt a x attrs. fst (found_at st cn bits space) = ArchObjectCap (PageTableCap pt VSRootPT_T (Some (a, x)))
      \<and> roots st a = Some pt \<and> va \<in> user_region \<and> (m = None \<or> m = Some (a, va)) \<and> fst (snd l) = roots st
      \<and> shown (fst l) (fst (snd l)) = with_page a va sz (addrFromPPtr q, pageBitsForSize sz, attrs, ?R) (space_shows st)
      \<and> snd (snd l) = ((fst (view st))(?slot \<mapsto> ArchObjectCap (FrameCap q R sz dev (Some (a, va)))), snd (view st))"
  have cap: "caps_of_state st (cn, place bits (fst (sends c))) = Some (ArchObjectCap (FrameCap q R sz dev m))"
    using frame by (simp add: c)
  have dec: "decodes_to c (ArchObjectCap (FrameCap q R sz dev m)) (cn, place bits (fst (sends c))) (found_at st cn bits) st
      (\<lambda>j. \<exists>i. j = InvokeArchObject (InvokePage i) \<and> ?Good i)"
  proof (intro allI impI)
    fix args extra ptr
    assume a: "(args = snd (snd (snd (sends c))) \<or> args = take 4 (snd (snd (snd (sends c)))))
     \<and> (extra = map (found_at st cn bits) (fst (snd (snd (sends c)))) \<or> extra = [])"
    show "\<lbrace>\<lambda>s. s = st\<rbrace> decode_invocation (fst (snd (sends c))) args ptr (cn, place bits (fst (sends c)))
        (ArchObjectCap (FrameCap q R sz dev m)) extra \<lbrace>\<lambda>j _. \<exists>i. j = InvokeArchObject (InvokePage i) \<and> ?Good i\<rbrace>, -"
      unfolding c
      by (rule hoare_strengthen_postE_R[OF map_decodes[OF refl, rule_format, OF a[unfolded c]]]) auto
  qed
  have plan': "c \<noteq> Yield" "has_message c" by (simp_all add: c has_message_def)
  note asked = asks_what_decodes[OF now(6) call plan'(2,1) now(7) cap dec]
  have perform: "\<lbrace>\<lambda>s. layout s = layout st\<rbrace> perform_page_invocation i \<lbrace>\<lambda>r s. r = [] \<and> ?Eff (layout s)\<rbrace>" if "?Good i" for i
  proof -
    from that obtain pt a x level p attrs where i: "i = PageMap (FrameCap q R sz dev (Some (a, va))) ?slot
          (PagePTE (addrFromPPtr q) (sz = ARMSmallPage) attrs ?R, p, level)"
      and g: "fst (found_at st cn bits space) = ArchObjectCap (PageTableCap pt VSRootPT_T (Some (a, x)))"
        "roots st a = Some pt" "pt_lookup_slot pt va (ptes_of st) = Some (level, p)" "pt_bits_left level = pageBitsForSize sz"
        "is_aligned va (pageBitsForSize sz)" "m = None \<and> va + mask (pageBitsForSize sz) \<le> user_vtop \<or> m = Some (a, va)"
      by blast
    have va: "va \<in> user_region"
    proof (cases m)
      case None
      then have "va + mask (pageBitsForSize sz) \<le> user_vtop" using g(6) by simp
      moreover have "va \<le> va + mask (pageBitsForSize sz)" by (rule is_aligned_no_overflow_mask[OF g(5)])
      ultimately show ?thesis using user_vtop_leq_canonical_user by (auto simp: user_region_def intro: order_trans)
    qed (use g(6) frame_facts(1) in auto)
    let ?pte = "PagePTE (addrFromPPtr q) (sz = ARMSmallPage) attrs ?R"
    have shown: "shown ((ptes_of st) (level_type level, p \<mapsto> ?pte)) (roots st)
        = with_page a va sz (addrFromPPtr q, pageBitsForSize sz, attrs, ?R) (space_shows st)"
      by (rule ext, rule ext, subst entry_shown[OF now(2) g(2) va g(3)])
         (auto simp: with_page_def same_place_def same_page_def g(4) pte_info_def)
    show ?thesis
      unfolding i perform_page_invocation_def
      apply (simp only: page_invocation.case prod.case)
      apply (rule bind_wp_fwd)
       apply (rule hoare_weaken_pre, rule map_changes[where ptes="ptes_of st" and rs="roots st" and v="view st"])
       apply (simp add: layout_def)
      apply (simp only: K_bind_def)?
      apply (wp)
      apply (use g va shown in auto)
      done
  qed
  have "answered mt 0 s \<and> ?Eff (layout s) \<or> True \<and> \<not> answered mt 0 s \<and> layout s = layout st"
    by (rule page_call_done[OF page_call_handled[where Good="?Good" and Eff="?Eff" and refusable=True,
            OF asked(1) asked(2) _ perform running(1), unfolded running(2)]])
       (use step in \<open>auto simp: c\<close>)
  moreover have "\<exists>cap. caps_of_state st (cn, place bits space) = Some cap"
  proof -
    have "use space = AddressSpace" using call(1) by (simp add: c)
    from used_slot[OF now(6) this] show ?thesis by auto
  qed
  ultimately show ?thesis by (auto simp: found_at_def)
qed

theorem unmap_call:
  assumes c: "c = Unmap f"
  shows "answered mt 0 s" and "roots s = roots st" and "space_shows s = without_page q sz m (space_shows st)"
    and "view s = ((fst (view st))((cn, place bits f) \<mapsto> ArchObjectCap (FrameCap q R sz dev None)), snd (view st))"
proof -
  let ?slot = "(cn, place bits f)"
  let ?i = "PageUnmap (FrameCap q R sz dev m) ?slot"
  let ?Eff = "\<lambda>l. fst (snd l) = roots st \<and> shown (fst l) (fst (snd l)) = without_page q sz m (space_shows st)
      \<and> snd (snd l) = ((fst (view st))(?slot \<mapsto> ArchObjectCap (FrameCap q R sz dev None)), snd (view st))"
  have cap: "caps_of_state st (cn, place bits (fst (sends c))) = Some (ArchObjectCap (FrameCap q R sz dev m))"
    using frame by (simp add: c)
  have plan': "c \<noteq> Yield" "has_message c" by (simp_all add: c has_message_def)
  have dec: "decodes_to c (ArchObjectCap (FrameCap q R sz dev m)) (cn, place bits (fst (sends c))) (found_at st cn bits) st
      (\<lambda>i. i = InvokeArchObject (InvokePage ?i))"
    unfolding c using unmap_decodes(1)[OF refl] by simp
  note asked = asks_what_decodes[OF now(6) call plan'(2,1) now(7) cap dec]
  have old: "fst (view st) ?slot = Some (ArchObjectCap (FrameCap q R sz dev m))" using frame by (simp add: view_def)
  have perform: "\<lbrace>\<lambda>s. layout s = layout st\<rbrace> perform_page_invocation ?i \<lbrace>\<lambda>r s. r = [] \<and> ?Eff (layout s)\<rbrace>"
  proof -
    let ?mid = "\<lambda>s. shown (ptes_of s) (roots s) = without_page q sz m (space_shows st) \<and> roots s = roots st \<and> view s = view st"
    have first: "\<lbrace>\<lambda>s. layout s = layout st\<rbrace> case m of Some (a, va) \<Rightarrow> unmap_page sz a va q | None \<Rightarrow> return () \<lbrace>\<lambda>_. ?mid\<rbrace>"
    proof (cases m)
      case None
      show ?thesis unfolding None option.case
        by (rule hoare_weaken_pre, rule return_wp) (simp add: layout_def without_page_def)
    next
      case (Some y)
      obtain a va where y: "y = (a, va)" by (cases y)
      note va = conjunct1[OF frame_facts(1)[OF Some[unfolded y]]]
      show ?thesis unfolding Some y option.case prod.case
        apply (rule hoare_strengthen_post, rule hoare_weaken_pre)
          apply (rule unmap_page_changes[where ptes="ptes_of st" and rs="roots st" and v="view st"])
         apply (simp add: layout_def)
        apply (elim conjE, simp only: unmapped_shown[OF now(2) va] simp_thms)
        done
    qed
    have last: "\<lbrace>?mid\<rbrace> set_cap (ArchObjectCap (FrameCap q R sz dev None)) ?slot \<lbrace>\<lambda>_ s. ?Eff (layout s)\<rbrace>"
    proof (rule validI)
      fix s0 r' s' assume a: "?mid s0" and st: "(r', s') \<in> fst (set_cap (ArchObjectCap (FrameCap q R sz dev None)) ?slot s0)"
      from use_valid[OF st set_cap_changes[where ptes="ptes_of s0" and rs="roots s0" and v="view s0"]] a
      have b: "ptes_of s' = ptes_of s0" "roots s' = roots st" "view s' = ((fst (view st))(?slot \<mapsto> ArchObjectCap (FrameCap q R sz dev None)), snd (view st))"
        by simp_all
      have r: "roots s0 = roots st" and sh: "shown (ptes_of s0) (roots s0) = without_page q sz m (space_shows st)" using a by blast+
      have "shown (ptes_of s0) (roots st) = without_page q sz m (space_shows st)"
        by (rule subst[OF r, where P="\<lambda>f. shown (ptes_of s0) f = without_page q sz m (space_shows st)", OF sh])
      then show "?Eff (layout s')" using b(2,3) by (simp only: layout_simps b(1,2) simp_thms)
    qed
    show ?thesis
      unfolding perform_page_invocation_def perform_pg_inv_unmap_def page_invocation.case fun_app_def
      apply (rule bind_wp_fwd[where Q'="\<lambda>_ s. ?Eff (layout s)"])
       apply (rule bind_wp_fwd[OF assert_inv])
       apply (simp only: K_bind_def arch_cap.sel)?
       apply (rule bind_wp_fwd, rule first)
       apply (simp only: K_bind_def)?
       apply (rule bind_wp_fwd[where Q'="\<lambda>c s. ?mid s \<and> c = ArchObjectCap (FrameCap q R sz dev m)"])
        apply (wp get_cap_wp, clarsimp simp: cte_wp_at_caps_of_state)
        apply (use old in \<open>simp add: view_def\<close>)
       apply (rename_tac c', case_tac "c' \<noteq> ArchObjectCap (FrameCap q R sz dev m)", simp, simp only: not_not simp_thms)
       apply (simp add: update_map_data_def split del: if_split)
       apply (rule hoare_weaken_pre, rule last[simplified], simp)
      apply wpsimp
     apply (simp only: K_bind_def, rule hoare_weaken_pre, rule return_wp, rule conjI[OF refl], assumption)
    done
  qed
  have refuses: "\<lbrace>\<lambda>s. s = st\<rbrace> decode (cur_thread st) info ptr found \<lbrace>\<lambda>_ _. True\<rbrace>, \<lbrace>\<lambda>_ _. False\<rbrace>"
    if msg: "message info ptr st" and look: "(Inr found, st) \<in> fst (look_up (cur_thread st) info ptr st)" for info ptr found
  proof -
    have regs: "register_of st AARCH64_A.cap_register = f" "register_of st AARCH64_A.msg_info_register = message_word 41 [] []"
      using call(2) unfolding c carries_def by auto
    have w: "sends (Unmap f) = (f, 41, [], [])" by simp
    have info: "mi_label info = 41" "ptr = to_bl f" using message_read[OF msg] regs word_about_message(1)[OF w] by simp_all
    have small: "f < 2 ^ bits" using used_slot[OF now(6)] call(1) by (auto simp: c)
    obtain slot extra buf where found: "found = (slot, ArchObjectCap (FrameCap q R sz dev m), extra, buf)"
      using use_validE_R[OF look thread_look_up[OF now(10) now(7-9) small frame, of info, folded info(2)] refl]
      by (cases found) auto
    show ?thesis
      unfolding decode_def found prod.case info(1)
      apply (rule bindE_wp_fwd[where Q'="\<lambda>_ s. s = st"], wpsimp)
      apply (rule unmap_decodes(2)[OF refl])
      done
  qed
  have "answered mt 0 s \<and> ?Eff (layout s) \<or> False \<and> \<not> answered mt 0 s \<and> layout s = layout st"
    by (rule page_call_done[OF page_call_handled[where Good="\<lambda>i. i = ?i" and Eff="?Eff" and refusable=False,
            OF asked(1) _ refuses _ running(1), unfolded running(2)]])
       (use step asked(2) perform in \<open>auto simp: c\<close>)
  then have "answered mt 0 s \<and> roots s = roots st \<and> space_shows s = without_page q sz m (space_shows st)
    \<and> view s = ((fst (view st))(?slot \<mapsto> ArchObjectCap (FrameCap q R sz dev None)), snd (view st))"
    unfolding layout_simps by blast
  then show "answered mt 0 s" "roots s = roots st" "space_shows s = without_page q sz m (space_shows st)"
    "view s = ((fst (view st))(?slot \<mapsto> ArchObjectCap (FrameCap q R sz dev None)), snd (view st))"
    by blast+
qed

end

end

end
