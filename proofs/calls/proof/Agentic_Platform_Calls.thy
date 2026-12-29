(*
 * platform_sel4.c makes only the kernel calls on the list, whatever the core asks for.
 *)

theory Agentic_Platform_Calls
  imports Agentic_seL4_Platform_C.Agentic_Platform_C
begin

section \<open>The tables\<close>

text \<open>
  The monitor's tables fit the plan \<open>use\<close>: each entry that is filled in names a slot of the kind
  that the entry is for. A pointer to a page or a mailbox is one that C may use.
\<close>

definition fits :: "(cptr \<Rightarrow> slot_use) \<Rightarrow> globals \<Rightarrow> bool" where
  "fits use s \<longleftrightarrow>
     (\<forall>pd < 16. tcbs_' s.[pd] \<noteq> 0 \<longrightarrow> use (tcbs_' s.[pd]) = Thread)
   \<and> (\<forall>pd < 16. let c = cspaces_' s.[pd] in cnode_C c \<noteq> 0 \<longrightarrow> use (cnode_C c) = DomainCNode (first_C c) (bits_C c))
   \<and> (\<forall>ob < 32. let e = endpoints_' s.[ob] in cptr_C e \<noteq> 0
        \<longrightarrow> use (cptr_C e) = Endpoint \<and> use (signal_C e) = Notification \<and> c_guard (box_C e))
   \<and> (\<forall>ob < 32. \<forall>pd < 16. let m = mappings_' s.[ob].[pd] in frame_C m \<noteq> 0
        \<longrightarrow> use (frame_C m) = Frame \<and> use (vspace_C m) = AddressSpace)
   \<and> free_count_' s \<le> 64
   \<and> (\<forall>i < 64. i < unat (free_count_' s) \<longrightarrow> use (free_slots_' s.[i]) = Spare)
   \<and> (\<forall>pd < 16. \<forall>sl < 65. intermediates_' s.[pd].[sl] \<noteq> 0 \<longrightarrow> use (intermediates_' s.[pd].[sl]) = Spare)
   \<and> (\<forall>ob < 32. views_' s.[ob] \<noteq> NULL \<longrightarrow> (\<forall>i. 0 \<le> i \<and> i < 512 \<longrightarrow> c_guard (views_' s.[ob] +\<^sub>p i)))"

text \<open>The tables still fit, and every call since \<open>base\<close> was on the list.\<close>

definition safe :: "(cptr \<Rightarrow> slot_use) \<Rightarrow> kernel_call list \<Rightarrow> globals \<Rightarrow> bool" where
  "safe use base s \<longleftrightarrow> fits use s
     \<and> (\<exists>calls. phantom_machine_state_' s = base @ calls \<and> list_all (listed use) calls)"

lemma safe_call [simp]:
  "listed use c \<Longrightarrow> safe use base s \<Longrightarrow> safe use base (phantom_machine_state_'_update (\<lambda>a. a @ [c]) s)"
  by (auto simp: safe_def fits_def)

lemma safe_then [simp]:
  "listed use c \<Longrightarrow> safe use base (phantom_machine_state_'_update f s)
   \<Longrightarrow> safe use base (phantom_machine_state_'_update ((\<lambda>a. a @ [c]) \<circ> f) s)"
  using safe_call[of "use" c base "phantom_machine_state_'_update f s"] by (simp add: comp_def)

lemma safe_memory [simp]: "safe use base (t_hrs_'_update f s) = safe use base s"
  by (simp add: safe_def fits_def)

lemma safe_other [simp]:
  "safe use base (never_resume_'_update g s) = safe use base s"
  "safe use base (stores_'_update h s) = safe use base s"
  "safe use base (store_slots_'_update i s) = safe use base s"
  "safe use base (buffer_slots_'_update j s) = safe use base s"
  by (simp_all add: safe_def fits_def)

lemma safeD:
  assumes "safe use base s"
  shows "pd < 16 \<Longrightarrow> tcbs_' s.[pd] \<noteq> 0 \<Longrightarrow> use (tcbs_' s.[pd]) = Thread"
    and "pd < 16 \<Longrightarrow> cnode_C (cspaces_' s.[pd]) \<noteq> 0
      \<Longrightarrow> use (cnode_C (cspaces_' s.[pd])) = DomainCNode (first_C (cspaces_' s.[pd])) (bits_C (cspaces_' s.[pd]))"
    and "ob < 32 \<Longrightarrow> cptr_C (endpoints_' s.[ob]) \<noteq> 0 \<Longrightarrow> use (cptr_C (endpoints_' s.[ob])) = Endpoint"
    and "ob < 32 \<Longrightarrow> cptr_C (endpoints_' s.[ob]) \<noteq> 0 \<Longrightarrow> use (signal_C (endpoints_' s.[ob])) = Notification"
    and "ob < 32 \<Longrightarrow> cptr_C (endpoints_' s.[ob]) \<noteq> 0 \<Longrightarrow> c_guard (box_C (endpoints_' s.[ob]))"
    and "ob < 32 \<Longrightarrow> pd < 16 \<Longrightarrow> frame_C (mappings_' s.[ob].[pd]) \<noteq> 0 \<Longrightarrow> use (frame_C (mappings_' s.[ob].[pd])) = Frame"
    and "ob < 32 \<Longrightarrow> pd < 16 \<Longrightarrow> frame_C (mappings_' s.[ob].[pd]) \<noteq> 0 \<Longrightarrow> use (vspace_C (mappings_' s.[ob].[pd])) = AddressSpace"
    and "free_count_' s \<le> 64"
    and "i < unat (free_count_' s) \<Longrightarrow> use (free_slots_' s.[i]) = Spare"
    and "pd < 16 \<Longrightarrow> sl < 65 \<Longrightarrow> intermediates_' s.[pd].[sl] \<noteq> 0 \<Longrightarrow> use (intermediates_' s.[pd].[sl]) = Spare"
    and "ob < 32 \<Longrightarrow> views_' s.[ob] \<noteq> NULL \<Longrightarrow> 0 \<le> n \<Longrightarrow> n < 512 \<Longrightarrow> c_guard (views_' s.[ob] +\<^sub>p n)"
proof -
  have "unat (free_count_' s) \<le> 64" using assms by (simp add: safe_def fits_def word_le_nat_alt)
  then show "i < unat (free_count_' s) \<Longrightarrow> use (free_slots_' s.[i]) = Spare"
    using assms by (simp add: safe_def fits_def)
qed (use assms in \<open>auto simp: safe_def fits_def Let_def\<close>)

context platform_sel4_global_addresses begin

section \<open>The kernel calls\<close>

lemma kernel_calls [runs_to_vcg]:
  "seL4_TCB_Suspend' a \<bullet> s \<lbrace>\<lambda>Res _ t. t = phantom_machine_state_'_update (\<lambda>cs. cs @ [Suspend a]) s\<rbrace>"
  "seL4_TCB_Resume' a \<bullet> s \<lbrace>\<lambda>Res _ t. t = phantom_machine_state_'_update (\<lambda>cs. cs @ [Resume a]) s\<rbrace>"
  "seL4_TCB_SetPriority' a b c \<bullet> s \<lbrace>\<lambda>Res _ t. t = phantom_machine_state_'_update (\<lambda>cs. cs @ [SetPriority a b c]) s\<rbrace>"
  "seL4_CNode_Copy' a b k d e m r \<bullet> s \<lbrace>\<lambda>Res _ t. t = phantom_machine_state_'_update (\<lambda>cs. cs @ [Copy a b k d e m (rights_word r)]) s\<rbrace>"
  "seL4_CNode_Mint' a b k d e m r g \<bullet> s \<lbrace>\<lambda>Res _ t. t = phantom_machine_state_'_update (\<lambda>cs. cs @ [Mint a b k d e m (rights_word r) g]) s\<rbrace>"
  "seL4_CNode_Revoke' a b k \<bullet> s \<lbrace>\<lambda>Res _ t. t = phantom_machine_state_'_update (\<lambda>cs. cs @ [Revoke a b k]) s\<rbrace>"
  "seL4_CNode_Delete' a b k \<bullet> s \<lbrace>\<lambda>Res _ t. t = phantom_machine_state_'_update (\<lambda>cs. cs @ [Delete a b k]) s\<rbrace>"
  "seL4_ARM_Page_Map' a b c r d \<bullet> s \<lbrace>\<lambda>Res _ t. t = phantom_machine_state_'_update (\<lambda>cs. cs @ [Map a b c (rights_word r) d]) s\<rbrace>"
  "seL4_ARM_Page_Unmap' a \<bullet> s \<lbrace>\<lambda>Res _ t. t = phantom_machine_state_'_update (\<lambda>cs. cs @ [Unmap a]) s\<rbrace>"
  unfolding seL4_TCB_Suspend'_def seL4_TCB_Resume'_def seL4_TCB_SetPriority'_def seL4_CNode_Copy'_def seL4_CNode_Mint'_def seL4_CNode_Revoke'_def seL4_CNode_Delete'_def seL4_ARM_Page_Map'_def seL4_ARM_Page_Unmap'_def
  by (auto simp: runs_to_iff)

lemma let_others_run [runs_to_vcg]:
  "seL4_Signal' n \<bullet> s \<lbrace>\<lambda>Res r t. (\<exists>mem. t = t_hrs_'_update (hrs_mem_update (\<lambda>_. mem))
     (phantom_machine_state_'_update (\<lambda>a. a @ [Signal n]) s))\<rbrace>"
  "seL4_Yield' \<bullet> s \<lbrace>\<lambda>Res r t. (\<exists>mem. t = t_hrs_'_update (hrs_mem_update (\<lambda>_. mem))
     (phantom_machine_state_'_update (\<lambda>a. a @ [Yield]) s))\<rbrace>"
  unfolding seL4_Signal'_def seL4_Yield'_def by (auto simp: runs_to_iff)

lemmas slots = seL4_CapNull_def seL4_CapInitThreadTCB_def seL4_CapInitThreadCNode_def
  own_thread_def own_cnode_def

section \<open>Each function\<close>

lemma known [runs_to_vcg]:
  "known_pd' pd \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> r = (if pd < 16 then 1 else 0)\<rbrace>"
  "known_object' ob \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> r = (if ob < 32 then 1 else 0)\<rbrace>"
  "known_slot' pd sl \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> r = (if pd < 16 \<and> sl \<le> 64 then 1 else 0)\<rbrace>"
  unfolding known_slot'_def known_pd'_def known_object'_def by (runs_to_vcg; simp)+

lemma rights [runs_to_vcg]:
  "seL4_CapRights_new' a b c d \<bullet> s
   \<lbrace>\<lambda>Res r t. t = s \<and> rights_word r = (a << 3) || (b << 2) || (c << 1) || d\<rbrace>"
  "call_rights' \<bullet> s \<lbrace>\<lambda>Res r t. t = s \<and> rights_word r = 9\<rbrace>"
  unfolding call_rights'_def seL4_CapRights_new'_def
  by (auto simp: runs_to_iff rights_word_def word_bw_assocs fupdate_def)

context
  fixes "use" :: "cptr \<Rightarrow> slot_use" and base :: "kernel_call list"
begin

lemma suspend_calls [runs_to_vcg]:
  "safe use base s \<Longrightarrow> agentic_plat_suspend' pd \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t \<and> free_count_' t = free_count_' s\<rbrace>"
  unfolding agentic_plat_suspend'_def
  apply runs_to_vcg
  apply (auto simp: safeD word_less_nat_alt slots)
  done

lemma resume_calls:
  "safe use base s \<Longrightarrow> agentic_plat_resume' pd \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t \<and> free_count_' t = free_count_' s\<rbrace>"
  unfolding agentic_plat_resume'_def
  apply runs_to_vcg
  apply (auto simp: safeD word_less_nat_alt slots)
  done

lemma unmap_calls [runs_to_vcg]:
  "safe use base s \<Longrightarrow> agentic_plat_unmap' pd ob \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t \<and> free_count_' t = free_count_' s\<rbrace>"
  unfolding agentic_plat_unmap'_def agentic_arch_unmap'_def
  apply runs_to_vcg
  apply (auto simp: safeD word_less_nat_alt slots)
  done

lemma map_calls [runs_to_vcg]:
  "safe use base s \<Longrightarrow> agentic_plat_map' pd ob rights \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t \<and> free_count_' t = free_count_' s\<rbrace>"
  unfolding agentic_plat_map'_def agentic_arch_map'_def
  apply runs_to_vcg
  apply (auto simp: safeD word_less_nat_alt slots)
  done

lemma set_own_priority_calls [runs_to_vcg]:
  "safe use base s \<Longrightarrow> set_own_priority' p \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t \<and> free_count_' t = free_count_' s\<rbrace>"
  unfolding set_own_priority'_def
  apply runs_to_vcg
  apply (auto simp: slots)
  done

text \<open>Grants of capabilities to tools.\<close>

lemma grant_slot:
  "sl \<le> 64 \<Longrightarrow> for_grants first (first + ucast (sl :: 32 word))"
  "sl \<le> 64 \<Longrightarrow> for_grants first (first + 0x40 + ucast (sl :: 32 word))"
  unfolding for_grants_def by (simp_all add: word_le_nat_alt unat_word_ariths unat_ucast_up_simp)

lemma copy_calls [runs_to_vcg]:
  assumes "safe use base s" "holder < 16" "sl \<le> 64" "cnode_C (cspaces_' s.[unat holder]) \<noteq> 0" "use middle = Spare"
  shows "copy_endpoint_slots' holder middle sl rights \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t \<and> free_count_' t = free_count_' s\<rbrace>"
  unfolding copy_endpoint_slots'_def
  apply runs_to_vcg
  using assms
  apply (auto simp: safeD word_less_nat_alt slots grant_slot grant_right_def)
  done

lemma safe_free [simp]:
  "safe use base s \<Longrightarrow> free_count_' s \<noteq> 0 \<Longrightarrow> safe use base (free_count_'_update (\<lambda>a. a - 1) s)"
  unfolding safe_def fits_def by (auto simp: word_le_nat_alt unat_minus_one)

lemma updated_index:
  "j < CARD('n) \<Longrightarrow> (Arrays.update a i v).[j] = (if i = j then v else (a :: 'a['n :: finite]).[j])"
  by (cases "i = j") auto

lemma safe_intermediate [simp]:
  "safe use base s \<Longrightarrow> middle \<noteq> 0 \<longrightarrow> use middle = Spare
   \<Longrightarrow> safe use base (intermediates_'_update (fupdate (unat pd) (\<lambda>v. Arrays.update v (unat sl) middle)) s)"
  unfolding safe_def fits_def by (auto simp: fupdate_def updated_index split: if_splits)

lemma add_slot_safe:
  "safe use base s \<Longrightarrow> use sl = Spare \<Longrightarrow> agentic_plat_add_slot' sl \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
  unfolding agentic_plat_add_slot'_def
  apply runs_to_vcg
  apply (auto simp: safe_def fits_def updated_index word_less_nat_alt word_le_nat_alt unat_word_ariths less_Suc_eq)
  done

lemma last_free_slot:
  assumes "safe use base s" "free_count_' s \<noteq> 0"
  shows "use (free_slots_' s.[unat (free_count_' s - 1)]) = Spare" "unat (free_count_' s - 1) < 64"
  using safeD(8,9)[OF assms(1)] assms(2) by (simp_all add: unat_minus_one word_le_nat_alt unat_gt_0 less_diff_conv2)

lemma install_endpoint_safe [runs_to_vcg]:
  assumes "safe use base s" "holder < 16" "sl \<le> 64" "use ep = Endpoint"
  shows "install_endpoint' holder sl ep rights badge \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
  unfolding install_endpoint'_def
  apply runs_to_vcg
  using assms last_free_slot[OF assms(1)]
  apply (auto simp: slots unat_ucast_up_simp unat_gt_0 grant_right_def word_less_nat_alt word_le_nat_alt)
  done

lemma revoke_endpoint_safe [runs_to_vcg]:
  assumes "safe use base s" "holder < 16" "sl \<le> 64" "intermediates_' s.[unat holder].[unat sl] \<noteq> 0"
  shows "revoke_endpoint' holder sl \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
  unfolding revoke_endpoint'_def
  supply add_slot_safe [runs_to_vcg]
  apply runs_to_vcg
  using assms
  apply (auto simp: safeD word_less_nat_alt word_le_nat_alt slots)
  done

lemma replace_endpoint_safe [runs_to_vcg]:
  assumes "safe use base s" "holder < 16" "sl \<le> 64" "intermediates_' s.[unat holder].[unat sl] \<noteq> 0"
  shows "replace_endpoint' holder sl rights all \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
  unfolding replace_endpoint'_def
  apply runs_to_vcg
  using assms
  apply (auto simp: safeD word_less_nat_alt word_le_nat_alt slots grant_slot)
  done

text \<open>Stores and buffers.\<close>

lemma store_union_same [runs_to_vcg]:
  assumes "holder < 16"
  shows "store_union' holder ob a b \<bullet> s \<lbrace>\<lambda>Res r t. t = s\<rbrace>"
  unfolding store_union'_def
  apply (runs_to_vcg)
  apply (rule runs_to_whileLoop_res[where I="\<lambda>(_, sl) t. t = s \<and> sl \<le> 65" and R="measure (\<lambda>((_, sl), _). 66 - unat sl)"])
     apply (clarsimp split: prod.splits)
     apply runs_to_vcg
  using assms
         apply (auto simp: word_less_nat_alt word_le_nat_alt unat_word_ariths)
  done

lemma apply_store_mapping_calls [runs_to_vcg]:
  "safe use base s \<Longrightarrow> apply_store_mapping' holder ob rights \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t \<and> free_count_' t = free_count_' s\<rbrace>"
  unfolding apply_store_mapping'_def
  by runs_to_vcg

lemma install_store_safe [runs_to_vcg]:
  assumes "safe use base s" "holder < 16" "sl \<le> 64" "ob < 32"
  shows "install_store' holder sl ob rights \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
  unfolding install_store'_def
  apply runs_to_vcg
  using assms
  apply (auto simp: word_less_nat_alt word_le_nat_alt)
  done

lemma replace_store_safe [runs_to_vcg]:
  assumes "safe use base s" "holder < 16" "sl \<le> 64"
  shows "replace_store' holder sl rights \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
  unfolding replace_store'_def
  apply runs_to_vcg
  using assms
  apply (auto simp: word_less_nat_alt word_le_nat_alt)
  done

lemma revoke_store_safe [runs_to_vcg]:
  assumes "safe use base s" "holder < 16" "sl \<le> 64"
  shows "revoke_store' holder sl \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
  unfolding revoke_store'_def
  apply runs_to_vcg
  using assms
  apply (auto simp: word_less_nat_alt word_le_nat_alt)
  done

section \<open>The functions that the core calls\<close>

lemma install_safe:
  assumes "safe use base s"
  shows "agentic_plat_install' holder sl ob rights badge \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
  unfolding agentic_plat_install'_def
  apply runs_to_vcg
  using assms
  apply (auto simp: safeD word_less_nat_alt word_le_nat_alt slots split: if_splits)
  done

lemma revoke_safe:
  assumes "safe use base s"
  shows "agentic_plat_revoke' holder sl \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
  unfolding agentic_plat_revoke'_def
  apply runs_to_vcg
  using assms
  apply (auto simp: word_less_nat_alt word_le_nat_alt slots split: if_splits)
  done

lemma replace_rights_safe [runs_to_vcg]:
  assumes "safe use base s"
  shows "replace_rights' holder sl rights all \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
  unfolding replace_rights'_def
  apply runs_to_vcg
  using assms
  apply (auto simp: word_less_nat_alt word_le_nat_alt slots split: if_splits)
  done

lemma narrow_safe:
  "safe use base s \<Longrightarrow> agentic_plat_narrow' holder sl rights \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
  "safe use base s \<Longrightarrow> agentic_plat_cut_off' holder sl rights \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
  unfolding agentic_plat_narrow'_def agentic_plat_cut_off'_def by runs_to_vcg+

lemma wipe_safe:
  assumes "safe use base s"
  shows "agentic_plat_wipe' ob \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
  unfolding agentic_plat_wipe'_def
  apply runs_to_vcg
  using assms
    apply (auto split: if_splits simp: word_less_nat_alt)[1]
   prefer 2 apply (simp add: assms)
  apply (rule runs_to_whileLoop_res[where I="\<lambda>i t. safe use base t" and R="measure (\<lambda>(i, _). 512 - unat i)"])
     apply runs_to_vcg
  subgoal by (rule safeD(11)[OF assms]) (simp add: word_less_nat_alt, simp, simp, simp add: word_less_def)
  using assms by (simp_all add: word_less_nat_alt unat_word_ariths)

lemma safe_number [simp]:
  "safe use base s \<Longrightarrow> safe use base (endpoints_'_update (fupdate ob (endpoint_C.number_C_update f)) s)"
  unfolding safe_def fits_def by (auto simp: fupdate_def updated_index Let_def split: if_splits)

lemma waiting_safe [runs_to_vcg]:
  assumes "safe use base s"
  shows "whileLoop (\<lambda>(answered, turn :: 32 word) s. turn < 0x64 \<and> answered = 0)
     (\<lambda>(answered, turn). do {
        ret \<leftarrow> seL4_Yield';
        answered \<leftarrow> gets (\<lambda>s. answered_C (h_val (hrs_mem (t_hrs_' s)) box) = number);
        return (if answered then 1 else 0, turn + 1)
      }) (a, 0) \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
  apply (rule runs_to_whileLoop_res[where I="\<lambda>_ t. safe use base t" and R="measure (\<lambda>((_, n), _). 100 - unat n)"])
     apply (clarsimp split: prod.splits)
     apply runs_to_vcg
  using assms
      apply (auto simp: word_less_nat_alt unat_word_ariths)
  done

lemma ask_server_safe:
  assumes "safe use base s"
  shows "agentic_plat_ask_server' ob badge drain abort \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
  unfolding agentic_plat_ask_server'_def
  apply runs_to_vcg
  using assms
  apply (auto simp: word_less_nat_alt slots safeD fupdate_def split: if_splits)
  done

section \<open>Setting up the tables\<close>

lemma set_up_safe:
  assumes "safe use base s"
  shows "(tcb \<noteq> 0 \<longrightarrow> use tcb = Thread) \<Longrightarrow> agentic_plat_set_tcb' pd tcb \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
    and "(cnode \<noteq> 0 \<longrightarrow> use cnode = DomainCNode first bits) \<Longrightarrow> bits < 64
      \<Longrightarrow> agentic_plat_set_cspace' pd cnode bits first \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
    and "use sl = Spare \<Longrightarrow> agentic_plat_add_slot' sl \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
    and "(ep \<noteq> 0 \<longrightarrow> use ep = Endpoint \<and> use signal = Notification \<and> c_guard box)
      \<Longrightarrow> agentic_plat_set_endpoint' ob ep signal box \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
    and "(\<And>i. view \<noteq> NULL \<Longrightarrow> 0 \<le> i \<Longrightarrow> i < 512 \<Longrightarrow> c_guard (PTR_COERCE(unit \<rightarrow> 64 word) view +\<^sub>p i))
      \<Longrightarrow> agentic_plat_set_buffer' ob view \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
    and "agentic_plat_set_store' ob \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
    and "(frame \<noteq> 0 \<longrightarrow> use frame = Frame \<and> use vspace = AddressSpace)
      \<Longrightarrow> agentic_plat_set_frame' ob pd frame vspace vaddr \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
  subgoal
    unfolding agentic_plat_set_tcb'_def apply runs_to_vcg
    using assms by (auto simp: safe_def fits_def updated_index)
  subgoal
    unfolding agentic_plat_set_cspace'_def apply runs_to_vcg
    using assms by (auto simp: safe_def fits_def updated_index Let_def word_less_def split: if_splits)
  subgoal by (rule add_slot_safe[OF assms])
  subgoal
    unfolding agentic_plat_set_endpoint'_def apply runs_to_vcg
    using assms by (auto simp: safe_def fits_def updated_index Let_def)
  subgoal
    unfolding agentic_plat_set_buffer'_def apply runs_to_vcg
    using assms by (auto simp: safe_def fits_def updated_index)
  subgoal
    unfolding agentic_plat_set_store'_def apply runs_to_vcg
    using assms by auto
  subgoal
    unfolding agentic_plat_set_frame'_def apply runs_to_vcg
    using assms by (auto simp: safe_def fits_def updated_index fupdate_def Let_def split: if_splits)
  done

end

section \<open>Any sequence of requests\<close>

text \<open>
  What the start of the system may tell the platform code: only what fits the plan. \<open>vaddr\<close> may be
  anything.
\<close>

inductive_set told :: "(cptr \<Rightarrow> slot_use) \<Rightarrow> (unit, unit, globals) spec_monad set" for "use" where
  "tcb \<noteq> 0 \<longrightarrow> use tcb = Thread \<Longrightarrow> agentic_plat_set_tcb' pd tcb \<in> told use"
| "cnode \<noteq> 0 \<longrightarrow> use cnode = DomainCNode first bits \<Longrightarrow> bits < 64 \<Longrightarrow> agentic_plat_set_cspace' pd cnode bits first \<in> told use"
| "use sl = Spare \<Longrightarrow> agentic_plat_add_slot' sl \<in> told use"
| "ep \<noteq> 0 \<longrightarrow> use ep = Endpoint \<and> use signal = Notification \<and> c_guard box
    \<Longrightarrow> agentic_plat_set_endpoint' ob ep signal box \<in> told use"
| "(\<And>i. view \<noteq> NULL \<Longrightarrow> 0 \<le> i \<Longrightarrow> i < 512 \<Longrightarrow> c_guard (PTR_COERCE(unit \<rightarrow> 64 word) view +\<^sub>p i))
    \<Longrightarrow> agentic_plat_set_buffer' ob view \<in> told use"
| "agentic_plat_set_store' ob \<in> told use"
| "frame \<noteq> 0 \<longrightarrow> use frame = Frame \<and> use vspace = AddressSpace
    \<Longrightarrow> agentic_plat_set_frame' ob pd frame vspace vaddr \<in> told use"

text \<open>Every request that \<open>platform.h\<close> offers to the core, with any arguments at all.\<close>

inductive_set asked :: "(unit, 8 word, globals) spec_monad set" where
  "agentic_plat_suspend' pd \<in> asked"
| "agentic_plat_resume' pd \<in> asked"
| "agentic_plat_install' holder sl ob rights badge \<in> asked"
| "agentic_plat_revoke' holder sl \<in> asked"
| "agentic_plat_narrow' holder sl rights \<in> asked"
| "agentic_plat_cut_off' holder sl rights \<in> asked"
| "agentic_plat_map' pd ob rights \<in> asked"
| "agentic_plat_unmap' pd ob \<in> asked"
| "agentic_plat_wipe' ob \<in> asked"
| "agentic_plat_ask_server' ob badge drain abort \<in> asked"

text \<open>
  \<open>serves use s t\<close>: the platform code goes from \<open>s\<close> to \<open>t\<close> by any number of these. In between, the
  rest of the monitor and other programs may write anything to memory.
\<close>

inductive serves :: "(cptr \<Rightarrow> slot_use) \<Rightarrow> globals \<Rightarrow> globals \<Rightarrow> bool" for "use" s where
  start: "serves use s s"
| told: "serves use s t \<Longrightarrow> f \<in> told use \<Longrightarrow> reaches f t r u \<Longrightarrow> serves use s u"
| asked: "serves use s t \<Longrightarrow> g \<in> asked \<Longrightarrow> reaches g t v u \<Longrightarrow> serves use s u"
| memory: "serves use s t \<Longrightarrow> serves use s (t_hrs_'_update h t)"

lemma told_safe:
  assumes "f \<in> told use" "safe use base s"
  shows "f \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
  using assms(1) by cases (auto intro!: set_up_safe[OF assms(2)])

lemma asked_safe:
  assumes "g \<in> asked" "safe use base s"
  shows "g \<bullet> s \<lbrace>\<lambda>Res r t. safe use base t\<rbrace>"
  using assms(1)
  by cases (auto intro: assms(2) install_safe revoke_safe narrow_safe wipe_safe ask_server_safe
      runs_to_weaken[OF suspend_calls[OF assms(2)]] runs_to_weaken[OF resume_calls[OF assms(2)]]
      runs_to_weaken[OF map_calls[OF assms(2)]] runs_to_weaken[OF unmap_calls[OF assms(2)]])

lemma serves_safe:
  assumes "serves use s t" "fits use s"
  shows "safe use (phantom_machine_state_' s) t"
  using assms(1)
proof induction
  case start
  show ?case using assms(2) by (simp add: safe_def)
next
  case (told t f r u)
  from runs_toD2[OF told_safe[OF told(2,4)] told(3)] show ?case by (cases r) auto
next
  case (asked t g v u)
  from runs_toD2[OF asked_safe[OF asked(2,4)] asked(3)] show ?case by (cases v) auto
next
  case (memory t h)
  then show ?case by simp
qed

text \<open>
  The main result: whatever the core asks for, in whatever order, and whichever kernel calls fail,
  every kernel call is on the list.
\<close>

theorem platform_makes_listed_calls:
  assumes "serves use s t" "fits use s"
  shows "\<exists>calls. phantom_machine_state_' t = phantom_machine_state_' s @ calls \<and> (\<forall>c \<in> set calls. listed use c)"
  using serves_safe[OF assms] by (auto simp: safe_def list_all_iff)

text \<open>No request reaches undefined behaviour in C, and each one ends.\<close>

theorem platform_always_answers:
  assumes "serves use s t" "fits use s" "g \<in> asked"
  shows "succeeds g t"
  using asked_safe[OF assms(3) serves_safe[OF assms(1,2)]] by (metis holds_top_post_state runs_to.rep_eq succeeds_def)

text \<open>
  What the core learns from suspending or resuming a domain. The kernel is asked once, about the
  thread of that domain, and the core gets true exactly if the library returned 0, seL4_NoError.
  Without such a call the core gets false. \<open>proofs/integrity/Agentic_Suspend.thy\<close> proves that seL4
  gives this answer, and what the call does.
\<close>

theorem suspend_tells_core:
  "agentic_plat_suspend' pd = do {
     s \<leftarrow> get_state;
     if pd < 16 \<and> tcbs_' s.[unat pd] \<noteq> 0
     then do { r \<leftarrow> seL4_TCB_Suspend' (tcbs_' s.[unat pd]); return (if r = 0 then 1 else 0) }
     else return 0
   }"
  unfolding agentic_plat_suspend'_def known_pd'_def seL4_TCB_Suspend'_def
  by (rule spec_monad_eqI) (auto simp: runs_to_iff slots word_less_nat_alt seL4_NoError_def)

theorem resume_tells_core:
  "agentic_plat_resume' pd = do {
     s \<leftarrow> get_state;
     if pd < 16 \<and> tcbs_' s.[unat pd] \<noteq> 0 \<and> never_resume_' s.[unat pd] = 0
     then do { r \<leftarrow> seL4_TCB_Resume' (tcbs_' s.[unat pd]); return (if r = 0 then 1 else 0) }
     else return 0
   }"
  unfolding agentic_plat_resume'_def known_pd'_def seL4_TCB_Resume'_def
  by (rule spec_monad_eqI) (auto simp: runs_to_iff slots word_less_nat_alt seL4_NoError_def)

text \<open>
  \<open>asks c\<close> makes the call \<open>c\<close> and says whether the answer was 0, which nothing here assumes.
  \<open>in_turn cs\<close> makes the calls \<open>cs\<close> up to the first that fails, and says whether all worked.
\<close>

definition asks :: "kernel_call \<Rightarrow> (unit, bool, globals) spec_monad" where
  "asks c = do { modify (phantom_machine_state_'_update (\<lambda>cs. cs @ [c])); select UNIV }"

primrec in_turn :: "kernel_call list \<Rightarrow> (unit, bool, globals) spec_monad" where
  "in_turn [] = return True"
| "in_turn (c # cs) = do { ok \<leftarrow> asks c; if ok then in_turn cs else return False }"

text \<open>
  The four functions that change a grant of an endpoint, as such lists. The lists are those in
  \<open>Agentic_Kernel_Calls.thy\<close>. \<open>proofs/integrity/Agentic_Grants.thy\<close> proves what they do to the
  slots in seL4, both when every call works and when one fails. The core learns that the change was
  made exactly if every call returned 0.
\<close>

text \<open>A call returns 0 or an error, and the C code only looks at which of the two it is.\<close>

lemma answers:
  "(\<forall>r :: 32 signed word. (r \<noteq> 0 \<longrightarrow> X) \<and> (r = 0 \<longrightarrow> Y)) \<longleftrightarrow> X \<and> Y"
  "(\<forall>r :: 32 signed word. (r = 0 \<longrightarrow> Y) \<and> (r \<noteq> 0 \<longrightarrow> X)) \<longleftrightarrow> X \<and> Y"
  "(\<forall>r :: 32 signed word. r \<noteq> 0 \<longrightarrow> X) \<longleftrightarrow> X"
  by (metis zero_neq_one)+

lemmas calls_simps = runs_to_iff slots word_less_nat_alt seL4_NoError_def asks_def Let_def rights_word_def fupdate_def
  all_bool_eq answers grant_copies_def grant_mint_def grant_end_def grant_cut_def
  AGENTIC_RIGHT_READ_def AGENTIC_RIGHT_WRITE_def AGENTIC_RIGHT_CALL_def
  AGENTIC_RIGHT_GRANT_def comp_def

theorem copy_slots_calls:
  "holder < 16 \<Longrightarrow> copy_endpoint_slots' holder middle sl rights = do {
     s \<leftarrow> get_state;
     let c = cspaces_' s.[unat holder] in do {
       ok \<leftarrow> in_turn (grant_copies 64 (cnode_C c) (first_C c) (bits_C c) middle sl rights);
       return (if ok then 1 else 0) } }"
  unfolding copy_endpoint_slots'_def seL4_CNode_Copy'_def call_rights'_def seL4_CapRights_new'_def
  by (rule spec_monad_eqI) (auto simp: calls_simps)

text \<open>
  The guard says that there is such an entry in the table of spare slots. That it always holds is
  part of \<open>platform_always_answers\<close>.
\<close>

theorem install_tells_core:
  "holder < 16 \<Longrightarrow> sl \<le> 64 \<Longrightarrow> install_endpoint' holder sl endpoint rights badge = do {
     s \<leftarrow> get_state;
     let c = cspaces_' s.[unat holder]; middle = free_slots_' s.[unat (free_count_' s - 1)] in
     if rights AND 1 \<noteq> 0 \<or> badge = 0 \<or> 256 \<le> badge \<or> cnode_C c = 0 \<or> free_count_' s = 0 then return 0
     else do {
       guard (\<lambda>_. unat (free_count_' s - 1) < 64);
       minted \<leftarrow> asks (grant_mint middle endpoint (ucast badge));
       if \<not> minted then return 0
       else do {
         filled \<leftarrow> in_turn (grant_copies 64 (cnode_C c) (first_C c) (bits_C c) middle sl rights);
         if filled then do {
           modify (free_count_'_update (\<lambda>n. n - 1));
           modify (intermediates_'_update (fupdate (unat holder) (\<lambda>v. Arrays.update v (unat sl) middle)));
           return 1 }
         else do {
           revoked \<leftarrow> asks (Revoke own_cnode middle 64);
           deleted \<leftarrow> if revoked then asks (Delete own_cnode middle 64)
             else do {
               modify (never_resume_'_update (\<lambda>v. Arrays.update v (unat holder) 1));
               _ \<leftarrow> agentic_plat_suspend' holder;
               return False };
           if deleted then return 0
           else do { modify (free_count_'_update (\<lambda>n. n - 1)); return 0 } } } } }"
  unfolding install_endpoint'_def copy_slots_calls seL4_CNode_Mint'_def seL4_CNode_Revoke'_def seL4_CNode_Delete'_def
    call_rights'_def seL4_CapRights_new'_def agentic_plat_suspend'_def
  by (rule spec_monad_eqI) (auto simp: calls_simps word_le_nat_alt)

theorem revoke_tells_core:
  "holder < 16 \<Longrightarrow> sl \<le> 64 \<Longrightarrow> revoke_endpoint' holder sl = do {
     s \<leftarrow> get_state;
     let middle = intermediates_' s.[unat holder].[unat sl] in do {
       ok \<leftarrow> in_turn (grant_end middle);
       if ok then do {
         modify (intermediates_'_update (fupdate (unat holder) (\<lambda>v. Arrays.update v (unat sl) 0)));
         agentic_plat_add_slot' middle;
         return 1 }
       else return 0 } }"
  unfolding revoke_endpoint'_def seL4_CNode_Revoke'_def seL4_CNode_Delete'_def
  by (rule spec_monad_eqI) (auto simp: calls_simps word_le_nat_alt)

theorem replace_tells_core:
  "holder < 16 \<Longrightarrow> sl \<le> 64 \<Longrightarrow> replace_endpoint' holder sl rights all = do {
     s \<leftarrow> get_state;
     let c = cspaces_' s.[unat holder]; middle = intermediates_' s.[unat holder].[unat sl] in
     if rights AND 9 \<noteq> 0 \<or> cnode_C c = 0 then return 0
     else do {
       ok \<leftarrow> in_turn ((if all \<noteq> 0 then [Revoke own_cnode middle 64] else grant_cut 64 (cnode_C c) (first_C c) (bits_C c) sl)
         @ grant_copies 64 (cnode_C c) (first_C c) (bits_C c) middle sl rights);
       return (if ok then 1 else 0) } }"
  unfolding replace_endpoint'_def seL4_CNode_Copy'_def seL4_CNode_Revoke'_def seL4_CNode_Delete'_def copy_endpoint_slots'_def
    call_rights'_def seL4_CapRights_new'_def
  by (rule spec_monad_eqI) (auto simp: calls_simps word_le_nat_alt)


text \<open>
  The core calls these functions through the four in \<open>platform.h\<close>. For a slot in range, and a grant
  of a tool, each of the four does exactly what the function above does.
\<close>

theorem core_reaches_these:
  assumes "holder < 16" "sl \<le> 64"
  shows "ob < 32 \<Longrightarrow> rights AND 8 = 0 \<Longrightarrow> cptr_C (endpoints_' s.[unat ob]) \<noteq> 0 \<Longrightarrow>
      agentic_plat_install' holder sl ob rights badge \<bullet> s \<lbrace>Q\<rbrace>
        \<longleftrightarrow> install_endpoint' holder sl (cptr_C (endpoints_' s.[unat ob])) rights badge \<bullet> s \<lbrace>Q\<rbrace>"
    and "intermediates_' s.[unat holder].[unat sl] \<noteq> 0 \<Longrightarrow>
      agentic_plat_revoke' holder sl \<bullet> s \<lbrace>Q\<rbrace> \<longleftrightarrow> revoke_endpoint' holder sl \<bullet> s \<lbrace>Q\<rbrace>"
    and "intermediates_' s.[unat holder].[unat sl] \<noteq> 0 \<Longrightarrow>
      agentic_plat_narrow' holder sl rights \<bullet> s \<lbrace>Q\<rbrace> \<longleftrightarrow> replace_endpoint' holder sl rights 1 \<bullet> s \<lbrace>Q\<rbrace>"
    and "intermediates_' s.[unat holder].[unat sl] \<noteq> 0 \<Longrightarrow>
      agentic_plat_cut_off' holder sl rights \<bullet> s \<lbrace>Q\<rbrace> \<longleftrightarrow> replace_endpoint' holder sl rights 0 \<bullet> s \<lbrace>Q\<rbrace>"
  using assms
  unfolding agentic_plat_install'_def agentic_plat_revoke'_def agentic_plat_narrow'_def agentic_plat_cut_off'_def
    replace_rights'_def known_slot'_def known_pd'_def known_object'_def
  by (simp_all add: runs_to_iff slots word_less_nat_alt word_le_nat_alt AGENTIC_RIGHT_GRANT_def)

text \<open>Tables that are not filled in yet fit every plan. C starts with these.\<close>

definition blank :: "globals \<Rightarrow> bool" where
  "blank s \<longleftrightarrow> (\<forall>pd < 16. tcbs_' s.[pd] = 0) \<and> (\<forall>pd < 16. cnode_C (cspaces_' s.[pd]) = 0)
     \<and> (\<forall>ob < 32. cptr_C (endpoints_' s.[ob]) = 0) \<and> (\<forall>ob < 32. \<forall>pd < 16. frame_C (mappings_' s.[ob].[pd]) = 0)
     \<and> free_count_' s = 0 \<and> (\<forall>pd < 16. \<forall>sl < 65. intermediates_' s.[pd].[sl] = 0)
     \<and> (\<forall>ob < 32. views_' s.[ob] = NULL)"

lemma blank_fits: "blank s \<Longrightarrow> fits use s"
  by (auto simp: blank_def fits_def)

text \<open>The conditions can hold together, with a call: the system says where a thread is, and the core suspends it.\<close>

lemma suspend_reaches:
  assumes "tcbs_' t.[0] = 3"
  shows "\<exists>v. reaches (agentic_plat_suspend' 0) t (Result v) (phantom_machine_state_'_update (\<lambda>a. a @ [Suspend 3]) t)"
proof -
  let ?u = "phantom_machine_state_'_update (\<lambda>a. a @ [Suspend 3]) t"
  have "\<not> (agentic_plat_suspend' 0 \<bullet> t \<lbrace>\<lambda>_ u. u \<noteq> ?u\<rbrace>)"
    unfolding agentic_plat_suspend'_def known_pd'_def seL4_TCB_Suspend'_def
    using assms by (simp add: runs_to_iff slots image_iff)
  moreover have "agentic_plat_suspend' 0 \<bullet> t \<lbrace>\<lambda>_ _. True\<rbrace>"
    unfolding agentic_plat_suspend'_def known_pd'_def seL4_TCB_Suspend'_def
    using assms by (simp add: runs_to_iff slots image_iff)
  ultimately obtain r where r: "reaches (agentic_plat_suspend' 0) t r ?u" unfolding runs_to_def_old by blast
  show ?thesis
  proof (cases r)
    case (Exception e)
    then show ?thesis by simp
  next
    case (Result v)
    with r show ?thesis by blast
  qed
qed

theorem platform_witness:
  "\<exists>use s t. blank s \<and> serves use s t \<and> phantom_machine_state_' t = [Suspend 3]"
proof -
  define s where "s = (undefined :: globals)\<lparr>phantom_machine_state_' := [], tcbs_' := ARRAY _. 0,
     cspaces_' := ARRAY _. cspace_C 0 0 0, endpoints_' := ARRAY _. endpoint_C 0 0 NULL 0,
     mappings_' := ARRAY _ _. mapping_C 0 0 0, free_count_' := 0, intermediates_' := ARRAY _ _. 0,
     views_' := ARRAY _. NULL\<rparr>"
  define t where "t = s\<lparr>tcbs_' := Arrays.update (tcbs_' s) 0 3\<rparr>"
  have blank: "blank s" by (simp add: blank_def s_def)
  have "reaches (agentic_plat_set_tcb' 0 3) s (Result ()) t"
    unfolding agentic_plat_set_tcb'_def by (simp add: t_def)
  from serves.told[OF serves.start told.intros(1) this, of "\<lambda>_. Thread"] have t: "serves (\<lambda>_. Thread) s t" by simp
  have "tcbs_' t.[0] = 3" and none: "phantom_machine_state_' t = []" by (simp_all add: t_def s_def)
  from suspend_reaches[OF this(1)] obtain v
    where "reaches (agentic_plat_suspend' 0) t (Result v) (phantom_machine_state_'_update (\<lambda>a. a @ [Suspend 3]) t)"
    by (rule exE)
  from serves.asked[OF t asked.intros(1) this] show ?thesis
    using blank none by (intro exI conjI) auto
qed

end
end
