(*
 * Parse and abstract sandbox/monitor/src/platform_sel4.c with AutoCorres2, and say what a
 * kernel call does there: it is added to a list, and returns anything.
 *)

theory Agentic_Platform_C
  imports Agentic_Kernel_Calls AutoCorres2_Main.AutoCorres_Main
begin

include_C_file "../refinement/c-include/stdbool.h" for "platform_sel4.c"
include_C_file "../refinement/c-include/stdint.h" for "platform_sel4.c"
include_C_file "c-include/stddef.h" for "platform_sel4.c"
include_C_file "c-include/utils/util.h" for "platform_sel4.c"
include_C_file "../../sandbox/tests/kernel/sel4/sel4.h" for "platform_sel4.c"
include_C_file "../../sandbox/monitor/include/agentic/monitor.h" for "platform_sel4.c"
include_C_file "../../sandbox/monitor/include/agentic/core.h" for "platform_sel4.c"
include_C_file "../../sandbox/monitor/include/agentic/platform.h" for "platform_sel4.c"
include_C_file "../../sandbox/monitor/include/agentic/serve.h" for "platform_sel4.c"
include_C_file "../../sandbox/monitor/include/agentic/arch.h" for "platform_sel4.c"
include_C_file "../../sandbox/tools/include/agentic/tool.h" for "platform_sel4.c"

setup \<open>
let
  open AstDatatype
  val deps = prototype_pure_dependencies
    |> map_read (map_global_vars (K (Symuset.make [phantom_machine_state])))
    |> map_write (map_global_vars (K (Symuset.make [phantom_machine_state])))
in
  fold (fn name => IsarInstall.add_prototype_dependencies "platform_sel4.c" (name, deps))
    ["seL4_CNode_Copy",
     "seL4_CNode_Mint",
     "seL4_CNode_Revoke",
     "seL4_CNode_Delete",
     "seL4_TCB_Suspend",
     "seL4_TCB_Resume",
     "seL4_TCB_SetPriority",
     "seL4_ARM_Page_Map",
     "seL4_ARM_Page_Unmap"]
end
\<close>

new_C_include_dir "../refinement/c-include"
new_C_include_dir "c-include"
new_C_include_dir "../../sandbox/tests/kernel"
new_C_include_dir "../../sandbox/monitor/include"
new_C_include_dir "../../sandbox/tools/include"

install_C_file "../../sandbox/monitor/src/platform_sel4.c" [machinety="kernel_call list"]

init-autocorres [skip_heap_abs] "platform_sel4.c"

definition rights_word :: "seL4_CapRights_t_C \<Rightarrow> 64 word" where
  "rights_word r = seL4_CapRights_t_C.words_C r.[0]"

overloading seL4_CNode_Copy_body \<equiv> seL4_CNode_Copy_body
begin
definition
  "seL4_CNode_Copy_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s), clookup 3 (locals s), clookup 4 (locals s), clookup 5 (locals s), clookup 6 (locals s)))
     (\<lambda>(a::64 word, b::64 word, c::8 word, d::64 word, e::64 word, f::8 word, g::seL4_CapRights_t_C).
        L2_pre_post_read_write phantom_machine_state_' phantom_machine_state_'_update
          True (\<lambda>calls. {(r :: 32 signed word, calls @ [Copy a b c d e f (rights_word g)]) | r. True}))
     (\<lambda>upd. locals_update (cupdate 7 upd))"
end
declare_prototype seL4_CNode_Copy_body_def by read_write_confined

overloading seL4_CNode_Mint_body \<equiv> seL4_CNode_Mint_body
begin
definition
  "seL4_CNode_Mint_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s), clookup 3 (locals s), clookup 4 (locals s), clookup 5 (locals s), clookup 6 (locals s), clookup 7 (locals s)))
     (\<lambda>(a::64 word, b::64 word, c::8 word, d::64 word, e::64 word, f::8 word, g::seL4_CapRights_t_C, h::64 word).
        L2_pre_post_read_write phantom_machine_state_' phantom_machine_state_'_update
          True (\<lambda>calls. {(r :: 32 signed word, calls @ [Mint a b c d e f (rights_word g) h]) | r. True}))
     (\<lambda>upd. locals_update (cupdate 8 upd))"
end
declare_prototype seL4_CNode_Mint_body_def by read_write_confined

overloading seL4_CNode_Revoke_body \<equiv> seL4_CNode_Revoke_body
begin
definition
  "seL4_CNode_Revoke_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s)))
     (\<lambda>(a::64 word, b::64 word, c::8 word).
        L2_pre_post_read_write phantom_machine_state_' phantom_machine_state_'_update
          True (\<lambda>calls. {(r :: 32 signed word, calls @ [Revoke a b c]) | r. True}))
     (\<lambda>upd. locals_update (cupdate 3 upd))"
end
declare_prototype seL4_CNode_Revoke_body_def by read_write_confined

overloading seL4_CNode_Delete_body \<equiv> seL4_CNode_Delete_body
begin
definition
  "seL4_CNode_Delete_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s)))
     (\<lambda>(a::64 word, b::64 word, c::8 word).
        L2_pre_post_read_write phantom_machine_state_' phantom_machine_state_'_update
          True (\<lambda>calls. {(r :: 32 signed word, calls @ [Delete a b c]) | r. True}))
     (\<lambda>upd. locals_update (cupdate 3 upd))"
end
declare_prototype seL4_CNode_Delete_body_def by read_write_confined

overloading seL4_TCB_Suspend_body \<equiv> seL4_TCB_Suspend_body
begin
definition
  "seL4_TCB_Suspend_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. clookup 0 (locals s))
     (\<lambda>(a::64 word).
        L2_pre_post_read_write phantom_machine_state_' phantom_machine_state_'_update
          True (\<lambda>calls. {(r :: 32 signed word, calls @ [Suspend a]) | r. True}))
     (\<lambda>upd. locals_update (cupdate 1 upd))"
end
declare_prototype seL4_TCB_Suspend_body_def by read_write_confined

overloading seL4_TCB_Resume_body \<equiv> seL4_TCB_Resume_body
begin
definition
  "seL4_TCB_Resume_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. clookup 0 (locals s))
     (\<lambda>(a::64 word).
        L2_pre_post_read_write phantom_machine_state_' phantom_machine_state_'_update
          True (\<lambda>calls. {(r :: 32 signed word, calls @ [Resume a]) | r. True}))
     (\<lambda>upd. locals_update (cupdate 1 upd))"
end
declare_prototype seL4_TCB_Resume_body_def by read_write_confined

overloading seL4_TCB_SetPriority_body \<equiv> seL4_TCB_SetPriority_body
begin
definition
  "seL4_TCB_SetPriority_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s)))
     (\<lambda>(a::64 word, b::64 word, c::64 word).
        L2_pre_post_read_write phantom_machine_state_' phantom_machine_state_'_update
          True (\<lambda>calls. {(r :: 32 signed word, calls @ [SetPriority a b c]) | r. True}))
     (\<lambda>upd. locals_update (cupdate 3 upd))"
end
declare_prototype seL4_TCB_SetPriority_body_def by read_write_confined

overloading seL4_ARM_Page_Map_body \<equiv> seL4_ARM_Page_Map_body
begin
definition
  "seL4_ARM_Page_Map_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s), clookup 3 (locals s), clookup 4 (locals s)))
     (\<lambda>(a::64 word, b::64 word, c::64 word, d::seL4_CapRights_t_C, e::64 word).
        L2_pre_post_read_write phantom_machine_state_' phantom_machine_state_'_update
          True (\<lambda>calls. {(r :: 32 signed word, calls @ [Map a b c (rights_word d) e]) | r. True}))
     (\<lambda>upd. locals_update (cupdate 5 upd))"
end
declare_prototype seL4_ARM_Page_Map_body_def by read_write_confined

overloading seL4_ARM_Page_Unmap_body \<equiv> seL4_ARM_Page_Unmap_body
begin
definition
  "seL4_ARM_Page_Unmap_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. clookup 0 (locals s))
     (\<lambda>(a::64 word).
        L2_pre_post_read_write phantom_machine_state_' phantom_machine_state_'_update
          True (\<lambda>calls. {(r :: 32 signed word, calls @ [Unmap a]) | r. True}))
     (\<lambda>upd. locals_update (cupdate 1 upd))"
end
declare_prototype seL4_ARM_Page_Unmap_body_def by read_write_confined

text \<open>
  These two let other programs run, so any memory may change. In particular, a server may answer
  in its mailbox.
\<close>

overloading seL4_Signal_body \<equiv> seL4_Signal_body
begin
definition
  "seL4_Signal_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. clookup 0 (locals s))
     (\<lambda>(a::64 word).
        L2_pre_post True (\<lambda>s. {(r :: unit, t). \<exists>mem.
          t = t_hrs_'_update (hrs_mem_update (\<lambda>_. mem))
                (phantom_machine_state_'_update (\<lambda>calls. calls @ [Signal a]) s)}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype seL4_Signal_body_def by (read_write_confined?)

overloading seL4_Yield_body \<equiv> seL4_Yield_body
begin
definition
  "seL4_Yield_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. ())
     (\<lambda>(_::unit).
        L2_pre_post True (\<lambda>s. {(r :: unit, t). \<exists>mem.
          t = t_hrs_'_update (hrs_mem_update (\<lambda>_. mem))
                (phantom_machine_state_'_update (\<lambda>calls. calls @ [Yield]) s)}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype seL4_Yield_body_def by (read_write_confined?)

autocorres [ts_rules = nondet, scope =
  agentic_plat_set_tcb agentic_plat_set_buffer agentic_plat_set_store agentic_plat_set_frame
  agentic_plat_set_cspace agentic_plat_add_slot agentic_plat_set_endpoint agentic_plat_suspend
  agentic_plat_resume agentic_plat_install agentic_plat_revoke agentic_plat_narrow
  agentic_plat_cut_off agentic_plat_map agentic_plat_unmap agentic_plat_wipe
  agentic_plat_ask_server] "platform_sel4.c"

end
