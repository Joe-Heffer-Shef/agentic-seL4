(*
 * Parse and abstract sandbox/system/src/start.c with AutoCorres2, and say what the functions that
 * it calls do there: each call is added to a list.
 *)

theory Agentic_Start_C
  imports Agentic_Kernel_Calls AutoCorres2_Main.AutoCorres_Main
begin

section \<open>What the start does\<close>

text \<open>
  \<open>start.c\<close> makes kernel calls itself, and calls functions of \<open>platform_sel4.c\<close> and \<open>serve.c\<close>, which
  have proofs of their own. The \<open>Tells\<close> are the functions of \<open>serve.h\<close> that say what a slot or an
  address is for. \<open>Maps\<close> is \<open>agentic_plat_map\<close>, and \<open>Serves\<close> is the loop that answers requests.
\<close>

datatype (plugins only: code size) start_event =
    Makes kernel_call
  | Tells_Thread "32 word" cptr
  | Tells_CNode "32 word" cptr "8 word" "64 word"
  | Tells_Slot cptr
  | Tells_Endpoint "32 word" cptr cptr "64 word"
  | Tells_Buffer "32 word" "64 word"
  | Tells_Store "32 word"
  | Tells_Frame "32 word" "32 word" cptr cptr "64 word"
  | Maps "32 word" "32 word" "32 word"
  | Serves cptr

include_C_file "../refinement/c-include/stdbool.h" for "start.c"
include_C_file "../refinement/c-include/stdint.h" for "start.c"
include_C_file "c-include/stddef.h" for "start.c"
include_C_file "c-include/stdio.h" for "start.c"
include_C_file "c-include/utils/util.h" for "start.c"
include_C_file "c-include/sel4utils/util.h" for "start.c"
include_C_file "../../sandbox/tests/kernel/sel4/sel4.h" for "start.c"
include_C_file "../../sandbox/tests/kernel/sel4utils/sel4_zf_logif.h" for "start.c"
include_C_file "../../sandbox/tests/kernel/utils/zf_log.h" for "start.c"
include_C_file "../../sandbox/tests/kernel/utils/zf_log_if.h" for "start.c"
include_C_file "../../sandbox/monitor/include/agentic/monitor.h" for "start.c"
include_C_file "../../sandbox/monitor/include/agentic/core.h" for "start.c"
include_C_file "../../sandbox/monitor/include/agentic/platform.h" for "start.c"
include_C_file "../../sandbox/monitor/include/agentic/serve.h" for "start.c"
include_C_file "../../sandbox/tools/include/agentic/tool.h" for "start.c"
include_C_file "../../sandbox/system/include/agentic/console.h" for "start.c"
include_C_file "../../sandbox/system/include/agentic/snapshot.h" for "start.c"
include_C_file "../../sandbox/system/include/agentic/start.h" for "start.c"
include_C_file "../../sandbox/system/include/agentic/system.h" for "start.c"

new_C_include_dir "../refinement/c-include"
new_C_include_dir "c-include"
new_C_include_dir "../../sandbox/tests/kernel"
new_C_include_dir "../../sandbox/monitor/include"
new_C_include_dir "../../sandbox/tools/include"
new_C_include_dir "../../sandbox/system/include"

install_C_file "../../sandbox/system/src/start.c" [machinety="start_event list"]

init-autocorres [skip_heap_abs] "start.c"

section \<open>The tables that the start reads\<close>

text \<open>
  \<open>agentic_start\<close> points to tables that the image's description is turned into. They are constants, as
  it is itself, in memory that no program can write to. So whatever the functions below do, they stay
  the same. \<open>others_ran es s t\<close> says this, and that \<open>es\<close> is added to the list.
\<close>

definition table :: "'a :: c_type ptr \<Rightarrow> 32 word \<Rightarrow> addr set" where
  "table p n = (\<Union>i < unat n. ptr_span (p +\<^sub>p int i))"

definition tables :: "agentic_start_C \<Rightarrow> addr set" where
  "tables a = ptr_span agentic_start_' \<union> table (domains_C a) (domain_count_C a) \<union> table (setups_C a) (object_count_C a)
     \<union> table (objects_C a) (object_count_C a) \<union> table (windows_C a) (window_count_C a)"

definition start_of :: "globals \<Rightarrow> agentic_start_C" where
  "start_of s = h_val (hrs_mem (t_hrs_' s)) agentic_start_'"

definition others_ran :: "start_event list \<Rightarrow> globals \<Rightarrow> globals \<Rightarrow> bool" where
  "others_ran es s t \<longleftrightarrow> (\<exists>mem. (\<forall>x \<in> tables (start_of s). mem x = hrs_mem (t_hrs_' s) x)
     \<and> t = t_hrs_'_update (hrs_mem_update (\<lambda>_. mem)) (phantom_machine_state_'_update (\<lambda>a. a @ es) s))"

definition rights_word :: "seL4_CapRights_t_C \<Rightarrow> 64 word" where
  "rights_word r = seL4_CapRights_t_C.words_C r.[0]"

section \<open>What each function does\<close>

text \<open>Each may return anything, so a kernel call may also fail.\<close>

overloading agentic_console_open_body \<equiv> agentic_console_open_body
begin
definition
  "agentic_console_open_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. clookup 0 (locals s))
     (\<lambda>(page :: 64 word). L2_pre_post True (\<lambda>s. {(r :: unit, t). others_ran [] s t}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype agentic_console_open_body_def by (read_write_confined?)

overloading agentic_set_up_body \<equiv> agentic_set_up_body
begin
definition
  "agentic_set_up_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s), clookup 3 (locals s), clookup 4 (locals s)))
     (\<lambda>(m :: agentic_monitor_C ptr, pds :: 32 word, setups :: agentic_object_setup_C ptr, objects :: 32 word, labels :: 8 word). L2_pre_post True (\<lambda>s. {(r :: 8 word, t). others_ran [] s t}))
     (\<lambda>upd. locals_update (cupdate 5 upd))"
end
declare_prototype agentic_set_up_body_def by (read_write_confined?)

overloading agentic_plat_set_tcb_body \<equiv> agentic_plat_set_tcb_body
begin
definition
  "agentic_plat_set_tcb_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s)))
     (\<lambda>(pd :: 32 word, tcb :: 64 word). L2_pre_post True (\<lambda>s. {(r :: unit, t). others_ran [Tells_Thread pd tcb] s t}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype agentic_plat_set_tcb_body_def by (read_write_confined?)

overloading agentic_plat_set_cspace_body \<equiv> agentic_plat_set_cspace_body
begin
definition
  "agentic_plat_set_cspace_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s), clookup 3 (locals s)))
     (\<lambda>(pd :: 32 word, cnode :: 64 word, bits :: 8 word, first :: 64 word). L2_pre_post True (\<lambda>s. {(r :: unit, t). others_ran [Tells_CNode pd cnode bits first] s t}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype agentic_plat_set_cspace_body_def by (read_write_confined?)

overloading agentic_plat_add_slot_body \<equiv> agentic_plat_add_slot_body
begin
definition
  "agentic_plat_add_slot_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. clookup 0 (locals s))
     (\<lambda>(slot :: 64 word). L2_pre_post True (\<lambda>s. {(r :: unit, t). others_ran [Tells_Slot slot] s t}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype agentic_plat_add_slot_body_def by (read_write_confined?)

overloading agentic_plat_set_endpoint_body \<equiv> agentic_plat_set_endpoint_body
begin
definition
  "agentic_plat_set_endpoint_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s), clookup 3 (locals s)))
     (\<lambda>(ob :: 32 word, ep :: 64 word, signal :: 64 word, box :: agentic_tool_mailbox_C ptr). L2_pre_post True (\<lambda>s. {(r :: unit, t). others_ran [Tells_Endpoint ob ep signal (ptr_val box)] s t}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype agentic_plat_set_endpoint_body_def by (read_write_confined?)

overloading agentic_plat_set_buffer_body \<equiv> agentic_plat_set_buffer_body
begin
definition
  "agentic_plat_set_buffer_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s)))
     (\<lambda>(ob :: 32 word, view :: unit ptr). L2_pre_post True (\<lambda>s. {(r :: unit, t). others_ran [Tells_Buffer ob (ptr_val view)] s t}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype agentic_plat_set_buffer_body_def by (read_write_confined?)

overloading agentic_plat_set_store_body \<equiv> agentic_plat_set_store_body
begin
definition
  "agentic_plat_set_store_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. clookup 0 (locals s))
     (\<lambda>(ob :: 32 word). L2_pre_post True (\<lambda>s. {(r :: unit, t). others_ran [Tells_Store ob] s t}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype agentic_plat_set_store_body_def by (read_write_confined?)

overloading agentic_plat_set_frame_body \<equiv> agentic_plat_set_frame_body
begin
definition
  "agentic_plat_set_frame_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s), clookup 3 (locals s), clookup 4 (locals s)))
     (\<lambda>(ob :: 32 word, pd :: 32 word, frame :: 64 word, space :: 64 word, vaddr :: 64 word). L2_pre_post True (\<lambda>s. {(r :: unit, t). others_ran [Tells_Frame ob pd frame space vaddr] s t}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype agentic_plat_set_frame_body_def by (read_write_confined?)

overloading agentic_plat_map_body \<equiv> agentic_plat_map_body
begin
definition
  "agentic_plat_map_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s)))
     (\<lambda>(pd :: 32 word, ob :: 32 word, rights :: 32 word). L2_pre_post True (\<lambda>s. {(r :: 8 word, t). others_ran [Maps pd ob rights] s t}))
     (\<lambda>upd. locals_update (cupdate 3 upd))"
end
declare_prototype agentic_plat_map_body_def by (read_write_confined?)

overloading agentic_serve_body \<equiv> agentic_serve_body
begin
definition
  "agentic_serve_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s)))
     (\<lambda>(m :: agentic_monitor_C ptr, control :: 64 word). L2_pre_post True (\<lambda>s. {(r :: unit, t). others_ran [Serves control] s t}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype agentic_serve_body_def by (read_write_confined?)

overloading seL4_CNode_Copy_body \<equiv> seL4_CNode_Copy_body
begin
definition
  "seL4_CNode_Copy_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s), clookup 3 (locals s), clookup 4 (locals s), clookup 5 (locals s), clookup 6 (locals s)))
     (\<lambda>(root :: 64 word, i :: 64 word, k :: 8 word, source :: 64 word, j :: 64 word, l :: 8 word, rights :: seL4_CapRights_t_C). L2_pre_post True (\<lambda>s. {(r :: 32 signed word, t). others_ran [Makes (Copy root i k source j l (rights_word rights))] s t}))
     (\<lambda>upd. locals_update (cupdate 7 upd))"
end
declare_prototype seL4_CNode_Copy_body_def by (read_write_confined?)

text \<open>
  Reading a thread's registers also writes to the place that the caller names, and nowhere else.
\<close>

overloading seL4_TCB_ReadRegisters_body \<equiv> seL4_TCB_ReadRegisters_body
begin
definition
  "seL4_TCB_ReadRegisters_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s), clookup 3 (locals s), clookup 4 (locals s)))
     (\<lambda>(thread :: 64 word, suspend :: 32 signed word, flags :: 8 word, count :: 64 word, regs :: seL4_UserContext_C ptr).
        L2_pre_post (c_guard regs) (\<lambda>s. {(r :: 32 signed word, t). \<exists>v. t = t_hrs_'_update (hrs_mem_update (heap_update regs v))
          (phantom_machine_state_'_update (\<lambda>es. es @ [Makes (ReadRegisters thread (UCAST(32 signed \<rightarrow> 64) suspend) count)]) s)}))
     (\<lambda>upd. locals_update (cupdate 5 upd))"
end
declare_prototype seL4_TCB_ReadRegisters_body_def by (read_write_confined?)

autocorres [ts_rules = nondet, scope = main] "start.c"

end
