(*
 * Reads sandbox/tools/common/dispatch.c and main.c, the code that all tool servers share, with
 * AutoCorres2, together with a tool that may do anything (any_tool.c).
 *)

theory Agentic_Dispatch_C
  imports Agentic_Tool_Contracts AutoCorres2_Main.AutoCorres_Main
begin

include_C_file "../refinement/c-include/stdbool.h" for "any_tool.c"
include_C_file "../refinement/c-include/stdint.h" for "any_tool.c"
include_C_file "c-include/stddef.h" for "any_tool.c"
include_C_file "../../sandbox/monitor/include/agentic/monitor.h" for "any_tool.c"
include_C_file "../../sandbox/tools/include/agentic/tool.h" for "any_tool.c"
include_C_file "../../sandbox/tools/include/agentic/link.h" for "any_tool.c"
include_C_file "../../sandbox/tools/common/dispatch.c" for "any_tool.c"
include_C_file "../../sandbox/tools/common/main.c" for "any_tool.c"
include_C_file "../../sandbox/tests/kernel/sel4/sel4.h" for "any_tool.c"
include_C_file "c-include/stdio.h" for "any_tool.c"
include_C_file "c-include/stdlib.h" for "any_tool.c"

new_C_include_dir "../refinement/c-include"
new_C_include_dir "c-include"
new_C_include_dir "../../sandbox/monitor/include"
new_C_include_dir "../../sandbox/tools/include"
new_C_include_dir "../../sandbox/tests/kernel"

section \<open>What the code outside these files does\<close>

text \<open>
  A tool of which nothing is known. Each of its functions can write anything in memory, apart from
  the addresses in \<open>fixed\<close>, and return anything. \<open>asked\<close> lists the calls, with what was returned, and
  \<open>left\<close> is the memory that the last one left behind.

  \<open>calls\<close> lists the calls to the kernel. \<open>message\<close> is what the server has put into the message registers. While the
  kernel does what it is asked, other programs can run. They can write anywhere but in \<open>own\<close>, the server's private memory.
\<close>

datatype (plugins only: code) asked = Drain "64 word" bool | Abort "64 word" bool | Handle "64 word" "64 word" "64 word" | Signal "64 word"

record outside =
  asked :: "asked list"
  left :: "64 word \<Rightarrow> 8 word"
  fixed :: "64 word set"
  calls :: "server_call list"
  message :: "int \<Rightarrow> 64 word"
  own :: "64 word set"

install_C_file "any_tool.c" [machinety=outside]

init-autocorres [skip_heap_abs] "any_tool.c"

definition does_anything :: "asked \<Rightarrow> globals \<Rightarrow> globals set" where
  "does_anything a s = {t. \<exists>m. (\<forall>x \<in> fixed (phantom_machine_state_' s). m x = hrs_mem (t_hrs_' s) x) \<and>
     t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m))
       (phantom_machine_state_'_update (\<lambda>p. p\<lparr>asked := asked p @ [a], left := m\<rparr>) s)}"

definition kernel_runs :: "((int \<Rightarrow> 64 word) \<Rightarrow> server_call) \<Rightarrow> globals \<Rightarrow> globals set" where
  "kernel_runs c s = {t. \<exists>m. (\<forall>x \<in> own (phantom_machine_state_' s). m x = hrs_mem (t_hrs_' s) x) \<and>
     t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m))
       (phantom_machine_state_'_update (\<lambda>p. p\<lparr>calls := calls p @ [c (message p)]\<rparr>) s)}"

definition puts :: "32 signed word \<Rightarrow> 64 word \<Rightarrow> globals \<Rightarrow> globals set" where
  "puts i v s = {phantom_machine_state_'_update (\<lambda>p. p\<lparr>message := (message p)(sint i := v)\<rparr>) s}"

definition info_word :: "seL4_MessageInfo_t_C \<Rightarrow> 64 word" where
  "info_word i = seL4_MessageInfo_t_C.words_C i.[0]"

overloading any_drain_body \<equiv> any_drain_body
begin
definition
  "any_drain_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. clookup 0 (locals s))
     (\<lambda>badge :: 64 word. L2_pre_post True (\<lambda>s. {(r :: 8 word, t). t \<in> does_anything (Drain badge (r \<noteq> 0)) s}))
     (\<lambda>upd. locals_update (cupdate 1 upd))"
end
declare_prototype any_drain_body_def by (read_write_confined?)

overloading any_abort_body \<equiv> any_abort_body
begin
definition
  "any_abort_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. clookup 0 (locals s))
     (\<lambda>badge :: 64 word. L2_pre_post True (\<lambda>s. {(r :: 8 word, t). t \<in> does_anything (Abort badge (r \<noteq> 0)) s}))
     (\<lambda>upd. locals_update (cupdate 1 upd))"
end
declare_prototype any_abort_body_def by (read_write_confined?)

overloading any_handle_body \<equiv> any_handle_body
begin
definition
  "any_handle_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s)))
     (\<lambda>(badge :: 64 word, request :: 64 word, reply :: agentic_tool_reply_C ptr). L2_pre_post True (\<lambda>s. {(r :: unit, t). t \<in> does_anything (Handle badge request (ptr_val reply)) s}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype any_handle_body_def by (read_write_confined?)

overloading any_signal_body \<equiv> any_signal_body
begin
definition
  "any_signal_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. clookup 0 (locals s))
     (\<lambda>which :: 64 word. L2_pre_post True (\<lambda>s. {(r :: unit, t). t \<in> does_anything (Signal which) s}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype any_signal_body_def by (read_write_confined?)

overloading seL4_GetMR_body \<equiv> seL4_GetMR_body
begin
definition
  "seL4_GetMR_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. clookup 0 (locals s))
     (\<lambda>i :: 32 signed word. L2_pre_post True (\<lambda>s. {(r :: 64 word, t). t = s}))
     (\<lambda>upd. locals_update (cupdate 1 upd))"
end
declare_prototype seL4_GetMR_body_def by (read_write_confined?)

overloading seL4_SetMR_body \<equiv> seL4_SetMR_body
begin
definition
  "seL4_SetMR_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s)))
     (\<lambda>(i :: 32 signed word, v :: 64 word). L2_pre_post True (\<lambda>s. {(r :: unit, t). t \<in> puts i v s}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype seL4_SetMR_body_def by (read_write_confined?)

overloading seL4_Recv_body \<equiv> seL4_Recv_body
begin
definition
  "seL4_Recv_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s)))
     (\<lambda>(e :: 64 word, sender :: 64 word ptr). L2_pre_post True (\<lambda>s. {(r :: seL4_MessageInfo_t_C, t). t \<in> kernel_runs (\<lambda>_. Receives e) s}))
     (\<lambda>upd. locals_update (cupdate 2 upd))"
end
declare_prototype seL4_Recv_body_def by (read_write_confined?)

overloading seL4_ReplyRecv_body \<equiv> seL4_ReplyRecv_body
begin
definition
  "seL4_ReplyRecv_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s)))
     (\<lambda>(e :: 64 word, info :: seL4_MessageInfo_t_C, sender :: 64 word ptr). L2_pre_post True (\<lambda>s. {(r :: seL4_MessageInfo_t_C, t). t \<in> kernel_runs (\<lambda>m. Replies_Receives e (info_word info) (map m [0..3])) s}))
     (\<lambda>upd. locals_update (cupdate 3 upd))"
end
declare_prototype seL4_ReplyRecv_body_def by (read_write_confined?)

overloading seL4_Send_body \<equiv> seL4_Send_body
begin
definition
  "seL4_Send_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s)))
     (\<lambda>(e :: 64 word, info :: seL4_MessageInfo_t_C). L2_pre_post True (\<lambda>s. {(r :: unit, t). t \<in> kernel_runs (\<lambda>m. Sends e (info_word info) (map m [0..3])) s}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype seL4_Send_body_def by (read_write_confined?)

overloading seL4_Signal_body \<equiv> seL4_Signal_body
begin
definition
  "seL4_Signal_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. clookup 0 (locals s))
     (\<lambda>e :: 64 word. L2_pre_post True (\<lambda>s. {(r :: unit, t). t \<in> kernel_runs (\<lambda>_. Signals e) s}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype seL4_Signal_body_def by (read_write_confined?)

overloading seL4_CNode_Delete_body \<equiv> seL4_CNode_Delete_body
begin
definition
  "seL4_CNode_Delete_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s)))
     (\<lambda>(root :: 64 word, index :: 64 word, depth :: 8 word). L2_pre_post True (\<lambda>s. {(r :: 32 signed word, t). t \<in> kernel_runs (\<lambda>_. Deletes root index depth (r = 0)) s}))
     (\<lambda>upd. locals_update (cupdate 3 upd))"
end
declare_prototype seL4_CNode_Delete_body_def by (read_write_confined?)

overloading seL4_CNode_SaveCaller_body \<equiv> seL4_CNode_SaveCaller_body
begin
definition
  "seL4_CNode_SaveCaller_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s)))
     (\<lambda>(root :: 64 word, index :: 64 word, depth :: 8 word). L2_pre_post True (\<lambda>s. {(r :: 32 signed word, t). t \<in> kernel_runs (\<lambda>_. Saves_Caller root index depth (r = 0)) s}))
     (\<lambda>upd. locals_update (cupdate 3 upd))"
end
declare_prototype seL4_CNode_SaveCaller_body_def by (read_write_confined?)

overloading strtoul_body \<equiv> strtoul_body
begin
definition
  "strtoul_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s)))
     (\<lambda>(string_at :: 8 signed word ptr, ends :: 8 signed word ptr ptr, base :: 32 signed word). L2_pre_post True (\<lambda>s. {(r :: 64 word, t). t = s}))
     (\<lambda>upd. locals_update (cupdate 3 upd))"
end
declare_prototype strtoul_body_def by (read_write_confined?)

autocorres [ts_rules = nondet, no_signed_word_abs = seL4_SetMR, scope = only_status is_repeated is_out_of_turn request agentic_tool_dispatch
  agentic_tool_clean_up agentic_tool_next_answer agentic_tool_answer agentic_tool_holds
  agentic_tool_take agentic_tool_put agentic_tool_wipe agentic_tool_sink
  agentic_tool_set_buffers agentic_tool_set_sink agentic_tool_set_private agentic_tool_set_link
  wake_network set_message answer_monitor send_answers argument set_link hold_caller serve_client take_signals
  any_wake any_tick set_up_tool serve_one main] "any_tool.c"

end
