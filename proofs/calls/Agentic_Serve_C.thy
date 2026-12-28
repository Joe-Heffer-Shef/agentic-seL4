(*
 * Parse and abstract sandbox/monitor/src/serve.c with AutoCorres2.
 *)

theory Agentic_Serve_C
  imports Agentic_Kernel_Calls AutoCorres2_Main.AutoCorres_Main
begin

include_C_file "../refinement/c-include/stdbool.h" for "serve.c"
include_C_file "../refinement/c-include/stdint.h" for "serve.c"
include_C_file "c-include/stddef.h" for "serve.c"
include_C_file "c-include/utils/util.h" for "serve.c"
include_C_file "../../sandbox/tests/kernel/sel4/sel4.h" for "serve.c"
include_C_file "../../sandbox/monitor/include/agentic/monitor.h" for "serve.c"
include_C_file "../../sandbox/monitor/include/agentic/core.h" for "serve.c"
include_C_file "../../sandbox/monitor/include/agentic/platform.h" for "serve.c"
include_C_file "../../sandbox/monitor/include/agentic/serve.h" for "serve.c"
include_C_file "../../sandbox/monitor/include/agentic/arch.h" for "serve.c"
include_C_file "../../sandbox/tools/include/agentic/tool.h" for "serve.c"

new_C_include_dir "../refinement/c-include"
new_C_include_dir "c-include"
new_C_include_dir "../../sandbox/tests/kernel"
new_C_include_dir "../../sandbox/monitor/include"
new_C_include_dir "../../sandbox/tools/include"

install_C_file "../../sandbox/monitor/src/serve.c" [machinety="kernel_call list"]

init-autocorres [skip_heap_abs] "serve.c"

definition info_word :: "seL4_MessageInfo_t_C \<Rightarrow> 64 word" where
  "info_word i = seL4_MessageInfo_t_C.words_C i.[0]"

text \<open>
  Waiting lets other programs run, so any memory may change. \<open>agentic_dispatch\<close> may do anything to
  memory and make any calls of its own: \<open>Agentic_Platform_Calls\<close> says which. Here they are not
  recorded, so what is left is what \<open>serve.c\<close> does itself.
\<close>

overloading seL4_GetMR_body \<equiv> seL4_GetMR_body
begin
definition
  "seL4_GetMR_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. clookup 0 (locals s))
     (\<lambda>(i :: 32 signed word). L2_pre_post True (\<lambda>s. {(r :: 64 word, t). t = s}))
     (\<lambda>upd. locals_update (cupdate 1 upd))"
end
declare_prototype seL4_GetMR_body_def by (read_write_confined?)

overloading seL4_SetMR_body \<equiv> seL4_SetMR_body
begin
definition
  "seL4_SetMR_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s)))
     (\<lambda>(i :: 32 signed word, v :: 64 word). L2_pre_post True (\<lambda>s. {(r :: unit, t). t = s}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype seL4_SetMR_body_def by (read_write_confined?)

overloading seL4_Recv_body \<equiv> seL4_Recv_body
begin
definition
  "seL4_Recv_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s)))
     (\<lambda>(e :: 64 word, sender :: 64 word ptr). L2_pre_post (sender = NULL) (\<lambda>s. {(r :: seL4_MessageInfo_t_C, t). (\<exists>mem. t = t_hrs_'_update (hrs_mem_update (\<lambda>_. mem))
          (phantom_machine_state_'_update (\<lambda>calls. calls @ [Recv e]) s))}))
     (\<lambda>upd. locals_update (cupdate 2 upd))"
end
declare_prototype seL4_Recv_body_def by (read_write_confined?)

overloading seL4_ReplyRecv_body \<equiv> seL4_ReplyRecv_body
begin
definition
  "seL4_ReplyRecv_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s)))
     (\<lambda>(e :: 64 word, info :: seL4_MessageInfo_t_C, sender :: 64 word ptr). L2_pre_post (sender = NULL) (\<lambda>s. {(r :: seL4_MessageInfo_t_C, t). (\<exists>mem. t = t_hrs_'_update (hrs_mem_update (\<lambda>_. mem))
          (phantom_machine_state_'_update (\<lambda>calls. calls @ [ReplyRecv e (info_word info)]) s))}))
     (\<lambda>upd. locals_update (cupdate 3 upd))"
end
declare_prototype seL4_ReplyRecv_body_def by (read_write_confined?)

overloading agentic_dispatch_body \<equiv> agentic_dispatch_body
begin
definition
  "agentic_dispatch_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s), clookup 3 (locals s)))
     (\<lambda>(m :: agentic_monitor_C ptr, op :: 64 word, args :: 64 word ptr, count :: 32 word). L2_pre_post True (\<lambda>s. {(r :: agentic_reply_C, t). \<exists>mem. t = t_hrs_'_update (hrs_mem_update (\<lambda>_. mem)) s}))
     (\<lambda>upd. locals_update (cupdate 4 upd))"
end
declare_prototype agentic_dispatch_body_def by (read_write_confined?)

autocorres [ts_rules = nondet, scope = answer agentic_serve] "serve.c"

end
