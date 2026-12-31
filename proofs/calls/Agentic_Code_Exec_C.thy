(*
 * Reads sandbox/tools/code-exec/tool.c with AutoCorres2, and says what the
 * function of dispatch.c does that a clean-up uses. proof/Agentic_Clean_Up.thy proves that it does this.
 *)

theory Agentic_Code_Exec_C
  imports AutoCorres2_Main.AutoCorres_Main
begin

include_C_file "../refinement/c-include/stdbool.h" for "code_exec.c"
include_C_file "../refinement/c-include/stdint.h" for "code_exec.c"
include_C_file "c-include/stddef.h" for "code_exec.c"
include_C_file "../../sandbox/monitor/include/agentic/monitor.h" for "code_exec.c"
include_C_file "../../sandbox/tools/include/agentic/tool.h" for "code_exec.c"
include_C_file "../../sandbox/tools/include/agentic/code_exec.h" for "code_exec.c"
include_C_file "../../sandbox/tools/code-exec/interpreter.h" for "code_exec.c"
include_C_file "../../sandbox/tools/code-exec/tool.c" for "code_exec.c"

new_C_include_dir "../refinement/c-include"
new_C_include_dir "c-include"
new_C_include_dir "../../sandbox/monitor/include"
new_C_include_dir "../../sandbox/tools/include"

install_C_file "code_exec.c"

init-autocorres [skip_heap_abs] "code_exec.c"

overloading agentic_tool_wipe_body \<equiv> agentic_tool_wipe_body
begin
definition
  "agentic_tool_wipe_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s)))
     (\<lambda>(bytes :: 8 word ptr, n :: 64 word). L2_pre_post True (\<lambda>s. {(r :: unit, t).
        t = t_hrs_'_update (hrs_mem_update (heap_update_list (ptr_val bytes) (replicate (unat n) 0))) s}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype agentic_tool_wipe_body_def by (read_write_confined?)

autocorres [ts_rules = nondet, scope = drain abort_client] "code_exec.c"

end
