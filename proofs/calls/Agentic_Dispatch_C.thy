(*
 * Reads sandbox/tools/common/dispatch.c, the code that all tool servers share, with AutoCorres2,
 * together with a tool that may do anything (any_tool.c).
 *)

theory Agentic_Dispatch_C
  imports AutoCorres2_Main.AutoCorres_Main
begin

include_C_file "../refinement/c-include/stdbool.h" for "any_tool.c"
include_C_file "../refinement/c-include/stdint.h" for "any_tool.c"
include_C_file "c-include/stddef.h" for "any_tool.c"
include_C_file "../../sandbox/monitor/include/agentic/monitor.h" for "any_tool.c"
include_C_file "../../sandbox/tools/include/agentic/tool.h" for "any_tool.c"
include_C_file "../../sandbox/tools/common/dispatch.c" for "any_tool.c"

new_C_include_dir "../refinement/c-include"
new_C_include_dir "c-include"
new_C_include_dir "../../sandbox/monitor/include"
new_C_include_dir "../../sandbox/tools/include"

text \<open>
  A tool of which nothing is known. Each of its functions can write anything in memory, apart from
  the addresses in \<open>fixed\<close>, and return anything. \<open>asked\<close> lists the calls, with what was returned, and
  \<open>left\<close> is the memory that the last one left behind.
\<close>

datatype (plugins only: code) asked = Drain "64 word" bool | Abort "64 word" bool | Handle "64 word" "64 word" "64 word"

record outside =
  asked :: "asked list"
  left :: "64 word \<Rightarrow> 8 word"
  fixed :: "64 word set"

install_C_file "any_tool.c" [machinety=outside]

init-autocorres [skip_heap_abs] "any_tool.c"

definition does_anything :: "asked \<Rightarrow> globals \<Rightarrow> globals set" where
  "does_anything a s = {t. \<exists>m. (\<forall>x \<in> fixed (phantom_machine_state_' s). m x = hrs_mem (t_hrs_' s) x) \<and>
     t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m))
       (phantom_machine_state_'_update (\<lambda>p. p\<lparr>asked := asked p @ [a], left := m\<rparr>) s)}"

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
     (\<lambda>(badge :: 64 word, request :: 64 word, reply :: agentic_tool_reply_C ptr).
        L2_pre_post True (\<lambda>s. {(r :: unit, t). t \<in> does_anything (Handle badge request (ptr_val reply)) s}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype any_handle_body_def by (read_write_confined?)

autocorres [ts_rules = nondet, scope = agentic_tool_clean_up agentic_tool_next_answer agentic_tool_answer agentic_tool_holds
  agentic_tool_take agentic_tool_put agentic_tool_wipe agentic_tool_sink] "any_tool.c"

end
