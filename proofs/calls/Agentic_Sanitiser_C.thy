(*
 * Reads sandbox/tools/sanitiser/tool.c with AutoCorres2, and says what the functions of
 * dispatch.c do that it uses. proof/Agentic_Clean_Up.thy proves that they do this.
 *)

theory Agentic_Sanitiser_C
  imports AutoCorres2_Main.AutoCorres_Main
begin

include_C_file "../refinement/c-include/stdbool.h" for "sanitiser.c"
include_C_file "../refinement/c-include/stdint.h" for "sanitiser.c"
include_C_file "c-include/stddef.h" for "sanitiser.c"
include_C_file "../../sandbox/monitor/include/agentic/monitor.h" for "sanitiser.c"
include_C_file "../../sandbox/tools/include/agentic/tool.h" for "sanitiser.c"
include_C_file "../../sandbox/tools/include/agentic/sanitiser.h" for "sanitiser.c"
include_C_file "../../sandbox/tools/sanitiser/tool.c" for "sanitiser.c"

new_C_include_dir "../refinement/c-include"
new_C_include_dir "c-include"
new_C_include_dir "../../sandbox/monitor/include"
new_C_include_dir "../../sandbox/tools/include"

text \<open>What the server's own code does not decide: where its page for output is, and what clients wrote.\<close>

record outside =
  sink_page :: "unit ptr"
  taken :: "(64 word \<times> 8 word list) list"

install_C_file "sanitiser.c" [machinety=outside]

init-autocorres [skip_heap_abs] "sanitiser.c"

overloading agentic_tool_sink_body \<equiv> agentic_tool_sink_body
begin
definition
  "agentic_tool_sink_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. ())
     (\<lambda>(_::unit). L2_pre_post True (\<lambda>s. {(r :: unit ptr, t). t = s \<and> r = sink_page (phantom_machine_state_' s)}))
     (\<lambda>upd. locals_update (cupdate 0 upd))"
end
declare_prototype agentic_tool_sink_body_def by (read_write_confined?)

overloading agentic_tool_take_body \<equiv> agentic_tool_take_body
begin
definition
  "agentic_tool_take_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s)))
     (\<lambda>(badge :: 64 word, to :: 8 word ptr, n :: 64 word). L2_pre_post True (\<lambda>s. {(r :: 8 word, t).
        r = 0 \<and> t = s \<or>
        r = 1 \<and> (\<exists>bytes. length bytes = unat n \<and>
          t = t_hrs_'_update (hrs_mem_update (heap_update_list (ptr_val to) bytes))
                (phantom_machine_state_'_update (taken_update (\<lambda>l. l @ [(badge, bytes)])) s))}))
     (\<lambda>upd. locals_update (cupdate 3 upd))"
end
declare_prototype agentic_tool_take_body_def by (read_write_confined?)

overloading agentic_tool_wipe_body \<equiv> agentic_tool_wipe_body
begin
definition
  "agentic_tool_wipe_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s)))
     (\<lambda>(p :: 8 word ptr, n :: 64 word). L2_pre_post True (\<lambda>s. {(r :: unit, t).
        t = t_hrs_'_update (hrs_mem_update (heap_update_list (ptr_val p) (replicate (unat n) 0))) s}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype agentic_tool_wipe_body_def by (read_write_confined?)

autocorres [ts_rules = nondet, scope = handle close_badge] "sanitiser.c"

end
