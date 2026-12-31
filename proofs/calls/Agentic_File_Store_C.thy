(*
 * Reads sandbox/tools/file-store/tool.c with AutoCorres2.
 *)

theory Agentic_File_Store_C
  imports AutoCorres2_Main.AutoCorres_Main
begin

include_C_file "../refinement/c-include/stdbool.h" for "file_store.c"
include_C_file "../refinement/c-include/stdint.h" for "file_store.c"
include_C_file "c-include/stddef.h" for "file_store.c"
include_C_file "../../sandbox/monitor/include/agentic/monitor.h" for "file_store.c"
include_C_file "../../sandbox/tools/include/agentic/tool.h" for "file_store.c"
include_C_file "../../sandbox/tools/include/agentic/file_store.h" for "file_store.c"
include_C_file "../../sandbox/tools/file-store/tool.c" for "file_store.c"

new_C_include_dir "../refinement/c-include"
new_C_include_dir "c-include"
new_C_include_dir "../../sandbox/monitor/include"
new_C_include_dir "../../sandbox/tools/include"

install_C_file "file_store.c"

autocorres [skip_heap_abs, ts_rules = nondet, scope = nothing_to_drop] "file_store.c"

end
