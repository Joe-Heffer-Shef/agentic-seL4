(*
 * file-store starts each request as soon as it takes it, and keeps nothing for a client. So there is
 * nothing for a clean-up to drop (sandbox/tools/file-store/tool.c).
 *)

theory Agentic_File_Store
  imports Agentic_seL4_Platform_C.Agentic_File_Store_C
begin

theorem (in file_store_global_addresses) file_clean_up: "nothing_to_drop' badge = return 1"
  by (simp add: ts.nothing_to_drop'_def)

end
