(*
 * Reads sandbox/tools/credential-store/tool.c with AutoCorres2, and says what the function of
 * dispatch.c does that it uses. proof/Agentic_Clean_Up.thy proves that it does this.
 *)

theory Agentic_Credentials_C
  imports AutoCorres2_Main.AutoCorres_Main
begin

include_C_file "../refinement/c-include/stdbool.h" for "credential_store.c"
include_C_file "../refinement/c-include/stdint.h" for "credential_store.c"
include_C_file "c-include/stddef.h" for "credential_store.c"
include_C_file "../../sandbox/monitor/include/agentic/monitor.h" for "credential_store.c"
include_C_file "../../sandbox/tools/include/agentic/tool.h" for "credential_store.c"
include_C_file "../../sandbox/tools/include/agentic/credential_store.h" for "credential_store.c"
include_C_file "../../sandbox/tools/credential-store/tool.c" for "credential_store.c"

new_C_include_dir "../refinement/c-include"
new_C_include_dir "c-include"
new_C_include_dir "../../sandbox/monitor/include"
new_C_include_dir "../../sandbox/tools/include"

text \<open>
  What dispatch.c does for the server: it copies data to the buffer that a client's badge selects.
  \<open>given\<close> lists what was copied, and for whom. \<open>buffer\<close> is where each client's buffer is.
\<close>

record outside =
  given :: "(64 word \<times> 8 word list) list"
  buffer :: "64 word \<Rightarrow> 64 word set"

install_C_file "credential_store.c" [machinety=outside]

init-autocorres [skip_heap_abs] "credential_store.c"

overloading agentic_tool_put_body \<equiv> agentic_tool_put_body
begin
definition
  "agentic_tool_put_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s), clookup 3 (locals s)))
     (\<lambda>(badge :: 64 word, from :: 8 word ptr, n :: 64 word, area :: 64 word). L2_pre_post True (\<lambda>s. {(r :: 8 word, t).
        r = 0 \<and> t = s \<or>
        r = 1 \<and> (\<exists>m. (\<forall>a. a \<notin> buffer (phantom_machine_state_' s) badge \<longrightarrow> m a = hrs_mem (t_hrs_' s) a) \<and>
          t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) (phantom_machine_state_'_update
            (given_update (\<lambda>l. l @ [(badge, heap_list (hrs_mem (t_hrs_' s)) (unat n) (ptr_val from))])) s))}))
     (\<lambda>upd. locals_update (cupdate 4 upd))"
end
declare_prototype agentic_tool_put_body_def by (read_write_confined?)

autocorres [ts_rules = nondet, scope = handle drain abort_client] "credential_store.c"

end
