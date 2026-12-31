(*
 * Reads sandbox/network/src/remote.c with AutoCorres2: what the tools that need the network do
 * with a call while they wait for the answer. It also says what the functions of dispatch.c do
 * that remote.c uses. proof/Agentic_Clean_Up.thy proves that they do this.
 *)

theory Agentic_Remote_C
  imports AutoCorres2_Main.AutoCorres_Main
begin

include_C_file "../refinement/c-include/stdbool.h" for "networked_tool.c"
include_C_file "../refinement/c-include/stdint.h" for "networked_tool.c"
include_C_file "c-include/stddef.h" for "networked_tool.c"
include_C_file "../../sandbox/monitor/include/agentic/monitor.h" for "networked_tool.c"
include_C_file "../../sandbox/tools/include/agentic/tool.h" for "networked_tool.c"
include_C_file "../../sandbox/tools/include/agentic/link.h" for "networked_tool.c"
include_C_file "../../sandbox/network/src/remote.c" for "networked_tool.c"

new_C_include_dir "../refinement/c-include"
new_C_include_dir "c-include"
new_C_include_dir "../../sandbox/monitor/include"
new_C_include_dir "../../sandbox/tools/include"

text \<open>
  \<open>request_page\<close> and \<open>answer_page\<close> are where the link to the network domain is. \<open>buffer\<close> gives the addresses of the buffer that a badge selects.
  \<open>given\<close> lists the badges for which data went to a client's buffer, and \<open>answers\<close> those whose call was answered.
\<close>

record outside =
  request_page :: "64 word"
  answer_page :: "64 word"
  seconds :: "64 word"
  notifies :: "64 word"
  buffer :: "64 word \<Rightarrow> 64 word set"
  given :: "64 word list"
  answers :: "64 word list"

install_C_file "networked_tool.c" [machinety=outside]

init-autocorres [skip_heap_abs] "networked_tool.c"

overloading agentic_tool_link_body \<equiv> agentic_tool_link_body
begin
definition
  "agentic_tool_link_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. ())
     (\<lambda>(_::unit). L2_pre_post True (\<lambda>s. {(r :: agentic_tool_link_C, t). t = s \<and> ptr_val (request_C r) = request_page (phantom_machine_state_' s)
        \<and> ptr_val (answer_C r) = answer_page (phantom_machine_state_' s) \<and> seconds_C r = seconds (phantom_machine_state_' s)
        \<and> ptr_val (notify_C r) = notifies (phantom_machine_state_' s)}))
     (\<lambda>upd. locals_update (cupdate 0 upd))"
end
declare_prototype agentic_tool_link_body_def by (read_write_confined?)

overloading agentic_tool_put_body \<equiv> agentic_tool_put_body
begin
definition
  "agentic_tool_put_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s), clookup 3 (locals s)))
     (\<lambda>(badge :: 64 word, from :: 8 word ptr, n :: 64 word, area :: 64 word). L2_pre_post True (\<lambda>s. {(r :: 8 word, t).
        r = 0 \<and> t = s \<or> r = 1 \<and> (\<exists>m. (\<forall>a. a \<notin> buffer (phantom_machine_state_' s) badge \<longrightarrow> m a = hrs_mem (t_hrs_' s) a) \<and>
          t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) (phantom_machine_state_'_update (given_update (\<lambda>l. l @ [badge])) s))}))
     (\<lambda>upd. locals_update (cupdate 4 upd))"
end
declare_prototype agentic_tool_put_body_def by (read_write_confined?)

overloading agentic_tool_answer_body \<equiv> agentic_tool_answer_body
begin
definition
  "agentic_tool_answer_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s)))
     (\<lambda>(badge :: 64 word, reply :: agentic_tool_reply_C). L2_pre_post True (\<lambda>s. {(r :: unit, t).
        t = phantom_machine_state_'_update (answers_update (\<lambda>l. l @ [badge])) s}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype agentic_tool_answer_body_def by (read_write_confined?)

overloading agentic_tool_take_body \<equiv> agentic_tool_take_body
begin
definition
  "agentic_tool_take_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s)))
     (\<lambda>(badge :: 64 word, to :: 8 word ptr, n :: 64 word). L2_pre_post True (\<lambda>s. {(r :: 8 word, t).
        r = 0 \<and> t = s \<or> r = 1 \<and> (\<exists>m. (\<forall>a. a \<notin> {ptr_val to ..+ unat n} \<longrightarrow> m a = hrs_mem (t_hrs_' s) a) \<and>
          t = t_hrs_'_update (hrs_mem_update (\<lambda>_. m)) s)}))
     (\<lambda>upd. locals_update (cupdate 3 upd))"
end
declare_prototype agentic_tool_take_body_def by (read_write_confined?)

overloading any_accept_body \<equiv> any_accept_body
begin
definition
  "any_accept_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s)))
     (\<lambda>(data :: 8 word ptr, n :: 64 word). L2_pre_post True (\<lambda>s. {(r :: 8 word, t). t = s}))
     (\<lambda>upd. locals_update (cupdate 2 upd))"
end
declare_prototype any_accept_body_def by (read_write_confined?)

overloading any_notify_body \<equiv> any_notify_body
begin
definition
  "any_notify_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. ()) (\<lambda>(_::unit). L2_pre_post True (\<lambda>s. {(r :: unit, t). t = s})) (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype any_notify_body_def by (read_write_confined?)

autocorres [ts_rules = nondet, scope = agentic_remote_start agentic_remote_wake agentic_remote_tick agentic_remote_drain agentic_remote_abort] "networked_tool.c"

end
