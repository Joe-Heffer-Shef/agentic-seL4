(*
 * The main results about the monitor's kernel calls and the tool servers depend on no oracle, so on no sorry either.
 * proofs/ml_guard.py knows the ML below, which Claude, an AI agent, has reviewed.
 * proofs/audit.py checks that every theorem in proofs/calls/ is in one of these lists.
 *)

theory Agentic_Call_Checks
  imports
    Agentic_seL4_Platform_C.Agentic_Agent_Layout
    Agentic_Platform_Calls
    Agentic_Serve_Calls
    Agentic_Start_Calls
    Agentic_Library_Calls
    Agentic_Clean_Up
    Agentic_Sanitiser
    Agentic_Credentials
    Agentic_Server_Turns
    Agentic_Remote
    Agentic_Held_Code
    Agentic_File_Store
begin

lemmas platform_results =
  platform_sel4_global_addresses.platform_makes_listed_calls
  platform_sel4_global_addresses.platform_always_answers
  platform_sel4_global_addresses.platform_witness
  platform_sel4_global_addresses.suspend_tells_core
  platform_sel4_global_addresses.resume_tells_core
  platform_sel4_global_addresses.copy_slots_calls
  platform_sel4_global_addresses.install_tells_core
  platform_sel4_global_addresses.revoke_tells_core
  platform_sel4_global_addresses.replace_tells_core
  platform_sel4_global_addresses.core_reaches_these
  platform_sel4_global_addresses.map_tells_core
  platform_sel4_global_addresses.unmap_tells_core
  platform_sel4_global_addresses.live_rights_bit
  platform_sel4_global_addresses.apply_store_tells_core
  platform_sel4_global_addresses.install_store_tells_core
  platform_sel4_global_addresses.replace_store_tells_core
  platform_sel4_global_addresses.revoke_store_tells_core
  platform_sel4_global_addresses.core_reaches_stores
  platform_sel4_global_addresses.wipe_fills_page
  platform_sel4_global_addresses.blank_fits

lemmas serve_results =
  serve_global_addresses.serve_is_a_loop
  serve_global_addresses.serve_makes_listed_calls
  serve_global_addresses.serve_calls_are_listed
  serve_global_addresses.serve_always_answers
  serve_global_addresses.serve_starts

lemmas start_results =
  start_global_addresses.start_makes_listed_calls
  start_global_addresses.start_witness

lemmas library_results =
  libsel4_global_addresses.signal_passes
  libsel4_global_addresses.yield_passes
  libsel4_global_addresses.mint_passes
  libsel4_global_addresses.copy_passes
  libsel4_global_addresses.revoke_passes
  libsel4_global_addresses.delete_passes
  libsel4_global_addresses.suspend_passes
  libsel4_global_addresses.resume_passes
  libsel4_global_addresses.set_priority_passes
  libsel4_global_addresses.map_passes
  libsel4_global_addresses.unmap_passes
  libsel4_global_addresses.recv_passes
  libsel4_global_addresses.reply_recv_passes
  libsel4_global_addresses.read_registers_passes
  libsel4_global_addresses.library_witness

lemmas shared_tool_results =
  any_tool_global_addresses.clean_up
  any_tool_global_addresses.shared_answer
  any_tool_global_addresses.shared_next_answer
  any_tool_global_addresses.shared_take
  any_tool_global_addresses.shared_put
  any_tool_global_addresses.shared_wipe
  any_tool_global_addresses.shared_sink
  any_tool_global_addresses.no_answer_after_abort
  any_tool_global_addresses.request_answered
  any_tool_global_addresses.never_twice

lemmas server_loop_results =
  any_tool_global_addresses.answers_sent
  any_tool_global_addresses.monitor_answered
  any_tool_global_addresses.signals_taken
  any_tool_global_addresses.turn_served
  any_tool_global_addresses.server_calls_listed
  any_tool_global_addresses.server_always_goes_on

lemmas sanitiser_results =
  released_accepted
  sanitiser_global_addresses.sanitiser_handle
  sanitiser_global_addresses.sanitiser_close
  at_most_eight

lemmas credentials_results =
  reply_says_nothing
  credential_store_global_addresses.credentials_handle
  credential_store_global_addresses.credentials_abort

lemmas other_tool_results =
  networked_tool_global_addresses.remote_drain
  networked_tool_global_addresses.remote_abort
  networked_tool_global_addresses.nothing_after_abort
  networked_tool_global_addresses.remote_start
  code_exec_global_addresses.run_drain
  code_exec_global_addresses.run_abort
  file_store_global_addresses.file_clean_up

ML \<open>
  val checked =
    @{thms agent_layout_fits agent_layout_apart platform_results serve_results start_results library_results
      shared_tool_results server_loop_results sanitiser_results credentials_results other_tool_results};
  val _ =
    (case Thm_Deps.all_oracles checked of
      [] => writeln ("No oracles in " ^ string_of_int (length checked) ^ " checked facts")
    | found => error ("Checked theorems depend on: " ^ commas (map (#1 o #1) found)));
\<close>

end
