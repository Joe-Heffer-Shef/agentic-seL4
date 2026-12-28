(*
 * The main results about the monitor's kernel calls depend on no oracle, so on no sorry either.
 * proofs/ml_guard.py knows the ML below. A change to it needs a person's review.
 *)

theory Agentic_Call_Checks
  imports Agentic_Platform_Calls Agentic_Serve_Calls
begin

lemmas platform_results =
  platform_sel4_global_addresses.platform_makes_listed_calls
  platform_sel4_global_addresses.platform_always_answers
  platform_sel4_global_addresses.platform_witness

lemmas serve_results =
  serve_global_addresses.serve_is_a_loop
  serve_global_addresses.serve_makes_listed_calls
  serve_global_addresses.serve_calls_are_listed
  serve_global_addresses.serve_always_answers
  serve_global_addresses.serve_starts

ML \<open>
  val checked =
    @{thms platform_results serve_results};
  val _ =
    (case Thm_Deps.all_oracles checked of
      [] => writeln ("No oracles in " ^ string_of_int (length checked) ^ " checked facts")
    | found => error ("Checked theorems depend on: " ^ commas (map (#1 o #1) found)));
\<close>

end
