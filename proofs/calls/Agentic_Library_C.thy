(*
 * Parse and abstract the part of seL4's library that the monitor uses, and say what the
 * instruction that enters the kernel does there. proofs/libsel4.py writes the C file.
 *)

theory Agentic_Library_C
  imports Agentic_Kernel_Calls AutoCorres2_Main.AutoCorres_Main
begin

install_C_file "libsel4/libsel4.c" [machinety="kernel_entry list"]

init-autocorres [skip_heap_abs] "libsel4.c"

text \<open>
  An entry to the kernel is added to a list, with the registers and the memory at that moment.
  Then the kernel and other programs run, so any memory may change. The registers that they leave
  can hold anything, and so can a register that the code does not set.
\<close>

overloading enter_kernel_body \<equiv> enter_kernel_body
begin
definition
  "enter_kernel_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. (clookup 0 (locals s), clookup 1 (locals s), clookup 2 (locals s), clookup 3 (locals s), clookup 4 (locals s), clookup 5 (locals s), clookup 6 (locals s)))
     (\<lambda>(x7 :: 64 word, x0 :: 64 word, x1 :: 64 word, x2 :: 64 word, x3 :: 64 word, x4 :: 64 word, x5 :: 64 word).
        L2_pre_post True (\<lambda>s. {(r :: unit, t). \<exists>mem.
          t = t_hrs_'_update (hrs_mem_update (\<lambda>_. mem))
                (phantom_machine_state_'_update
                  (\<lambda>entries. entries @ [Entry x7 [x0, x1, x2, x3, x4, x5] (hrs_mem (t_hrs_' s))]) s)}))
     (\<lambda>upd. (\<lambda>s. s))"
end
declare_prototype enter_kernel_body_def by (read_write_confined?)

overloading any_register_body \<equiv> any_register_body
begin
definition
  "any_register_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. ()) (\<lambda>(_ :: unit). L2_pre_post True (\<lambda>s. {(r :: 64 word, t). t = s}))
     (\<lambda>upd. locals_update (cupdate 0 upd))"
end
declare_prototype any_register_body_def by (read_write_confined?)

overloading returned_register_body \<equiv> returned_register_body
begin
definition
  "returned_register_body \<equiv> exec_spec_monad global_exn_var'_' global_exn_var'_'_update globals
     (\<lambda>s. ()) (\<lambda>(_ :: unit). L2_pre_post True (\<lambda>s. {(r :: 64 word, t). t = s}))
     (\<lambda>upd. locals_update (cupdate 0 upd))"
end
declare_prototype returned_register_body_def by (read_write_confined?)

autocorres [ts_rules = nondet] "libsel4.c"

end
