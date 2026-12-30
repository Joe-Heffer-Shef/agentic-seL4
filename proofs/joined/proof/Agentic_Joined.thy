(*
 * THM-18 for seL4: the C proof and the proof about seL4 in one session. proofs/refinement/ proves
 * confidentiality for the C monitor on any kernel that meets six conditions. proofs/integrity/
 * proves the six conditions of seL4's abstract specification, with the tool servers. Here Isabelle
 * puts the one into the other.
 *)

theory Agentic_Joined
  imports Agentic_Set_Aside Agentic_seL4_Both_Sides.Agentic_Both_Sides
begin

section \<open>seL4 as the kernel under the C monitor\<close>

context sel4_served
begin

text \<open>
  seL4 with the tool servers, whose steps between two requests are now the events of the C proof. What the programs are told is
  what the C proof says that they are told.

  In the C proof, a call to a sanitiser is answered at once, so nothing ever waits there. On seL4 the call waits until the sanitiser
  runs. So the messages at the sanitisers are set aside: no state is ruled out for them, and the theorem says nothing of them.
\<close>

definition sanitisers :: "system \<Rightarrow> 32 word set" where
  "sanitisers i = {ob. g_kind (config_of i) (c_obj_name (i_names i) ob) = Some Sanitiser}"

definition c_sel4 :: "system \<Rightarrow> (pd_id \<Rightarrow> program) \<Rightarrow> ('d, told) sel4_served c_kernel" where
  "c_sel4 i prog = on_c i prog (set_aside (sanitisers i) sel4_served)"

text \<open>It meets all six conditions, for every system and all programs.\<close>

theorem c_sel4_follows:
  "stops_follow (c_sel4 i prog)" "tools_follow (c_sel4 i prog)" "memory_follows (c_sel4 i prog)"
  "contents_follow (c_sel4 i prog)" "messages_follow (c_sel4 i prog)" "programs_follow i (c_sel4 i prog) prog"
  unfolding c_sel4_def
  by (rule on_c_follows set_aside_follows served_stops_follow served_tools_follow served_memory_follows served_contents_follow served_messages_follow
      programs_follow_from_changes set_aside_changes_follow served_changes_follow)+

section \<open>Confidentiality for the C monitor on seL4\<close>

text \<open>
  Two runs of the C monitor on seL4, with the same events, in systems that differ only in their secret data. The hypotheses are those of
  \<open>THM-17\<close>. No condition on the kernel is left.
\<close>

theorem sel4_confidentiality:
  fixes i :: system and prog :: "pd_id \<Rightarrow> program" and es :: "sys_event list" and v v' :: secrets
    and c c' :: c_state and k k' :: "('d, told) sel4_served" and L :: label and pool :: nat
  assumes "tight_config (config_of i)"
    and "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v))"
    and "run_fits (config_of i) (limits_of i pool) prog es (see_run (model_of i v'))"
    and "real_run i (c_sel4 i prog) prog es v c k"
    and "real_run i (c_sel4 i prog) prog es v' c' k'"
    and "ylow (config_of i) L (see_run (model_of i v)) (see_run (model_of i v'))"
    and "releases (config_of i) L prog es (see_run (model_of i v)) = releases (config_of i) L prog es (see_run (model_of i v'))"
  shows "stands (c_sel4 i prog) k c \<and> stands (c_sel4 i prog) k' c' \<and> c_low i L c = c_low i L c'"
  by (rule kernel_confidentiality[OF c_sel4_follows assms])

end

end
