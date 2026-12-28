(*
 * Platform state specification behind sandbox/monitor/include/agentic/platform.h.
 * Mirrors sandbox/tests/fake_platform.c and the kernel/server state abstracted
 * in Agentic_seL4.Agentic_Semantics.
 *)

theory Agentic_C_Plat
  imports
    AutoCorres2_Main.AutoCorres_Main
    Agentic_seL4.Agentic_Model
begin

text \<open>Fails unless AutoCorres2 was built for a 64-bit target (L4V\_ARCH=ARM64).\<close>

lemma target_is_64_bit: "LENGTH(addr_bitsize) = 64"
  by simp

text \<open>
  What the kernel holds for one slot: object, rights and badge. No domain can copy a capability
  on seL4, so there are no descendants to record.
\<close>

type_synonym plat_cap = "32 word \<times> 32 word \<times> 32 word"

text \<open>
  \<open>plat_access\<close> is what \<open>map\<close> and \<open>unmap\<close> give a domain, which is for buffers only. A store's
  mapping follows from \<open>plat_caps\<close>.

  \<open>plat_ok\<close> says that no call fails, and \<open>plat_can_stop\<close> that \<open>suspend\<close> never fails, whatever the
  other calls do. No call changes either of them.
\<close>

record plat_state =
  plat_ok       :: bool
  plat_can_stop :: bool
  plat_running  :: "32 word \<Rightarrow> bool"
  plat_contents :: "32 word \<Rightarrow> string"
  plat_queue    :: "32 word \<Rightarrow> (nat \<times> pd_id \<times> string) list"
  plat_inflight :: "32 word \<Rightarrow> (nat \<times> pd_id \<times> string) list"
  plat_access   :: "32 word \<Rightarrow> 32 word \<Rightarrow> 32 word"
  plat_caps     :: "32 word \<Rightarrow> 32 word \<Rightarrow> plat_cap option"

definition plat_set_cap :: "32 word \<Rightarrow> 32 word \<Rightarrow> plat_cap option \<Rightarrow> plat_state \<Rightarrow> plat_state" where
  "plat_set_cap pd sl c ps =
    ps\<lparr>plat_caps := (plat_caps ps)(pd := (plat_caps ps pd)(sl := c))\<rparr>"

definition plat_do_install ::
  "32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> plat_state \<Rightarrow> plat_state" where
  "plat_do_install pd sl obj rights badge = plat_set_cap pd sl (Some (obj, rights, badge))"

definition plat_do_revoke :: "32 word \<Rightarrow> 32 word \<Rightarrow> plat_state \<Rightarrow> plat_state" where
  "plat_do_revoke pd sl = plat_set_cap pd sl None"

text \<open>Both \<open>narrow\<close> and \<open>cut_off\<close>, which differ only in what happens to descendants.\<close>

definition plat_do_set_rights :: "32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> plat_state \<Rightarrow> plat_state" where
  "plat_do_set_rights pd sl rights ps =
    plat_set_cap pd sl (map_option (\<lambda>(obj, _, badge). (obj, rights, badge)) (plat_caps ps pd sl)) ps"

definition plat_do_suspend :: "32 word \<Rightarrow> plat_state \<Rightarrow> plat_state" where
  "plat_do_suspend pd ps = ps\<lparr>plat_running := (plat_running ps)(pd := False)\<rparr>"

definition plat_do_resume :: "32 word \<Rightarrow> plat_state \<Rightarrow> plat_state" where
  "plat_do_resume pd ps = ps\<lparr>plat_running := (plat_running ps)(pd := True)\<rparr>"

definition plat_do_map :: "32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> plat_state \<Rightarrow> plat_state" where
  "plat_do_map pd obj rights ps =
    ps\<lparr>plat_access := (plat_access ps)(obj := (plat_access ps obj)(pd := rights))\<rparr>"

definition plat_do_unmap :: "32 word \<Rightarrow> 32 word \<Rightarrow> plat_state \<Rightarrow> plat_state" where
  "plat_do_unmap pd obj ps =
    ps\<lparr>plat_access := (plat_access ps)(obj := (plat_access ps obj)(pd := 0))\<rparr>"

definition plat_do_wipe :: "32 word \<Rightarrow> plat_state \<Rightarrow> plat_state" where
  "plat_do_wipe obj ps =
    ps\<lparr>plat_contents := (plat_contents ps)(obj := '''')\<rparr>"

definition plat_do_ask_server ::
  "32 word \<Rightarrow> 32 word \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> plat_state \<Rightarrow> plat_state" where
  "plat_do_ask_server ep badge drain abort ps =
    ps\<lparr>plat_queue := (plat_queue ps)(ep :=
         if drain then filter (\<lambda>(b', _, _). b' \<noteq> unat badge) (plat_queue ps ep)
         else plat_queue ps ep),
       plat_inflight := (plat_inflight ps)(ep :=
         if abort then filter (\<lambda>(b', _, _). b' \<noteq> unat badge) (plat_inflight ps ep)
         else plat_inflight ps ep)\<rparr>"

text \<open>
  Each platform call succeeds (returning 1 with the updated platform state) when plat_ok holds.
  Otherwise it may also fail, returning 0 in one of the states \<open>failed\<close>. As platform.h says, a
  failed call can leave less access than before, if only the first of several kernel calls worked.
\<close>

definition plat_outcome :: "plat_state \<Rightarrow> plat_state \<Rightarrow> plat_state set \<Rightarrow> (8 word \<times> plat_state) set" where
  "plat_outcome ps ps' failed \<equiv> {(1, ps')} \<union> (if plat_ok ps then {} else Pair 0 ` failed)"

text \<open>The slot may be empty, or keep its object and badge with no new right.\<close>

definition plat_less_cap :: "32 word \<Rightarrow> 32 word \<Rightarrow> plat_state \<Rightarrow> plat_state set" where
  "plat_less_cap pd sl ps = insert ps (insert (plat_do_revoke pd sl ps)
    {plat_do_set_rights pd sl r ps | r.
      \<forall>obj old badge. plat_caps ps pd sl = Some (obj, old, badge) \<longrightarrow> r AND NOT old = 0})"

definition plat_less_access :: "32 word \<Rightarrow> 32 word \<Rightarrow> plat_state \<Rightarrow> plat_state set" where
  "plat_less_access pd obj ps =
    insert ps {plat_do_map pd obj r ps | r. r AND NOT (plat_access ps obj pd) = 0}"

text \<open>
  A server that answers too late, or not at all, may have dropped some of the messages it was asked
  to drop.
\<close>

definition plat_partly_dropped :: "nat \<Rightarrow> bool \<Rightarrow>
  (nat \<times> pd_id \<times> string) list \<Rightarrow> (nat \<times> pd_id \<times> string) list set" where
  "plat_partly_dropped b asked q = (if asked
     then {q' \<in> set (subseqs q). filter (\<lambda>(b', _, _). b' \<noteq> b) q' = filter (\<lambda>(b', _, _). b' \<noteq> b) q}
     else {q})"

definition plat_part_answer ::
  "32 word \<Rightarrow> 32 word \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> plat_state \<Rightarrow> plat_state set" where
  "plat_part_answer ep badge drain abort ps =
    {ps\<lparr>plat_queue := (plat_queue ps)(ep := q), plat_inflight := (plat_inflight ps)(ep := i)\<rparr> | q i.
      q \<in> plat_partly_dropped (unat badge) drain (plat_queue ps ep) \<and>
      i \<in> plat_partly_dropped (unat badge) abort (plat_inflight ps ep)}"

end
