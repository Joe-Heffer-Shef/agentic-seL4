(*
 * Abstract state model mirroring sandbox/model/agentic_model/monitor.py.
 * Session Agentic_seL4 is checked with Isabelle2025-2 (quick_and_dirty=false)
 * via scripts/isabelle.sh and .github/workflows/isabelle.yml.
 *)

theory Agentic_Model
  imports Main
begin

section \<open>Abstract types\<close>

datatype right = Read | Write | Call | Grant

type_synonym label = "string set"
type_synonym clearance = "label option"  (* None admits every label *)
type_synonym pd_id = string
type_synonym obj_id = string
type_synonym cap_id = nat
type_synonym badge = nat

datatype obj_kind = Buffer | Store | Tool | Sanitiser

definition monitor_pd :: pd_id where
  "monitor_pd = ''monitor''"

section \<open>State records\<close>

record cap =
  c_id     :: cap_id
  c_holder :: pd_id
  c_obj    :: obj_id
  c_rights :: "right set"
  c_badge  :: "badge option"
  c_parent :: "cap_id option"

record obj_state =
  o_name      :: obj_id
  o_kind      :: obj_kind
  o_label     :: label
  o_clearance :: clearance
  o_external  :: bool
  o_server    :: "pd_id option"
  o_sink      :: "obj_id option"
  o_mapped    :: "pd_id set"
  o_queue     :: "(badge \<times> pd_id \<times> string) list"
  o_inflight  :: "(badge \<times> pd_id \<times> string) list"
  o_base      :: label    (* label when empty; writes raise o_label *)
  o_contents  :: string

record pd_state =
  p_name    :: pd_id
  p_taint   :: label
  p_running :: bool

record monitor_state =
  m_objects   :: "obj_id \<rightharpoonup> obj_state"
  m_pds       :: "pd_id \<rightharpoonup> pd_state"
  m_caps      :: "cap_id \<rightharpoonup> cap"
  m_originals :: "obj_id \<rightharpoonup> cap_id"

section \<open>Capability derivation\<close>

(* descends s cid root: cid reaches root by following parent links through
   live capabilities only. *)
inductive descends :: "monitor_state \<Rightarrow> cap_id \<Rightarrow> cap_id \<Rightarrow> bool"
  for s :: monitor_state where
  descends_refl:
    "m_caps s cid = Some c \<Longrightarrow> descends s cid cid"
| descends_step:
    "\<lbrakk> m_caps s cid = Some c; c_parent c = Some pid; descends s pid root \<rbrakk>
     \<Longrightarrow> descends s cid root"

section \<open>Flow admissibility\<close>

definition admits :: "obj_state \<Rightarrow> label \<Rightarrow> bool" where
  "admits obj lbl \<equiv>
    case o_clearance obj of
      None \<Rightarrow> True
    | Some c \<Rightarrow> lbl \<subseteq> c"

end
