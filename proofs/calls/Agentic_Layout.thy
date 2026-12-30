(*
 * What the description of an image puts into each slot, and a check that this fits the plan.
 *
 * proofs/calls/ checks the description of the agent's image. proofs/integrity/ proves what follows
 * for seL4 if the kernel's state is as described. This theory uses the libraries of neither.
 *)

theory Agentic_Layout
  imports Agentic_Kernel_Calls
begin

section \<open>A description\<close>

text \<open>
  The things that a capability can lead to. A thread and an address space have the number of their
  domain. CNodes, endpoints, notifications and pages are numbered separately. \<open>Device_of\<close> is an
  interrupt or anything else that belongs to a device.
\<close>

datatype (plugins only: code size) thing =
    The_Monitor
  | Its_CNode
  | Thread_of nat
  | Space_of nat
  | CNode_number nat
  | Endpoint_number nat
  | Notification_number nat
  | Page_number nat
  | Device_of nat

datatype (plugins only: code size) access = Receive | Send | Grant | Grant_Reply

text \<open>The slots that are not in the list are empty. Badges are left out, since the plan has none.\<close>

type_synonym slot_list = "(nat \<times> thing \<times> access list) list"

record cnode =
  owner :: nat  \<comment> \<open>the number of a domain\<close>
  size_bits :: nat
  holds :: slot_list

record layout =
  domains :: nat
  monitor_bits :: nat
  monitor_holds :: slot_list
  cnodes :: "cnode list"

section \<open>Whether it fits a plan\<close>

text \<open>
  A plan as a list gives each slot that it leaves out the use \<open>Other\<close>. A domain that gets grants
  may hold only endpoints without the grant right, and notifications, in all of its CNodes.
\<close>

definition plan_of :: "(nat \<times> slot_use) list \<Rightarrow> cptr \<Rightarrow> slot_use" where
  "plan_of plan p = (case map_of plan (unat p) of None \<Rightarrow> Other | Some u \<Rightarrow> u)"

fun is_channel :: "thing \<times> access list \<Rightarrow> bool" where
  "is_channel (Endpoint_number n, rights) = (Grant \<notin> set rights)"
| "is_channel (Notification_number n, rights) = True"
| "is_channel _ = False"

definition gets_grants :: "layout \<Rightarrow> nat \<Rightarrow> bool" where
  "gets_grants l d \<longleftrightarrow> d < domains l
     \<and> (\<forall>c \<in> set (cnodes l). owner c = d \<longrightarrow> (\<forall>(_, held) \<in> set (holds c). is_channel held))"

definition suits :: "layout \<Rightarrow> slot_use \<Rightarrow> (thing \<times> access list) option \<Rightarrow> bool" where
  "suits l u held = (case u of
     Thread \<Rightarrow> (case held of Some (Thread_of d, _) \<Rightarrow> d < domains l | _ \<Rightarrow> False)
   | DomainCNode first depth \<Rightarrow> (case held of
       Some (CNode_number k, _) \<Rightarrow> k < length (cnodes l) \<and> size_bits (cnodes l ! k) = unat depth
         \<and> 0 < unat depth \<and> unat depth < 64 \<and> gets_grants l (owner (cnodes l ! k))
     | _ \<Rightarrow> False)
   | Endpoint \<Rightarrow> (case held of Some (Endpoint_number _, _) \<Rightarrow> True | _ \<Rightarrow> False)
   | Notification \<Rightarrow> (case held of Some (Notification_number _, _) \<Rightarrow> True | _ \<Rightarrow> False)
   | Frame \<Rightarrow> (case held of Some (Page_number _, _) \<Rightarrow> True | _ \<Rightarrow> False)
   | AddressSpace \<Rightarrow> (case held of Some (Space_of _, _) \<Rightarrow> True | _ \<Rightarrow> False)
   | Spare \<Rightarrow> held = None
   | Unused \<Rightarrow> held = None
   | Control \<Rightarrow> (case held of Some (Endpoint_number _, rights) \<Rightarrow> Receive \<in> set rights | _ \<Rightarrow> False)
   | Other \<Rightarrow> True)"

text \<open>Slots 1 and 2 hold the monitor's own thread and CNode, whatever the plan.\<close>

definition layout_fits :: "layout \<Rightarrow> (nat \<times> slot_use) list \<Rightarrow> bool" where
  "layout_fits l plan \<longleftrightarrow>
     0 < monitor_bits l \<and> monitor_bits l < 64
   \<and> own_cnode < 2 ^ monitor_bits l
   \<and> map_option fst (map_of (monitor_holds l) (unat own_thread)) = Some The_Monitor
   \<and> map_option fst (map_of (monitor_holds l) (unat own_cnode)) = Some Its_CNode
   \<and> (\<forall>c \<in> set (cnodes l). size_bits c < 64)
   \<and> distinct (map fst plan)
   \<and> (\<forall>(p, u) \<in> set plan. p < 2 ^ monitor_bits l \<and> u \<noteq> Other \<and> suits l u (map_of (monitor_holds l) p))"

text \<open>What the check says about each slot that the plan uses.\<close>

lemma layout_fits_slot:
  assumes "layout_fits l plan" "plan_of plan p \<noteq> Other"
  shows "unat p < 2 ^ monitor_bits l" "suits l (plan_of plan p) (map_of (monitor_holds l) (unat p))"
proof -
  obtain u where u: "map_of plan (unat p) = Some u" "plan_of plan p = u"
    using assms(2) unfolding plan_of_def by (auto split: option.splits)
  from map_of_SomeD[OF u(1)] show "unat p < 2 ^ monitor_bits l"
      "suits l (plan_of plan p) (map_of (monitor_holds l) (unat p))"
    using assms(1) u(2) unfolding layout_fits_def by auto
qed

section \<open>Whether the domains are kept apart\<close>

text \<open>
  A domain may hold endpoints without the grant right, notifications, its own CNodes and devices,
  and nothing that leads to another domain. The monitor's endpoints lack the grant right too.
\<close>

fun domain_may_hold :: "layout \<Rightarrow> nat \<Rightarrow> thing \<times> access list \<Rightarrow> bool" where
  "domain_may_hold l d (Endpoint_number n, rights) = (Grant \<notin> set rights)"
| "domain_may_hold l d (Notification_number n, rights) = True"
| "domain_may_hold l d (CNode_number k, rights) = (k < length (cnodes l) \<and> owner (cnodes l ! k) = d)"
| "domain_may_hold l d (Device_of n, rights) = True"
| "domain_may_hold l d _ = False"

fun lacks_grant :: "thing \<times> access list \<Rightarrow> bool" where
  "lacks_grant (Endpoint_number n, rights) = (Grant \<notin> set rights)"
| "lacks_grant _ = True"

definition layout_apart :: "layout \<Rightarrow> bool" where
  "layout_apart l \<longleftrightarrow> (\<forall>(_, held) \<in> set (monitor_holds l). lacks_grant held)
     \<and> (\<forall>c \<in> set (cnodes l). owner c < domains l \<and> (\<forall>(_, held) \<in> set (holds c). domain_may_hold l (owner c) held))"

end
