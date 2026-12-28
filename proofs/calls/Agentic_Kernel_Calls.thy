(*
 * The kernel calls of the monitor, and which of them it may make.
 *)

theory Agentic_Kernel_Calls
  imports
    AutoCorres2_Main.AutoCorres_Main
begin

section \<open>Calls\<close>

text \<open>
  One constructor for each kind of kernel call in \<open>platform_sel4.c\<close> and \<open>serve.c\<close>, with the
  arguments that the C code passes. \<open>Copy\<close> stands for \<open>seL4_CNode_Copy\<close>, and so on. Copy and
  Mint have the destination first: a CNode, a slot and a depth. Then come the same three for the
  source, and the rights.
\<close>

type_synonym cptr = "64 word"

datatype (plugins only: code size) kernel_call =
    Suspend cptr
  | Resume cptr
  | SetPriority cptr cptr "64 word"
  | Copy cptr "64 word" "8 word" cptr "64 word" "8 word" "64 word"
  | Mint cptr "64 word" "8 word" cptr "64 word" "8 word" "64 word" "64 word"
  | Revoke cptr "64 word" "8 word"
  | Delete cptr "64 word" "8 word"
  | Map cptr cptr "64 word" "64 word" "64 word"
  | Unmap cptr
  | Signal cptr
  | Yield
  | Recv cptr
  | ReplyRecv cptr "64 word"

section \<open>What the monitor's own slots are for\<close>

text \<open>
  The start of the system tells the monitor which of its slots holds what. \<open>slot_use\<close> is that
  plan. A \<open>Spare\<close> slot is empty, or holds the monitor's own copy of a capability to a tool.
\<close>

datatype (plugins only: code size) slot_use =
    Thread
  | DomainCNode "64 word" "8 word"  \<comment> \<open>its first slot for grants, and its size\<close>
  | Endpoint
  | Notification
  | Frame
  | AddressSpace
  | Spare
  | Control
  | Other

definition own_thread :: cptr where "own_thread = 1"
definition own_cnode :: cptr where "own_cnode = 2"
definition grant_right :: "64 word" where "grant_right = 4"

text \<open>The slots for grants in a domain's CNode: two for each of the core's slots, from 0 to 64.\<close>

definition for_grants :: "64 word \<Rightarrow> 64 word \<Rightarrow> bool" where
  "for_grants first i \<longleftrightarrow> i - first \<le> 128"

fun listed :: "(cptr \<Rightarrow> slot_use) \<Rightarrow> kernel_call \<Rightarrow> bool" where
  "listed use (Suspend t) = (use t = Thread)"
| "listed use (Resume t) = (use t = Thread)"
| "listed use (SetPriority t a p) = (t = own_thread \<and> a = own_thread)"
| "listed use (Copy root i depth from j d rights) =
     ((\<exists>first. use root = DomainCNode first depth \<and> for_grants first i)
      \<and> from = own_cnode \<and> d = 64 \<and> use j = Spare \<and> rights AND grant_right = 0)"
| "listed use (Mint root i depth from j d rights badge) =
     (root = own_cnode \<and> depth = 64 \<and> use i = Spare
      \<and> from = own_cnode \<and> d = 64 \<and> use j = Endpoint \<and> rights AND grant_right = 0
      \<and> 0 < badge \<and> badge < 256)"
| "listed use (Revoke root i depth) = (root = own_cnode \<and> depth = 64 \<and> use i = Spare)"
| "listed use (Delete root i depth) =
     (root = own_cnode \<and> depth = 64 \<and> use i = Spare
      \<or> (\<exists>first. use root = DomainCNode first depth \<and> for_grants first i))"
| "listed use (Map frame space vaddr rights attributes) = (use frame = Frame \<and> use space = AddressSpace)"
| "listed use (Unmap frame) = (use frame = Frame)"
| "listed use (Signal n) = (use n = Notification)"
| "listed use Yield = True"
| "listed use (Recv e) = (use e = Control)"
| "listed use (ReplyRecv e info) = (use e = Control)"

end
