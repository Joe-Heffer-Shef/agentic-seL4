(*
 * The kernel calls of the monitor, which of them it may make, and what each sends to seL4.
 *
 * Two proofs use this theory. proofs/calls/ shows from the C code that every call is on the list.
 * proofs/integrity/ shows what seL4 makes of the calls on it. They use different libraries, so
 * this theory uses neither.
 *)

theory Agentic_Kernel_Calls
  imports "HOL-Library.Word"
begin

unbundle bit_operations_syntax

section \<open>Calls\<close>

text \<open>
  One constructor for each kind of kernel call in \<open>platform_sel4.c\<close>, \<open>serve.c\<close> and \<open>start.c\<close>, with
  the arguments that the C code passes. \<open>Copy\<close> stands for \<open>seL4_CNode_Copy\<close>, and so on. Copy and
  Mint have the destination first: a CNode, a slot and a depth. Then come the same three for the
  source, and the rights. \<open>ReadRegisters\<close> has the thread, whether to suspend it, and how many
  registers to read.
\<close>

type_synonym cptr = "64 word"

datatype (plugins only: code size) kernel_call =
    Suspend cptr
  | Resume cptr
  | SetPriority cptr cptr "64 word"
  | ReadRegisters cptr "64 word" "64 word"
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
  plan. A \<open>Spare\<close> slot is empty, or holds the monitor's own copy of a capability to a tool. An
  \<open>Unused\<close> slot is always empty.
\<close>

datatype (plugins only: code size) slot_use =
    Thread
  | DomainCNode "64 word" "8 word"  \<comment> \<open>its first slot for grants, and its size\<close>
  | Endpoint
  | Notification
  | Frame
  | AddressSpace
  | Spare
  | Unused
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
| "listed use (ReadRegisters t suspend n) = (use t = Thread \<and> suspend = 0)"
| "listed use (Copy root i depth from j d rights) =
     (from = own_cnode \<and> d = 64
      \<and> ((\<exists>first. use root = DomainCNode first depth \<and> for_grants first i)
           \<and> use j = Spare \<and> rights AND grant_right = 0
         \<or> root = own_cnode \<and> depth = 64 \<and> use j = Unused))"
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

text \<open>
  The second kind of copy is from a slot that is always empty, so it always fails. \<open>start.c\<close> uses
  it to see whether the destination is full, since the kernel looks at that first.
\<close>

section \<open>The calls that change a grant\<close>

text \<open>
  A grant of an endpoint takes three slots. The monitor first mints its own copy, with the badge,
  into a spare slot, the middle one. Then it copies that into the holder's CNode, with only the
  rights to call (9 is write and grant-reply) or to send (1 is write). Ending the grant takes two
  calls on the middle slot. \<open>most\<close> is the number of the core's slots for each domain, which is 64
  in the C code. Both proofs use these lists: the one about the C code shows that it makes the
  calls, and the one about seL4 what they do.
\<close>

definition grant_mint :: "cptr \<Rightarrow> cptr \<Rightarrow> 64 word \<Rightarrow> kernel_call" where
  "grant_mint middle endpoint badge = Mint own_cnode middle 64 own_cnode endpoint 64 9 badge"

definition grant_copies :: "64 word \<Rightarrow> cptr \<Rightarrow> 64 word \<Rightarrow> 8 word \<Rightarrow> cptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> kernel_call list" where
  "grant_copies most cnode first depth middle slot rights =
     (if rights AND 4 \<noteq> 0 then [Copy cnode (first + ucast slot) depth own_cnode middle 64 9] else [])
     @ (if rights AND 2 \<noteq> 0 then [Copy cnode (first + most + ucast slot) depth own_cnode middle 64 1] else [])"

definition grant_end :: "cptr \<Rightarrow> kernel_call list" where
  "grant_end middle = [Revoke own_cnode middle 64, Delete own_cnode middle 64]"

definition grant_cut :: "64 word \<Rightarrow> cptr \<Rightarrow> 64 word \<Rightarrow> 8 word \<Rightarrow> 32 word \<Rightarrow> kernel_call list" where
  "grant_cut most cnode first depth slot =
     [Delete cnode (first + ucast slot) depth, Delete cnode (first + most + ucast slot) depth]"

section \<open>Mapping a page\<close>

text \<open>
  \<open>agentic_plat_map\<close> asks for the page \<open>frame\<close> in the address space \<open>space\<close> at \<open>vaddr\<close>, to be read
  and written if \<open>rights\<close> has the right to write, and else to be read only. The last number is
  for the attributes: the default ones, which make the page cacheable, and that nothing in the page
  may be run as a program (\<open>arch.h\<close>).
\<close>

definition page_rights :: "32 word \<Rightarrow> 64 word" where
  "page_rights rights = (if rights AND 2 \<noteq> 0 then 3 else 2)"

definition page_map :: "64 word \<Rightarrow> 64 word \<Rightarrow> 64 word \<Rightarrow> 32 word \<Rightarrow> kernel_call" where
  "page_map frame space vaddr rights = Map frame space vaddr (page_rights rights) 7"

section \<open>What a call sends to seL4\<close>

text \<open>
  \<open>sends c\<close> is the message that seL4's own functions (libsel4) make of the call \<open>c\<close>: the address
  of the capability that it uses, a number for the kind of request, the addresses of further
  capabilities, and the other arguments. seL4 numbers the kinds in \<open>invocation.h\<close>, which its build
  generates. These are the numbers for the verified configuration on AArch64. A wait has no
  message. The message of an answer has no part in what is proved, and is left out.
\<close>

fun sends :: "kernel_call \<Rightarrow> cptr \<times> 64 word \<times> cptr list \<times> 64 word list" where
  "sends (Suspend t) = (t, 11, [], [])"
| "sends (Resume t) = (t, 12, [], [])"
| "sends (SetPriority t a p) = (t, 6, [a], [p])"
| "sends (ReadRegisters t suspend n) = (t, 2, [], [suspend, n])"
| "sends (Copy root i depth from j d rights) = (root, 20, [from], [i, ucast depth, j, ucast d, rights])"
| "sends (Mint root i depth from j d rights badge) =
     (root, 21, [from], [i, ucast depth, j, ucast d, rights, badge])"
| "sends (Revoke root i depth) = (root, 17, [], [i, ucast depth])"
| "sends (Delete root i depth) = (root, 18, [], [i, ucast depth])"
| "sends (Map frame space vaddr rights attributes) = (frame, 40, [space], [vaddr, rights, attributes])"
| "sends (Unmap frame) = (frame, 41, [], [])"
| "sends (Signal n) = (n, 0, [], [])"
| "sends Yield = (0, 0, [], [])"
| "sends (Recv e) = (e, 0, [], [])"
| "sends (ReplyRecv e info) = (e, 0, [], [])"

text \<open>The word that says what a message holds: its kind, and the number of capabilities and arguments.\<close>

definition message_word :: "64 word \<Rightarrow> cptr list \<Rightarrow> 64 word list \<Rightarrow> 64 word" where
  "message_word kind caps args =
     push_bit 12 kind OR push_bit 7 (of_nat (length caps)) OR of_nat (length args)"

section \<open>What a program hands over when it enters the kernel\<close>

text \<open>
  A program on AArch64 enters the kernel with one instruction, \<open>svc\<close>. The number of the system
  call is then in register x7, and the rest in x0 to x5 and in the program's memory. An entry
  has x7 first, then the list of x0 to x5, then the memory.
\<close>

datatype (plugins only: code size) kernel_entry =
  Entry (entry_number: "64 word") (entry_registers: "64 word list") (entry_memory: "64 word \<Rightarrow> 8 word")

text \<open>The word at an address, lowest byte first, and word \<open>n\<close> of a message buffer.\<close>

definition word_in :: "(64 word \<Rightarrow> 8 word) \<Rightarrow> 64 word \<Rightarrow> 64 word" where
  "word_in m p = word_rcat (map (\<lambda>i. m (p + (7 - of_int i))) [0 .. 7])"

definition nth_word :: "(64 word \<Rightarrow> 8 word) \<Rightarrow> 64 word \<Rightarrow> nat \<Rightarrow> 64 word" where
  "nth_word m buf n = word_in m (buf + of_nat (n * 8))"

text \<open>seL4's numbers for the system calls, from \<open>syscall.h\<close>, which its build generates.\<close>

fun call_number :: "kernel_call \<Rightarrow> 64 word" where
  "call_number (Signal n) = - 3"
| "call_number Yield = - 7"
| "call_number (Recv e) = - 5"
| "call_number (ReplyRecv e info) = - 2"
| "call_number _ = - 1"

text \<open>
  \<open>passes_on c buf e\<close> says that the entry \<open>e\<close> hands over the call \<open>c\<close>, with the message buffer at
  \<open>buf\<close>. The first four arguments are in registers. The buffer has the others from word 5 on, and
  the addresses of further capabilities from word 122 on. A yield has no message at all. A wait
  has only an address. An answer also has the word about its message.
\<close>

definition passes_on :: "kernel_call \<Rightarrow> 64 word \<Rightarrow> kernel_entry \<Rightarrow> bool" where
  "passes_on c buf e \<longleftrightarrow> entry_number e = call_number c \<and> length (entry_registers e) = 6
   \<and> (case sends c of (address, kind, caps, args) \<Rightarrow> case c of
        Yield \<Rightarrow> True
      | Recv _ \<Rightarrow> entry_registers e ! 0 = address
      | ReplyRecv _ info \<Rightarrow> entry_registers e ! 0 = address \<and> entry_registers e ! 1 = info
      | _ \<Rightarrow> entry_registers e ! 0 = address
          \<and> entry_registers e ! 1 = message_word kind caps args
          \<and> (\<forall>i < length args. i < 4 \<longrightarrow> entry_registers e ! (2 + i) = args ! i)
          \<and> (\<forall>i < length args. 4 \<le> i \<longrightarrow> nth_word (entry_memory e) buf (i + 1) = args ! i)
          \<and> (\<forall>i < length caps. nth_word (entry_memory e) buf (122 + i) = caps ! i))"

end
