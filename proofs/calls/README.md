# The monitor’s kernel calls

The proof that the monitor’s C code makes only the kernel calls on a [stated list](#the-list), whatever it is asked and whichever calls fail. It covers the three C files that make the monitor’s kernel calls: [`platform_sel4.c`](../../sandbox/monitor/src/platform_sel4.c), [`serve.c`](../../sandbox/monitor/src/serve.c), and [`start.c`](../../sandbox/system/src/start.c), which runs before the first request. The [refinement proofs](../refinement/README.md) are about `core.c`, which makes none.

It also covers the next step down: [seL4’s own library](#sel4s-library) turns each of these calls into the registers and memory that the kernel reads. The same tools prove what the code of the [tool servers that we trust](#the-tool-servers) does.

[`proofs/integrity/`](../integrity/README.md#the-monitors-own-calls) proves that the monitor’s calls keep the rules of seL4’s integrity theorem, if they are of certain kinds. It also proves that every call on the list is of those kinds, [under stated conditions](../integrity/README.md#from-the-c-codes-calls-to-the-kernels-requests).

```sh
mkdir -p workspace/.isabelle && chmod 0777 workspace/.isabelle
ISABELLE_CACHE_DIR=$PWD/workspace/.isabelle make check-calls
```

This uses the same tools and cache as the [refinement proofs](../refinement/README.md#checking-the-proofs). With AutoCorres2 in the cache it takes about six minutes.

| File | Contents |
| --- | --- |
| `Agentic_Kernel_Calls.thy` | The kinds of call, the plan for the monitor’s slots, the list (`listed`), the message that each call sends to seL4 (`sends`), and what a program hands over when it enters the kernel (`passes_on`). `proofs/integrity/` uses this theory too, so it imports no library |
| `Agentic_Layout.thy` | What a description of an image says about each slot, and the check that it fits the plan (`layout_fits`). `proofs/integrity/` proves [what follows from it](../integrity/README.md#the-monitors-slots-at-the-start). It also has the check that the domains are kept apart (`layout_apart`) |
| `Agentic_Agent_Layout.thy` | The description of the image that runs an agent, and the proof that it passes. [`layout.py`](../layout.py) writes this file |
| `Agentic_Platform_C.thy`, `Agentic_Serve_C.thy`, `Agentic_Start_C.thy` | Read the three C files with AutoCorres2, and say what a kernel call does |
| `libsel4/libsel4.c` | The functions of seL4’s library that the monitor uses. [`libsel4.py`](../libsel4.py) writes this file |
| `Agentic_Library_C.thy` | Reads that file, and says what the instruction that enters the kernel does |
| `proof/Agentic_Platform_Calls.thy` | The proof for `platform_sel4.c` |
| `proof/Agentic_Serve_Calls.thy` | The proof for `serve.c` |
| `proof/Agentic_Start_Calls.thy` | The proof for `start.c` |
| `proof/Agentic_Library_Calls.thy` | The proof for seL4’s library |
| `proof/Agentic_Call_Checks.thy` | Checks that the results depend on no oracle, and so on no `sorry`. `proofs/audit.py` checks that it covers every theorem here |
| `Agentic_Tool_Contracts.thy` | What we rely on in the tool servers, without any C: the filter, the quota, what each request asks for, and the kernel calls that a server may make (`server_may`) |
| `any_tool.c`, `sanitiser.c`, `credential_store.c`, `code_exec.c`, `file_store.c`, `networked_tool.c` | What the parser reads for each tool server. They only include the server’s own code from [`sandbox/tools/`](../../sandbox/tools) and [`remote.c`](../../sandbox/network/src/remote.c). `any_tool.c` also declares a tool of which nothing is known, and `networked_tool.c` the two functions that `remote.c` calls through a pointer |
| `Agentic_Dispatch_C.thy`, `Agentic_Sanitiser_C.thy`, `Agentic_Credentials_C.thy`, `Agentic_Code_Exec_C.thy`, `Agentic_File_Store_C.thy`, `Agentic_Remote_C.thy` | Read these files with AutoCorres2, and say what the functions outside them do |
| `Agentic_Tool_Memory.thy` | How a write changes what is read from memory |
| `proof/Agentic_Clean_Up.thy`, `proof/Agentic_Requests.thy`, `proof/Agentic_Server_Turns.thy` | The proofs about [what all tool servers share](#the-tool-servers): clean-ups, requests, and the main loop |
| `proof/Agentic_Sanitiser.thy`, `proof/Agentic_Credentials.thy`, `proof/Agentic_Held_Code.thy`, `proof/Agentic_File_Store.thy`, `proof/Agentic_Remote.thy` | The proofs about each server’s own code. The last is about `remote.c`, which the networked tools share |
| `c-include/` | Small versions of headers that the C parser cannot read |

## The list

The monitor names each capability by the number of a slot in its own CSpace. The start of the system tells it which slot holds what. `slot_use` is that plan, and `listed use c` says whether the plan `use` allows the call `c`:

| Call | Condition |
| --- | --- |
| Suspend or resume | The slot holds the thread of a domain |
| Set a priority | The monitor’s own |
| Copy | From a spare slot of the monitor to one of the slots for grants in a domain’s CNode, without the grant right |
| Copy, to see whether a slot is full | From a slot that is always empty to one of the monitor’s own, so it never succeeds. Only `start.c` does this |
| Read registers | The slot holds the thread of a domain, and the call does not suspend it. Only `start.c` does this |
| Mint | From an endpoint to a spare slot of the monitor, without the grant right, and with a badge from 1 to 255 |
| Revoke | A spare slot of the monitor |
| Delete | A spare slot of the monitor, or a slot for grants in a domain’s CNode |
| Map or unmap | The slot holds a page that the monitor may map, and the address space is a domain’s |
| Signal | The slot holds a notification |
| Yield | None |
| Wait, or answer and wait | On the control endpoint |

A spare slot is empty, or holds the monitor’s own copy of a capability to a tool.

## What is proved

| Theorem | Meaning |
| --- | --- |
| `platform_makes_listed_calls` | After any number of requests from the core, in any order and with any arguments, every kernel call that `platform_sel4.c` has made is on the list. The start may also tell it about more slots at any time, if that fits the plan |
| `platform_always_answers` | Each of these requests ends, and none reaches undefined behaviour in C, such as an access outside a table |
| `platform_witness`, `blank_fits` | The conditions can hold together. The empty tables that C starts with fit every plan, and from there the monitor can be told of a thread and suspend it |
| `suspend_tells_core`, `resume_tells_core` | `agentic_plat_suspend` makes one kernel call, about the thread of the domain it is asked about, and returns true exactly if the call returned 0 (`seL4_NoError`). It makes no call, and returns false, if the domain is out of range or has no thread. The same holds for `agentic_plat_resume`, which also refuses a domain that must never run again |
| `copy_slots_calls`, `install_tells_core`, `revoke_tells_core`, `replace_tells_core` | The functions for a grant of a tool make exactly the calls in the lists `grant_mint`, `grant_copies`, `grant_end` and `grant_cut`, in that order and up to the first that fails, about the slots in the monitor’s tables. The core gets true exactly if all of them returned 0. If the copies fail, `install_endpoint` makes the calls that undo the mint. `replace_endpoint` is both `narrow` and `cut_off` |
| `core_reaches_these` | For a slot in range and a grant of a tool, `agentic_plat_install`, `agentic_plat_revoke`, `agentic_plat_narrow` and `agentic_plat_cut_off` do exactly what those functions do |
| `map_tells_core`, `unmap_tells_core` | `agentic_plat_map` makes one call, to map the page of the object it is asked about into the address space of the domain it is asked about, to be written only if the rights have `write`. It makes no call, and returns false, without the right to read. `agentic_plat_unmap` makes one call, about the same page. Both return true exactly if the call returned 0 |
| `live_rights_bit`, `apply_store_tells_core` | The rights that a domain gets to a store are the union of the rights of its live grants of it. The monitor maps the page with these, or unmaps it if they are empty |
| `install_store_tells_core`, `replace_store_tells_core`, `revoke_store_tells_core`, `core_reaches_stores` | What the functions for a grant of a store do to the table of grants, and that they apply the union after the change. The last says that the core reaches them through the four functions of `platform.h` |
| `wipe_fills_page` | `agentic_plat_wipe` sets all 4,096 bytes of the page to zero through the monitor’s own view of it, changes no other memory, and makes no kernel call |
| `serve_makes_listed_calls`, `serve_calls_are_listed` | After any number of requests, `serve.c` itself has waited once on the control endpoint and then answered there once for each request. No answer passes a capability |
| `serve_always_answers` | Each turn of its loop ends, without undefined behaviour, if `agentic_dispatch` does |
| `start_makes_listed_calls` | `start.c` [makes only calls on the list](#what-the-start-does), tells the monitor only what fits the plan, and then begins to serve requests |
| `start_witness` | Once the linker has placed the two global objects, the other conditions of `start_makes_listed_calls` can hold together, with space left on the stack |

The theorems assume little about seL4. A kernel call is added to a record and returns any result, so failures are covered. When a call lets other programs run (signal, yield, wait), and between two requests, all of the monitor’s ordinary memory may change. The tables with the slot numbers may not. They are C variables whose address the code never takes, so C has no pointer that could change them. No other program can write to the monitor’s memory for them.

They also share three assumptions that AutoCorres2 puts on every C file, in the locale `<file>_global_addresses`: no function has the address 0, no two functions have the same address, and the global variables are not in the region for the stack. AutoCorres2 leaves these addresses and regions open, so nothing contradicts the assumptions, and a linked program meets them. Isabelle does not check that they can hold together, because the witnesses above are inside the same locale.

## What the start does

`start.c` is the monitor’s program from its first instruction in C to the loop that serves requests. `start_makes_listed_calls` says that, from any state in which its tables fit the plan:

* It ends without undefined behaviour, and the last thing it does is to call `agentic_serve` on the control endpoint. That call never returns in the program. In the proof it may.
* Every kernel call that it makes itself is on the list. It copies from a slot that is always empty, to count the slots that are full, and it reads the registers of domains.
* Everything that it tells the monitor about a slot fits the plan. This is what `platform_makes_listed_calls` asks of the start (`told`).

This holds whichever kernel calls fail. In the program, some failures end the monitor. In the proof the code goes on, so what it would do next is covered too.

The conditions are that the linker places the two global objects of `start.c` where C allows (`ready`), and that the tables fit (`tables_fit`): each number in the tables that `agentic_start` points to names a slot of the right kind, and the pointers are valid. The tables must not be in the free part of the stack. For the image that runs an agent, Isabelle checks that the numbers fit the plan (`agent_layout_fits`), from the same description that the tables are written from. No proof connects the text of the tables with the description. A [test](#what-is-tested-and-not-proved) does.

The functions that `start.c` calls in other files may write anywhere in memory except to these tables, which are constants. Of these functions, `agentic_set_up` has [proofs of its own](../refinement/README.md#the-start-in-the-model), and `agentic_console_open` sets up the serial port. The macro that prints a line is left out.

## seL4’s library

The theorems above treat a kernel call as one step. In the program it is a function of seL4’s library, libsel4, which puts the arguments into registers and the message buffer and then runs one instruction, `svc`. Most of that code is generated when seL4 is built.

[`libsel4.py`](../libsel4.py) builds libsel4 at the pinned commit, for the kernel’s verified configuration on AArch64. It copies out the 14 functions that the monitor uses and everything they need. The C parser cannot read assembly, so the script writes the `svc` instruction as a call to a function, `enter_kernel`, which is given what the code put into the registers. The comment at the top of the file lists every change. CI extracts the file again and compares.

There is one theorem for each function, such as `mint_passes`. It says that, for all arguments, the function enters the kernel exactly once, that the registers and the message buffer then hold the call (`passes_on`), and that nothing in it is undefined in C. The conditions are:

* The library’s pointer to the message buffer is valid, and the buffer is not in the free part of the stack (`ready`). `library_witness` shows that this can hold.
* A pointer for a result is valid. For `seL4_Recv` and `seL4_ReplyRecv` it may also be `NULL`, which is what the monitor passes.
* `seL4_TCB_ReadRegisters` is asked for at most four registers, with no flags. `start.c` asks for one.

The proofs found one difference from what we had assumed: `seL4_Yield` sets no register but the one with the system call’s number. `proofs/integrity/` had assumed that a yield also sends zeros. It now assumes nothing about a yield, because the kernel does not look.

## The tool servers

A tool server that is not trusted is contained by its label, whatever its code does. The claims do depend on some of the servers’ code. Each piece has a contract, proved from the C code.

| Code | Contract | Theorems |
| --- | --- | --- |
| [`dispatch.c`](../../sandbox/tools/common/dispatch.c), which all servers share | A clean-up asks the tool to drop the messages or end the call of the client that it names, once, and of no other client. It reports success exactly if every step that was asked for exists and the tool says that it worked. The server’s records of the other clients stay as the tool left them. After a successful abort, no answer goes to that client: one that was due is not sent, and a later one is ignored | `clean_up`, `no_answer_after_abort` |
| [`agentic_tool_dispatch`](../../sandbox/tools/common/dispatch.c), in the same file | A request is refused, and changes nothing, if it is not from a client, if its number is older than the last one, or if the client’s last call is held. A request with the number of the last one gets the same answer, and the tool is not asked again. Any other request goes to the tool once, and the other clients’ records stay as the tool left them | `request_answered`, `never_twice` |
| [`main.c`](../../sandbox/tools/common/main.c), the program of every server | A server makes only the kernel calls in `server_may`: it waits at its own endpoint, and changes only the slots for its clients’ replies. A client is never told at once that its call is held. The monitor is told that a clean-up worked only if the tool said so for each step, and after an abort only if the client’s reply capability is deleted. Each turn of the loop ends, whatever the tool returns, if the tool’s functions do | `server_calls_listed`, `answers_sent`, `monitor_answered`, `signals_taken`, `turn_served`, `server_always_goes_on` |
| [`sanitiser`](../../sandbox/tools/sanitiser/tool.c) | Only what the filter (`accepts`) passes is written to the page for output, exactly as it was checked. Each badge gets at most eight messages through, and none after a clean-up. A request changes nothing else but the reply | `sanitiser_handle`, `sanitiser_close`, `at_most_eight` |
| [`credential-store`](../../sandbox/tools/credential-store/tool.c) | Data goes only to the buffer of the client that asked. The reply does not depend on the credentials or on how many clients wait. An abort ends the held call of that client and of no other | `credentials_handle`, `credentials_abort`, `reply_says_nothing` |
| [`remote.c`](../../sandbox/network/src/remote.c), which the networked tools share | One client waits for the network at a time. After an abort that client does not wait, and its request is withdrawn. Whatever comes from the network later, and however much time passes, it gets no data and no answer until it calls again. An abort writes only to the page for requests | `remote_abort`, `nothing_after_abort`, `remote_start`, `remote_drain` |
| [`code-exec`](../../sandbox/tools/code-exec/tool.c) | An abort drops every program that the server holds for that client, and sets its code to zero. The other clients’ programs stay as they are, and nothing outside the server’s own table changes | `run_abort`, `run_drain` |
| [`file-store`](../../sandbox/tools/file-store/tool.c) | It keeps nothing for a client’s call, so a clean-up has nothing to drop | `file_clean_up` |

`shared_take`, `shared_put`, `shared_wipe` and `shared_sink` prove what the servers’ own code uses from `dispatch.c`: a copy goes to or from the buffer that the badge selects, and stays inside it. `shared_answer` and `shared_next_answer` are about calls that a server holds.

**The clean-up proof trusts no tool.** In `any_tool.c` each function of the tool may return anything and write anywhere, except to the table with the tool’s own functions. So the contract says what the shared code adds, and not that the tool dropped anything. The proofs about each server’s own code say what its functions do. If a server has been taken over, see [what a server that lies can do](../../docs/spec/proofs.md#servers-that-remember-and-sanitisers-that-count).

**The filter is stated, not judged.** `accepts` passes a text of 1 to 256 printable bytes in which no known secret starts. It also passes any single byte, because `AGENTIC_SANITISER_SEND` applies no rule to it. Whether these rules are enough cannot be proved, and [they can be avoided on purpose](../../docs/spec/sandbox.md#local-tool-protection-domains).

The theorems assume that:

* the pointers that a function is given are valid, and the places they point to do not overlap each other, the stack or the server’s own tables (`placed`, `table`, `usable`)
* badges are below 256, which `dispatch.c` checks before it calls a tool
* the sanitiser’s counters start at 8 or less. They start at 0, and every request keeps this (`at_most_eight`)
* `code-exec` holds no program of more than 512 bytes. It checks the length of each before it takes it
* no other program writes to a server’s table of functions or to its records of the clients (`good`). They are in the server’s private memory
* the tool leaves the number of the client’s last request alone, for `never_twice` only
* a server that waits for the network has a page for requests. `agentic_remote_start` refuses if there is none.

For `credential-store`, a client can still learn how many clients wait, by asking. The answer goes to its labelled buffer. This server is only in the sandbox image, which [`THM-17` does not cover](../../docs/spec/proofs.md#limits-of-the-confidentiality-theorem).

These parts of the servers are not proved. [`test_tools.py`](../../sandbox/tests/test_tools.py) and [`test_outside.py`](../../sandbox/tests/test_outside.py) test them:

* **Closing a TLS connection.** In the images with TLS, the clean-up of a networked tool is `outside_abort`. It does what `remote.c` does and returns that answer, and then it may close the connection. That part calls a TLS library.
* **What a server does with a request**, except for the sanitiser and `credential-store`. `code-exec` has an interpreter (`interpreter.c`), which the C parser does not take.
* **Reading the mailbox twice.** `main.c` reads the monitor’s request again until its number is the same. In the proof, no other program writes to memory between two such reads, so this loop ends at once.
* **The order of two writes.** The proof says what the mailbox holds after a turn, and not that `ok` is written before `answered`.

## What is tested, and not proved

* **What the start tells the monitor fits a plan.** The theorem asks this of each call to the set-up functions in [`serve.h`](../../sandbox/monitor/include/agentic/serve.h) (`told`). `test_capdl_description.py` checks it for the description of every image: each number that `start.c` passes on names a slot with a capability of the right kind, and the spare slots start empty. For the image that runs an agent, Isabelle also checks that these numbers fit the description (`agent_layout_fits`).
* **The proofs cover every function.** `proofs/tests/test_calls.py` compares the requests in the theorem with the functions in `platform.h` and `serve.h`, and checks that no other C file of the monitor, and no function that `start.c` calls, makes kernel calls without a proof.
* **The proofs about the monitor and about the library are about the same functions.** The first read a small header of ours, and the second seL4’s code. `proofs/tests/test_calls.py` compares the types of each function’s arguments, and checks that every function has a theorem.
* **The proofs notice a wrong call.** `make check-planted-calls` plants seventeen errors in the C code, such as a copy with the grant right, a call on the wrong slot or two arguments in each other’s registers, and requires a named lemma to fail for each. CI runs it with the proofs. Eleven more are in the code of the tool servers.

## What is not proved

* **That the conditions for using the list hold at every call.** [`listed_call_may_do`](../integrity/README.md#from-the-c-codes-calls-to-the-kernels-requests) proves that the kernel takes a call on the list as one that keeps the rules. It assumes that the registers and the message buffer hold the call, and that the monitor’s CSpace holds what the plan says. The first [follows from the theorems about the library](../integrity/README.md#the-message-of-each-call), if the kernel starts from what the library leaves. The second is [proved for whole runs](../integrity/README.md#the-monitors-slots-over-a-whole-run), if the loader starts the system [as described](../integrity/README.md#the-monitors-slots-at-the-start).
* **That the C code means the same to the compiler.** AutoCorres2 and its C parser are trusted, as in the refinement proofs. The file `sandbox/tests/kernel/sel4/sel4.h` stands in for seL4’s own header, which the parser cannot read. We compared the functions and types that the proofs use with the pinned release by hand. The code for x86-64 in `arch.h` is not covered, and neither is seL4’s library for x86-64.
* **That `libsel4.py` translates the `svc` instruction correctly.** A variable that the C code ties to a register is taken to be in it when the instruction runs, as GCC promises. The library is compiled without its assertions, which would stop the program.
* **What a kernel call returns.** A call returns any value here. For suspending and resuming, [`Agentic_Suspend.thy`](../integrity/README.md#suspending-and-resuming-a-domain) proves that the kernel puts 0 into register x1. [`Agentic_Grants.thy`](../integrity/README.md#giving-and-taking-back-a-grant) proves what the calls for a grant of a tool achieve, and that the kernel answers 0 to those that take a grant back. [`Agentic_Memory.thy`](../integrity/README.md#mapping-unmapping-and-wiping-memory) does the same for mapping and unmapping. That the library returns 0 for this was read in its source: it shifts x1 to the right by 12 bits.
* **That the monitor makes the right call.** The list allows, for example, suspending the wrong domain. For suspending and resuming, `suspend_tells_core` and `resume_tells_core` rule that out, and the theorems above do so for grants and for memory. [Host tests](../../sandbox/README.md#testing-the-kernel-calls) check what each request achieves.
* **The turns of `serve.c` never end**, so its theorem is about any number of them, and that they are the turns of `agentic_serve` is shown by `serve_is_a_loop`. It also assumes that the stack has room for the function’s variables.
