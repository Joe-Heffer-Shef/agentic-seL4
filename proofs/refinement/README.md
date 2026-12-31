# Refinement to the C monitor

The proofs of `THM-11`, `THM-16`, `THM-17` and `THM-18`: the monitor’s C code does what the abstract model says, so [the model’s theorems hold for it](#the-main-theorems). It covers [`core.c`](../../sandbox/monitor/src/core.c), which makes every policy decision and contains no kernel calls.

They are audited in the [same way](../../docs/spec/proofs.md#axiom-discipline-and-non-vacuity-c8-s7) as the theorems about the model. Isabelle cannot say whether the definitions mean what we intend, so [a person has to check those](#definitions-that-a-person-has-to-check).

| Session | Contents |
| --- | --- |
| `Agentic_seL4_C_Core` | `Agentic_C_Plat.thy` describes the state behind [`platform.h`](../../sandbox/monitor/include/agentic/platform.h). `Agentic_C_Monitor.thy` reads `core.c` and abstracts it with [AutoCorres2](https://www.isa-afp.org/entries/AutoCorres2.html) |
| `Agentic_seL4_C_Base` (`base/`) | The abstracted code together with the model’s invariants, kept as a saved heap |
| `Agentic_seL4_Refinement` (`proof/`) | The state relation and the proofs about each C function |

The theories in `proof/` build on each other in this order:

| Theory | Contents |
| --- | --- |
| `Agentic_C_Pointers.thy` | Where each domain, object and capability sits inside the monitor |
| `Agentic_C_Encoding.thy` | How C words stand for rights, labels and kinds |
| `Agentic_C_Cut_Sets.thy` | Facts about the abstract state alone: what the loss of rights leads to when no two capabilities share a badge |
| `Agentic_C_Relation.thy` | The relations between the C state and the abstract state, [between operations and partway through one](#the-two-relations) |
| `Agentic_C_Frames.thy` | What a write to one field leaves unchanged |
| `Agentic_C_Helpers.thy` | Specifications of the platform calls and of `core.c`’s helpers up to `issue` |
| `Agentic_C_Cleanup.thy` | What `unmap`, `leave_server`, `clean_up` and the functions they call do to the C state when every platform call succeeds |
| `Agentic_C_Cleanup_Refines.thy` | `clean_up` matches `cleanup_one` followed by `leave_servers`, when every platform call succeeds |
| `Agentic_C_Cut_Order.thy` | Facts about the abstract state alone: cutting capabilities off one at a time, and leaving servers after each one, ends in the state that the model reaches |
| `Agentic_C_Taint.thy` | `cut_off`, `raise_taint` and `agentic_taint` match `cut_cap`, `do_taint` and `OpTaint`, when every platform call succeeds |
| `Agentic_C_Witness.thy` | A C state and a reachable abstract state that satisfy the relations, [so that the theorems are not vacuous](#a-state-that-satisfies-the-relations) |
| `Agentic_C_Revoke_Narrow.thy` | `agentic_revoke` and `agentic_narrow` match `OpRevoke` and `OpNarrow`, when every platform call succeeds |
| `Agentic_C_Mint.thy` | `agentic_mint` and `agentic_declassify` match `OpMint` and `OpDeclassify`, when every platform call succeeds and the holder has a free slot |
| `Agentic_C_Evict.thy` | `change_client` matches the model’s step of the same name followed by `leave_servers`, when every platform call succeeds |
| `Agentic_C_Grant_Order.thy` | Facts about the abstract state alone: leaving servers before the capability is issued, and again after the taint, ends in the state that the model reaches |
| `Agentic_C_Grant.thy` | `agentic_grant` matches `OpGrant`, when every platform call succeeds and the holder has a free slot |
| `Agentic_C_Setup.thy` | `agentic_init`, `agentic_add_pd`, `agentic_add_object` and `agentic_set_badges` [set up a state that satisfies `state_rel`](#setting-up-the-monitor) |
| `Agentic_C_Failure_View.thy` | [What must stay true when a platform call fails](#when-a-platform-call-fails), stated about a summary of the C state. It does not mention the C code |
| `Agentic_C_Failure_Helpers.thy`, `Agentic_C_Failure_Slot.thy` | The helpers of `core.c` up to `clean_up`, and `cut_off`, keep it true |
| `Agentic_C_Failure_Taint.thy`, `Agentic_C_Failure_Issue.thy` | `raise_taint`, then `agentic_taint`, `agentic_narrow`, `agentic_revoke`, `agentic_mint` and `agentic_declassify` keep it true |
| `Agentic_C_Failure_Evict.thy`, `Agentic_C_Failure.thy` | `evict`, `agentic_grant`, and then any sequence of requests from start-up |
| `Agentic_C_Dispatch.thy` | `agentic_dispatch` runs the operation that a message names, and [refuses a malformed one](#any-message) |
| `Agentic_C_Requests.thy` | The six operations in one theorem: [what the monitor does with any message](#any-message) is what the model does with the action that it names |
| `Agentic_C_Outcomes.thy` | Every request ends in some state, and leaves [what start-up fixed](#a-step-of-the-monitor) as it was |
| `Agentic_C_Step.thy` | One [step of the C monitor](#a-step-of-the-monitor) is one step of the model |
| `Agentic_C_Observe.thy` | A domain’s taint, what it holds and whether it runs, [read from the C state](#a-step-of-the-monitor) |
| `Agentic_C_Start.thy` | `agentic_set_up`, which does the whole set-up [from a table](#setting-up-from-a-table) |
| `Agentic_C_Boot.thy` | The states in which the monitor starts stand for [a model booted with the same table](#the-start-in-the-model) |
| `Agentic_C_Outside.thy` | [What agents, tool servers and seL4 are assumed to do](#between-requests), and a proof that the model takes the same step |
| `Agentic_C_Domains.thy` | [What a domain can change](#between-requests), in the words of the proof about seL4 |
| `Agentic_C_Servers.thy` | The same for a tool server, and how the sixth condition of `THM-18` [follows from what a kernel shows](#with-the-kernel) |
| `Agentic_C_Covers.thy` | A run can be [made longer](#with-the-kernel) by any change that a domain or a server may make |
| `Agentic_C_Runs.thy` | Whole runs of the C monitor, and a proof that it meets the assumptions of `Agentic_Refinement.thy` |
| `Agentic_C_Example.thy` | A small system and what its runs do, for the witnesses and counterexamples |
| `Agentic_C_Refinement.thy` | [The three theorems](#the-main-theorems), which join all of the above, with their witnesses |
| `Agentic_C_Checks.thy` | Restates the three theorems, shows that each hypothesis is needed, and checks that none depends on an oracle |

`c-include/` has small versions of `stdint.h` and `stdbool.h`, because the C parser does not accept the GNU extensions in the system headers.

## Checking the proofs

```sh
mkdir -p workspace/.isabelle && chmod 0777 workspace/.isabelle
ISABELLE_CACHE_DIR=$PWD/workspace/.isabelle make check-refinement
```

This needs Docker. The first run downloads the AFP release pinned in [`proofs/docker/Dockerfile`](../docker/Dockerfile) and builds AutoCorres2, which takes about 20 minutes on eight cores. The cache directory keeps the result. The container’s user has a different ID from yours, so the directory must be writable by everyone.

CI runs this on every pull request that changes `core.c`, a header it includes, or a theory (`refinement` in `scripts/ci_plan.py`), and every night. A change to `core.c` that breaks a proof therefore blocks merging. Either the change is wrong, or the proof has to be updated in the same pull request.

`make check-planted-c` tests the proofs themselves. It plants errors in `core.c`, `Agentic_C_Plat.thy` and the definitions, and requires a named lemma to fail for each ([planted errors](../../docs/spec/proofs.md#planted-errors)). Add an error to `[[c]]` in [`planted_errors.toml`](../planted_errors.toml) for each new part of the C code or definition that the theorems depend on.

## What the proof assumes about the platform

The proof assumes that each function in `platform.h` does what `Agentic_C_Plat.thy` says. Those functions make the kernel calls and talk to tool servers, so they need a separate argument based on the seL4 proofs. [`proofs/calls/`](../calls/README.md) proves which kinds of call they make. That the calls have the effect described here is proved for [`suspend` and `resume`](../integrity/README.md#suspending-and-resuming-a-domain), for [`install`, `revoke`, `narrow` and `cut_off` of a tool](../integrity/README.md#giving-and-taking-back-a-grant), and for [`map`, `unmap`, `wipe` and grants of a store](../integrity/README.md#mapping-unmapping-and-wiping-memory), from seL4’s abstract specification and in a separate session. For `ask_server` it is assumed. The main assumptions are:

* **Capabilities.** The theory records the object, rights and badge that the kernel holds for each slot, and the state relation requires them to match the monitor’s own table.
* **Failure.** A failed call may leave less access than before, as `platform.h` allows, but never more. A failed `suspend` changes nothing. If giving a tool capability fails and cannot be undone, the capability would stay, and `platform_sel4.c` would suspend its holder and refuse to resume it. The theory leaves this case out, because it [cannot arise](../integrity/README.md#giving-and-taking-back-a-grant): seL4 never refuses the calls that undo. [One result](#when-a-platform-call-fails) also needs `suspend` never to fail (`plat_can_stop`). seL4 [never refuses this call](../integrity/README.md#suspending-and-resuming-a-domain).
* **Waiting for a server.** While the monitor waits in `agentic_plat_ask_server`, the server only drops messages with the given badge. On seL4 it can also serve other clients in that time, which the theory leaves out.
* **Memory.** What the kernel writes into the page tables is what the processor obeys, and a wiped page reads zero everywhere. This needs the TLB and the caches to work, which [no proof covers](../integrity/README.md#mapping-unmapping-and-wiping-memory).
* **A call made again.** A domain that is suspended while its call waits [makes the call again](../integrity/README.md#a-call-that-is-made-again) when it is resumed. The theory has each request once, because the servers drop repeats by their [request numbers](../../docs/spec/sandbox.md#calls-that-are-repeated).

It also assumes the sizes of C types on AArch64 as `c-include/stdint.h` gives them, with `L4V_ARCH=ARM64`. AutoCorres2 assumes 32-bit ARM if that is not set, and a build for the wrong size stops at `target_is_64_bit`.

## The two relations

`base_state_rel` holds between operations. `op_state_rel cfg m D P` also holds partway through one:

* the domains in `D` may be suspended
* the pairs of a domain and a buffer in `P` may have a mapping that still gives more access than the domain’s grants do.

It leaves out the invariants that hold only once clean-up has finished. `base_state_rel` is `op_state_rel` with both sets empty, together with those invariants (`base_state_relI`).

Both relations assume that a badge belongs to one capability (`badge_owner`), because no domain can copy a capability on seL4. `badge_owner_flat` derives this from the monitor’s invariants. Both also require every domain in a buffer’s `o_mapped` to be one that the C monitor knows. Without that, the model could keep a buffer’s contents where the C code wipes them.

## A state that satisfies the relations

`state_rel_witness` proves that some C state and some reachable abstract state satisfy `state_rel`, and so `base_state_rel` and `op_state_rel` too. This rules out that the theorems hold only because no state meets their assumptions. The state is not a trivial one:

* The monitor sits at a fixed address in memory with valid types, and every platform call succeeds.
* A client holds a buffer with read and write, a tool with write and call, and a second buffer with write alone. One server serves all three. Both buffers have contents, and the tool has a queued message and a call in progress.
* One taint is too high for both buffers but not for the tool. It takes the second buffer from the client, which cuts the client off from the server.

`agentic_taint'_refines_witness` applies `agentic_taint'_refines` to that state and taint. The client keeps read on the first buffer and loses every other right, including those on the tool.

One state does not cover every state. The witness does not show that each reachable abstract state has a matching C state. That the monitor’s own set-up leads to a state that satisfies `state_rel` is [proved separately](#setting-up-the-monitor). The witness has no store or sanitiser, and no domain is suspended.

## The order of clean-up

When a domain loses a buffer, `unmap` in `core.c` cuts it off from the buffer’s server at once. The abstract model does this in `leave_servers`, after the whole request, and `cleanup_one` does not do it. So `clean_up` does not refine `cleanup_one` on its own if the domain holds an endpoint of that server. `c_unmap` is defined as the change to the mapping followed by `c_leave_server`, so that the first part can be compared with `cleanup_one` and the second with `leave_servers`.

* `clean_up'_refines_cleanup_one` proves the first part.
* `leave_server'_refines` proves the second.
* `clean_up'_refines` joins them for a request that takes rights from one capability, as `narrow` and `revoke` do. The `taint` operation cuts capabilities off one at a time, so its proof uses this theorem for each one and then [combines the results](#raising-a-taint). A `grant` that evicts a client takes the rights from all of the client’s capabilities to the buffer before it cleans up, so this theorem does not cover it. That case has [its own proof](#granting-memory).

The C code cuts endpoints off in the order of a domain’s slots, and the model in the order of capability identifiers. `cut_set` describes the result without an order, and both sides are proved equal to it.

## Raising a taint

`raise_taint` in `core.c` goes through the domain’s slots and calls `cut_off` on each one that the new taint rules out. Each call can also cut the domain off from the server of a buffer that it lost. The model cuts all the capabilities first, in `do_taint`, and leaves the servers once at the end.

`cut_caps` describes the state after a set of capabilities has been cut, whatever the order. `partly_cut` says which sets the C loop can have reached after some of the slots, and `partly_cut_all` says that only one set is possible at the end. That is the set the model cuts (`tainted_cut_caps`).

* `cut_off'_refines` proves that `cut_off` matches `cut_cap` followed by `leave_servers`.
* `raise_taint'_refines` proves that `raise_taint` matches `do_taint` followed by `leave_servers`.
* `agentic_taint'_refines` proves that `agentic_taint` matches the model’s step for `OpTaint`, including the taint it returns. `agentic_taint'_no_such_domain` covers a request about a domain that does not exist, which changes nothing.

## Revoking and narrowing

In the model, `revoke` and `narrow` also delete everything derived from the capability. The C code has no such step, because no domain can copy a capability. `revoke_tree_leaf` and `narrow_cap_leaf` prove that nothing descends from a client’s capability, so the model changes that one capability too.

* `agentic_revoke'_refines` proves that `agentic_revoke` matches the model’s step for `OpRevoke`.
* `agentic_narrow'_refines` proves that `agentic_narrow` matches the model’s step for `OpNarrow`, if every right requested is one the capability was issued with.
* `agentic_revoke'_no_such_slot`, `agentic_narrow'_no_such_slot` and `agentic_narrow'_bad_rights` prove that a refused request changes nothing.
* `agentic_revoke'_refines_witness` and `agentic_narrow'_refines_witness` apply the first two to [the witness](#a-state-that-satisfies-the-relations). The client loses its second buffer and is cut off from the tool of the same server.

The C code and the model differ on a request to narrow with a bit that stands for no right, such as 16. `agentic_narrow` refuses it. The model never sees the bit, because `bits_to_rights` drops it, and can accept the request (`narrow_stray_bit`). For words without such bits, `narrow_bad_rights_refused` proves that the model refuses whatever the C code refuses.

## Minting and declassifying

Both operations use up a badge and then issue a capability to a domain. If the badge [selects a buffer](../../docs/spec/proofs.md#badges-and-buffers-thm-15), the domain must have that buffer. A mint also checks the domain’s taint, and raises it if the capability can call the tool.

* `has_buffer_matches` proves that `has_buffer` in the C code and `has_selected` in the model give the same answer. The C code goes through the objects, and the model through the live capabilities.
* `agentic_declassify'_refines` proves that `agentic_declassify` matches the model’s step for `OpDeclassify`, if the domain has every buffer that the badge selects.
* `agentic_mint'_refines` proves that `agentic_mint` matches the model’s step for `OpMint`, if the domain also has every such buffer and the tool admits its taint. This includes any capabilities that the new taint cuts off, which can include the new one.
* `agentic_declassify'_no_buffer` and `agentic_mint'_denied` cover a badge that selects a buffer the domain does not have. The second also covers a tool that does not admit the domain’s taint. Both sides deny the request, and both have used up the badge.
* `agentic_declassify'_refused` and `agentic_mint'_refused` say which answer the C code gives to every other bad request, and that nothing changes. `declassify_refused_by_both` and `mint_refused_by_both` list the ones that the model refuses too.
* `mint_and_declassify_witness` applies the theorems about a success and a denied mint to a second reachable state, which has a sanitiser. The mint there cuts the domain off from the tool’s server, so the new capability loses its rights at once.

The C code is stricter than the model in four cases, where the C code issues nothing and the model does not refuse the request:

| Request | Answer of the C code | Theorem |
| --- | --- | --- |
| The badge is above 255 | `AGENTIC_DENIED`, and nothing changes | `badge_limit` |
| The rights include a bit that stands for no right, such as 18 (write and a stray bit) | `AGENTIC_BAD_RIGHTS`, and nothing changes | `mint_stray_bit_accepted` |
| The domain does not exist. The model creates it | `AGENTIC_NO_SUCH_OBJECT`, and nothing changes | `missing_domain`, `no_domain_name` |
| The domain has used all 64 slots | `AGENTIC_NO_SPACE`, but the badge is used up | `agentic_declassify'_no_space`, `agentic_mint'_no_space` |

In the last case the C state matches the model state in which only the badge has been used. In the first three, the model can also end in a denial, if the badge selects a buffer that the domain does not have or the tool does not admit the domain’s taint.

## Granting memory

A grant issues a capability to a buffer or a store. If it lets a new domain read or write a buffer, every other client loses the buffer first and its contents are wiped. A grant with `read` also raises the holder’s taint.

The C code cuts each evicted domain off from the buffer’s server as it goes, and cuts the holder off when its taint rises. The model does both in one `leave_servers` at the end. `leave_once` proves that the two orders give the same state.

* `change_client'_refines` proves that `change_client` matches the model’s step of the same name followed by `leave_servers`, for any number of evicted domains.
* `agentic_grant'_refines` proves that `agentic_grant` matches the model’s step for `OpGrant`, if the object admits the holder’s taint or the rights leave out `write`. It covers buffers and stores, a buffer’s own server as the holder, and every set of rights without `call`.
* `agentic_grant'_not_admitted` covers a grant with `write` that the holder’s taint rules out. Both sides deny it, but only after the buffer has changed hands. The former clients have lost the buffer, and the new holder gets nothing.
* `agentic_grant'_refused` says which answer the C code gives to every other bad request, and that nothing changes. `grant_refused_by_both` lists the ones that the model refuses too.
* `grant_witness` applies the first two results about `agentic_grant` to reachable states with three domains. The client loses its buffer to a third domain, and with it a tool of the same server.

The C code is stricter than the model in three cases, where the C code issues nothing and the model does not refuse the request:

| Request | Answer of the C code | Theorem |
| --- | --- | --- |
| The rights include a bit that stands for no right, such as 18 (write and a stray bit) | `AGENTIC_BAD_RIGHTS`, and nothing changes | `grant_stray_bit_accepted` |
| The domain does not exist. The model creates it | `AGENTIC_NO_SUCH_OBJECT`, and nothing changes | `grant_missing_domain` |
| The domain has used all 64 slots | `AGENTIC_NO_SPACE`, but the buffer has already changed hands | `agentic_grant'_no_space` |

In the last case the C state matches the model state after the change of client and before the capability is issued. In the first two, the model can also end in a denial, if the object does not admit the domain’s taint.

## Any message

Every request reaches the monitor through `agentic_dispatch`, as an operation number and a list of 64-bit words. `decode` says which request a message stands for. It is written from the list of operations in [`monitor.h`](../../sandbox/monitor/include/agentic/monitor.h), and not from the C code. The proof cannot show that `decode` and `names` say what we mean, so a person has to check them.

| Message | What is proved | Theorem |
| --- | --- | --- |
| Any | The function behaves exactly as the request that `decode` gives, or as a refusal | `dispatch_runs` |
| Malformed: an unknown operation, the wrong number of words, or a number above 32 bits where the operation takes a 32-bit one | The answer is `AGENTIC_BAD_REQUEST`, and nothing changes | `message_malformed` |
| Names no action of the model: a domain, object or slot that does not exist, a bit that stands for no right, or a badge above 255 | It is refused, and nothing changes | `message_unnamed` |
| Names an action | The monitor reaches a state that matches the model’s, and its answer says the same. This includes the actions that the model refuses | `message_matches` |
| Any, when platform calls may fail | The monitor keeps the invariant behind [the result about failures](#when-a-platform-call-fails) | `message_safe`, `message_within_taint` |

`message_matches` assumes that every platform call succeeds. If the request issues a capability, it also assumes that the domain has a free slot. The theorems about full slots are listed under [minting](#minting-and-declassifying) and [granting](#granting-memory).

All of them assume that the pointer leads to as many words as the operation takes (`readable`), but only if the message has the right length. The code reads nothing from a message of another length. [`serve.c`](../../sandbox/monitor/src/serve.c), which receives the message and calls the function, is not covered by the proofs.

`message_witness` has two messages that meet the assumptions of `message_matches`. One revokes a capability, which changes the model’s state. The other grants one.

## A step of the monitor

[`Agentic_Refinement.thy`](../theories/Agentic_Refinement.thy) lists what an implementation has to show before the theorems about whole runs apply to it. These theorems prove the part of that list that is about `core.c`:

| Assumption | Theorem |
| --- | --- |
| `monitor_some`: every request ends in some state | `c_monitor_some` |
| `monitor_step`: if the request fits the limits and every platform call works, the new state matches the model’s | `c_monitor_step` |
| `monitor_safe`: the invariant is kept, whatever the platform calls return | `c_monitor_safe` |
| `rel_safe`, `safe_held`: a matching state is safe, and in a safe state no domain that can run holds `write` or `call` that its taint rules out | `c_rel_is_safe`, `c_safe_held` |
| `rel_taint`, `rel_held`, `rel_seen`, `rel_received`: a matching state shows what the model says | `c_rel_taint`, `c_rel_held`, `c_rel_seen`, `c_rel_received` |

[Start-up](#the-start-in-the-model) and [everything between requests](#between-requests) are covered below. [The main theorems](#the-main-theorems) join them.

A person has to check these definitions, because Isabelle cannot:

| Definition | What it says |
| --- | --- |
| `c_state` | The C memory and the platform’s state, what each domain has been told or has read, what each tool has acted on, and what each tool held at the start. `core.c` holds none of the last three, so no request changes them |
| `asks` | Which request of the model a request in the C code stands for. It turns numbers into names, as `names` does, but does not look at the state |
| `c_step` | The supervisor asks for something, and the C code ends in one of its outcomes. If no request in the C code stands for it, such as a badge above 255, the supervisor cannot ask for it and nothing happens |
| `c_limits` | At most 64 slots for each domain and badges up to 255. `np` and `no` are the domains and objects that are known to exist. The specification says [why 64 is enough](../../docs/spec/sandbox.md#how-many-capabilities-a-domain-can-be-given) |
| `c_taint`, `c_held`, `c_runs` | The taint comes from the monitor’s table. What a domain holds and whether it runs come from the platform’s state, and not from the monitor’s record of it |

`c_held` covers the slots that the monitor has filled. It leaves out capabilities that a domain starts with, and mappings of buffers. `within_taint` [covers the mappings](#when-a-platform-call-fails).

The relation between the two sides (`c_rel`) does not ask that `state_rel` holds for the model’s state itself, only for one that looks the same to every domain. The reason is that the model creates a domain when it is first used, and the C monitor knows them all from the start.

`c_monitor_safe` assumes that `suspend` never fails, as [the second result about failures](#when-a-platform-call-fails) does. `message_is_step` connects a step with `agentic_dispatch`, the function that receives the message.

## Setting up the monitor

The theorems about the operations assume that `state_rel` holds before the operation. `start_establishes_state_rel` proves that it holds when the monitor starts to wait for its first request. The caller runs `agentic_init`. It then adds domains and objects, and says with `agentic_set_badges` which badges select a buffer, in any order. The result satisfies `state_rel` with an abstract state that the model can reach, even if some of the calls are refused because a table is full or a server does not exist.

It assumes:

* the memory is valid, and the fields for domains and objects that the proof reads are zero, as in static storage (`zeroed`)
* the kind of each object is one of those in `core.h` (`kind_ok`). `agentic_add_object` does not check this.
* when the set-up is over and the monitor starts to wait, every domain can run, no endpoint has a message or a call in progress, and no domain apart from a buffer’s own server has the buffer mapped (`ready_plat`).

The set-up makes no platform call, so the theorem assumes nothing about the platform until the start-up has finished. [The next section](#setting-up-from-a-table) says why the system meets the last assumption.

What the buffers contain does not matter. The set-up does not wipe them, and the model’s objects start with the contents that the start-up leaves.

* `agentic_init'_starts`, `agentic_add_pd'_refines` and `agentic_add_object'_refines` prove that each function matches the model: `init_state`, `ensure_pd` and `add_object`.
* `agentic_set_badges'_refines` proves that the state after `agentic_set_badges` is the one that the model reaches when the buffer is added with these badges (`select_by_add_object`). The model has no separate step for them.
* `agentic_add_pd'_full`, `agentic_add_object'_refused` and `agentic_set_badges'_refused` prove that a refused call returns false and changes nothing.
* `setup_witness` runs the whole set-up from zeroed memory, while no domain can run. The start-up then fills the buffer, starts the domains and maps the buffer for its server. There is a client, a server, a buffer and a sanitiser. The badges 1 to 8 select the buffer. `agentic_declassify` issues the sanitiser to the client with badge 9, and denies badge 5 because the client does not have the buffer.

In the model, only a server’s domain exists before the first request, and `add_object` creates it. The C monitor also counts domains that serve nothing. `set_up_reachable` proves that the model can still reach the state, because a taint with no labels creates a domain and changes nothing else.

### Setting up from a table

The monitor’s start, [`start.c`](../../sandbox/system/src/start.c), calls one function, `agentic_set_up`, with a table of the objects in the [description of the system](../../docs/spec/sandbox.md#starting-from-a-capdl-specification). It stops the system if it returns false.

* `agentic_set_up'_does` proves that the function makes exactly the calls that the table describes, and returns true only if none is refused.
* `set_up_establishes_state_rel` proves what follows if it returns true. The monitor has the domains and objects of the table, with everything that the table says about them, and no others. No badge has been used. It satisfies `state_rel` as soon as the platform is ready. This is stated about the table (`ready_table`), so it can be compared with the description that the table comes from.
* `set_up_within_taint` adds the [property that holds whatever the platform calls return](#when-a-platform-call-fails), for any sequence of requests from then on.
* `set_up_witness` gives a table with a buffer and a sanitiser that meets the assumptions and is accepted.

### The start in the model

The main theorems start from a model that has just booted, with the secret data as a parameter. `Agentic_C_Boot.thy` builds that model from the same table that `start.c` passes to `agentic_set_up`.

| Definition | Meaning |
| --- | --- |
| `described` | The model’s object for one row of the table |
| `tools` | What `core.c` does not know: how each tool answers, and what each sanitiser lets through and where it puts it. This cannot depend on the secret data |
| `secrets` | The secret data: what the memory objects contain at first, and what each tool server holds |
| `c_boot`, `c_config` | The booted model, and its fixed configuration |
| `c_starts` | The states in which the C monitor can start to wait for requests. The set-up has accepted the table, the platform is ready (`ready_table`), domains can be suspended, and the memory objects contain the secret data |

* `c_starts_rel` proves that every such state stands for the booted model (`c_rel`), whatever the tools do. This is `init_rel` in `Agentic_Refinement.thy`.
* `c_starts_some` proves that there is such a state for any secret data, if the monitor accepts the table (`init_some`).
* `c_starts_witness` gives a table for which all of this holds, and whose configuration meets the conditions of the confidentiality theorems (`tight_config`). So some state satisfies `c_rel`.

### What the set-up proofs leave out

The rest of `start.c` is not proved. It makes kernel calls, which these proofs do not model. These are the reasons to believe that it meets the assumptions:

| Assumption | Evidence |
| --- | --- |
| The monitor’s memory is zero, and the table is valid memory (`zeroed`, `rows_ok`) | The monitor is a static variable. The table is a constant of the program or a page that only the harness writes, before the system starts |
| Every kind is one of those in `core.h` (`rows_ok`) | A host test checks the description of each image. The scenario harness writes the kinds from the same description |
| Every domain can run, and no message is waiting | `check_nothing_ran` stops the system unless every domain is still at its entry point. Such a domain has sent nothing. The monitor has the highest priority and is started last, so nothing runs after the check either, until it waits for the first request |
| No buffer is mapped for a client | A host test checks for each image that the specification maps a buffer only for its server, and that `map_for_servers` does the same. For the sandbox and agent images, `make sandbox-capabilities` asks the kernel |

## Between requests

Between requests, agents and tool servers use what the monitor gave them, and seL4 decides what they can do with it. `core.c` contains none of this. `Agentic_C_Outside.thy` therefore says what is assumed, about the same state as the proofs about `core.c`, and proves that these assumptions are what the model needs.

These definitions are the assumptions. [`proofs/integrity/`](../integrity/README.md#what-a-domain-can-do-between-requests) proves of seL4’s abstract specification what `c_slot`, `dom_does` and `c_silent` say about the kernel, and lists what is left. The two proofs are in separate sessions, so a person has to check that they say the same ([#123](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/123)), and that our programs behave like this:

| Definition | What it assumes |
| --- | --- |
| `c_slot` | A domain can reach objects only through the slots that the monitor has filled, with the object, rights and badge that the platform holds for that slot. For a buffer, the right stands for the mapping |
| `dom_does` | Using a slot needs the right for it. A message arrives with the badge of the capability it was sent with. A sanitiser passes on only what its filter lets through. A domain cannot copy a capability or pass one on |
| `srv_does` | A tool server takes its messages, all or one at a time, answers calls, or writes to a buffer that it serves |
| `c_outside` | An agent may be any program that knows what it has been told, its own taint and its own capabilities. A tool server may be any program that reads whatever its tool’s label covers. A suspended domain does nothing. The three theorems do not need that last part: every proof still passes if a suspended domain can act |
| `c_silent` | Any other step leaves the monitor’s tables and the platform’s state alone. seL4 keeps other domains out of the monitor’s memory |

From these it is proved that:

* every step has an outcome (`c_outside_some`)
* the model takes the same step (`c_outside_step`), if the step fits the model’s limits. An agent’s attempt to copy a capability does not fit, unless it asks for no rights
* the monitor’s safety invariant is kept, even after a platform call has failed (`c_outside_safe`)
* steps that the model does not have change nothing that it describes (`c_silent_step`, `c_silent_safe`)
* a domain changes exactly what `domain_changes` in [`Agentic_Kernel_View.thy`](../theories/Agentic_Kernel_View.thy) lists (`c_domain_changes`, `c_domain_can`). `proofs/integrity/` proves that seL4 lets a domain leave [no other message](../integrity/README.md#messages-and-grants)
* a tool server changes only what `server_effect` there lists, and fills only its own buffers (`c_server_does`)

These assumptions are not part of any definition. The [main theorems](#the-main-theorems) rest on them as well:

* **Only the supervisor sends requests.** The proofs treat every message as the supervisor’s. seL4 [keeps it so](../integrity/README.md#what-a-domain-can-do-between-requests) if the supervisor alone can send to the monitor’s endpoint at the start (`only_the_supervisor_sends`). The description of the agent’s image gives nobody else that capability.
* **No domain runs out of slots.** A domain can be issued at most 64 capabilities in its lifetime ([#79](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/79)). A run that needs more does not fit the limits, so only the result about failures covers it.
* **Each action is one step.** For a request to the kernel this is so, because seL4 handles one request at a time. For [shared memory](#shared-memory) it needs an argument.

### Shared memory

In the model a domain reads or writes a whole buffer in one step. A program reads and writes a few bytes at a time, and a client can read a buffer while its server is still writing to it. We keep the model, because every small access is already one of its steps:

* **A small read** is a read of the whole buffer by a program that uses only part of the answer. The model tells the domain more than it looked at, which is safe.
* **A small write** is a read of the buffer, and then a write of the same contents with that part changed. `small_write` proves that these two steps have this effect. The domain needs both rights for it, and the platform layer [refuses `write` without `read`](../../docs/spec/sandbox.md#rights-on-sel4) on a buffer.
* **A tool server’s small write** is one step of the model (`VFill`), because a server’s program sees its buffers before it acts.

So a run with small accesses is a run of the model with more steps, and the theorems hold for a buffer that is half written. The argument needs small accesses to happen one after another. They do on one processor, and the [system has one core](../../docs/spec/sandbox.md). With more processors, a processor’s rules for the order of memory accesses would matter. No proof covers that, or connects a program’s instructions with these steps.

## The main theorems

`c_implements` proves that the C monitor meets every assumption in [`Agentic_Refinement.thy`](../theories/Agentic_Refinement.thy). The three theorems are what follows, for any run from start-up. A run is any sequence of requests, actions of agents and actions of tool servers (`c_run`).

| Theorem | Which runs | What is proved |
| --- | --- | --- |
| `c_monitor_refinement` (`THM-11`) | Every request fits the limits, and every platform call succeeds | The model, run with the same events, ends with the same taint and capabilities for every domain. Every domain has been told the same and every tool has acted on the same. I2 to I6 hold in that state of the model |
| `c_monitor_confined` (`THM-16`) | Every run, whatever is asked for and whichever platform calls fail | No domain that can run holds `write` or `call` on an object that its taint rules out |
| `c_monitor_confidentiality` (`THM-17`) | Two runs as in `THM-11`, with different secret data. They look the same to an observer at the start, and the sanitisers release the same | They look the same to the observer at the end |

An observer at level L sees every domain whose taint is within L, with its capabilities and what it has been told, and every object whose label is within L, with its contents and messages (`c_low`). `THM-17` has one more condition, about the table: no object other than a sanitiser admits a label that it does not carry, and every buffer of a tool’s server carries at least the label of the tool (`tight_config`). A host test checks that the agent image’s table meets it. [The sandbox image’s does not](../../docs/spec/proofs.md#limits-of-the-confidentiality-theorem).

All three assume, as part of `c_run`:

* the monitor accepts the table, the table and the monitor’s memory are valid (`rows_ok`, `zeroed`), and [the platform is ready](#what-the-set-up-proofs-leave-out) when the monitor starts to wait (`c_starts`)
* a domain can always be suspended (`plat_can_stop`)
* platform calls do what [`Agentic_C_Plat.thy`](#what-the-proof-assumes-about-the-platform) says
* seL4, agents and tool servers do [only what is listed above](#between-requests), including the three assumptions that no definition states.

They say nothing about timing, or about what a failed call tells anyone.

`c_monitor_same_authority` adds a fact that needs no condition on labels. If no agent tries to copy a capability, every domain ends with the same taint and capabilities whatever the secret data are.

Each theorem has a witness (`…_nonvacuous`), a run that meets its assumptions. The supervisor lets a domain read a labelled buffer, and the domain reads it and sends a message to a sanitiser. For `THM-17`, two such runs have different secrets. `Agentic_C_Checks.thy` has a counterexample for each hypothesis, twelve in all: without it, the theorem is false.

### With the kernel

`kernel_confidentiality` (`THM-18`) is `THM-17` for runs in which the C monitor and a kernel move together. It takes any kernel that meets the six conditions in [`Agentic_Kernel_View.thy`](../theories/Agentic_Kernel_View.thy) and `Agentic_C_Kernel.thy`, in place of the assumption that platform calls do what `Agentic_C_Plat.thy` says. It adds that the kernel’s state shows what the C proof says of it at the end of each run. [The specification](../../docs/spec/proofs.md#the-c-monitor-and-the-kernel-together-thm-18) says which conditions are proved of seL4, and lists everything that is still assumed. `programs_follow_from_changes` reduces the sixth condition to `changes_follow`, which speaks only of what the kernel shows, so that the l4v session can prove it.

`Agentic_C_Covers.thy` is about the other direction: which steps of a kernel are part of such a run. For every change that `domain_changes` or `server_effect` allows, `reached_domain` and `reached_server` make the run longer by one event with that change. They choose the next action of the program, which leaves the run so far as it was, because a program’s action depends on what its domain has seen. [`proofs/joined/`](../joined/README.md#what-programs-do-on-sel4) uses this for seL4. It needs two facts about the C code: the kernel holds no grant outside the slots that `core.c` has counted (`filled`), and a domain that may write to a buffer has a grant for it (`written_by_grant`).

`Agentic_C_Calls.thy` connects the two descriptions of the platform. It proves that each function in `Agentic_C_Plat.thy` has the effect that `plat_effect` gives its call (`shown_of_calls`), and `Agentic_C_Outcomes.thy` proves that, if no call fails, a request changes the platform as some list of calls would (`fixed`).

### Definitions that a person has to check

[`proofs/statements/`](../statements/) lists every definition behind each theorem. Most describe the model and are shared with the other theorems. These are the ones that connect it to the C code and the system:

* [the platform](#what-the-proof-assumes-about-the-platform): `Agentic_C_Plat.thy`, and how `Agentic_C_Monitor.thy` attaches it to the C code
* [the monitor](#a-step-of-the-monitor): `c_step`, `c_limits`, and what is read from the C state
* [the start](#the-start-in-the-model): `c_starts`, `c_boot` and `c_config`
* [everything else](#between-requests): `c_outside` and `c_silent`
* whole runs: `system`, `c_run` and `c_usable` in `Agentic_C_Runs.thy`, and `c_shows` and `c_low` in `Agentic_C_Refinement.thy`
* [with the kernel](#with-the-kernel): `Agentic_Kernel_View.thy`, `shown_of` in `Agentic_C_Calls.thy`, and `stands`, `programs_follow` and `real_run` in `Agentic_C_Kernel.thy`.

## When a platform call fails

After a platform call fails, the monitor may stop a domain for good, and the model no longer describes the state. One property is proved for every run, whatever the calls return: a domain that can run does not hold `write` or `call` on an object that its taint rules out. `within_taint` states it about what the kernel and the page tables really give the domain, and not about what the monitor has recorded.

* `requests_within_taint` starts from any state that satisfies `state_rel` and allows any sequence of the six requests, with any arguments. These include requests that the monitor refuses and rights that seL4 cannot give.
* `start_within_taint` proves the same from the moment the monitor starts, for any domains, objects and buffer badges that the caller sets up, once the platform is ready (`ready_plat`).

Both have two conclusions:

| Which domains | What it needs |
| --- | --- |
| Every domain that the monitor has not marked as failed | Nothing about failures. Any call may fail at any time |
| Every domain that can run | `suspend` never fails (`plat_can_stop`). Every other call may |

The second needs its assumption. If changing a domain’s access and then suspending it both fail, nothing can stop the domain. `failed_domain_must_stop` gives a state that the proof’s invariant allows, in which such a domain runs with a right that its taint rules out. It shows that the invariant is not enough without the assumption, and does not show a run that ends in that state.

`start_within_taint_witness` proves that the assumptions of `start_within_taint` can be met on a platform where calls do fail.

What the property leaves out:

* A tool capability that stays behind because giving it failed and could not be undone. The proofs here assume that this cannot happen. [`Agentic_Grants.thy`](../integrity/README.md#giving-and-taking-back-a-grant) proves it from seL4’s abstract specification, in a separate session. `platform_sel4.c` is still prepared for it: the holder would never run again, as long as `suspend` works, and `sandbox/tests/test_platform.py` tests that.
* The access of a buffer’s own server, which is set up at boot. `kernel_rel` leaves it out too.
* Confidentiality. It is claimed only for runs in which every platform call succeeds.
* Capabilities outside the monitor’s slots, such as those that a domain starts with.
* A domain’s access while a request is still being handled. The property holds between requests.

The proofs summarise the C state as plain functions (`view`) and keep one invariant (`safe_inv`). A domain that has not failed is within its taint, and each of its writable mappings has a grant behind it. A domain that has failed is stopped.
