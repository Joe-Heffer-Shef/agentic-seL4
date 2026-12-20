# Capabilities and the capability derivation tree

Working notes for the capabilities and IPC tutorials. Check details against the [seL4 reference manual](https://sel4.systems/Info/Docs/seL4-manual-latest.pdf), chapter 3 (capability spaces), before relying on them.

## The CNode operations

All take a CNode capability to operate on, a slot index and a depth (the number of bits to resolve; `seL4_WordBits` for the root CNode in the tutorials).

| Call | Effect on the destination slot | Effect on the CDT |
| --- | --- | --- |
| `seL4_CNode_Copy(dest_root, dest_index, dest_depth, src_root, src_index, src_depth, rights)` | New capability to the same object, rights masked by `rights` | New capability is derived from the source |
| `seL4_CNode_Mint(…, rights, badge)` | As Copy, and sets a badge on an endpoint or notification capability | Derived from the source |
| `seL4_CNode_Move` / `Mutate` | Capability moves to the new slot (Mutate can also change the badge) | Position in the tree moves with it |
| `seL4_CNode_Delete(root, index, depth)` | Slot becomes empty | Removes that one capability; deleting the last capability to an object destroys the object |
| `seL4_CNode_Revoke(root, index, depth)` | The named capability stays | Deletes every capability derived from it |

## Why the CDT matters for agent safeguards

A supervisor that holds the original capability can hand an agent component a derived, rights-reduced and badged capability, and later call `Revoke` on its own copy to remove the agent’s access, including any copies the agent made of it. The badge tells a server which client sent a message. Both properties are enforced by the kernel rather than by the agent’s cooperation.

## Experiments to try

1. In the capabilities tutorial, Copy the TCB capability into a free slot, then Copy that copy. Revoke the first copy and check with `seL4_TCB_SetPriority` (or by reading the error from another Copy into the same slot) which slots are now empty.
2. Mint two badged copies of an endpoint, give one to each of two clients and confirm the server sees the different badges. Revoke the unbadged original and observe what happens to the clients’ next `seL4_Call`.
3. Copy with reduced rights (for example without `seL4_CanWrite` on an endpoint) and confirm the kernel refuses the operation the right would have allowed.
