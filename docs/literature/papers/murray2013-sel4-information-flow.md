# seL4: From General Purpose to a Proof of Information Flow Enforcement

* **Authors:** Toby Murray, Daniel Matichuk, Matthew Brassil, Peter Gammie, Timothy Bourke, Sean Seefried, Corey Lewis, Xin Gao, Gerwin Klein
* **Year and venue:** 2013, IEEE Symposium on Security and Privacy
* **Link:** [doi:10.1109/SP.2013.35](https://doi.org/10.1109/SP.2013.35)
* **Found by:** [P7 automated review](../reports/2026-12-27-p7-automated-review.md)
* **Read:** the sections cited here, in the full text
* **Relevant to:** proofs

## Summary

Proves that seL4 can keep partitions apart. If the system starts in a suitable configuration, one partition learns about another only through the channels that a fixed policy allows. The property is a form of intransitive noninterference called nonleakage.

## Assumptions and threat model

All code in the partitions is untrusted, and is modelled as a deterministic function of the registers and memory that it can read. The policy is fixed and no subject may hold `Grant` authority over another. Partitions run on a fixed schedule. Interrupts other than the timer’s are disabled, and so is direct memory access. The compiler, the assembly code, the hardware and the boot code are trusted.

## Evidence

Isabelle/HOL. Theorem 1 proves nonleakage for the kernel’s abstract specification. Theorem 2 carries it to the C code, because this form of the property is preserved by refinement. For that to hold, the specification may leave no choice open whose outcome a user can see. The authors had to remove such choices from the specification, since an implementation could settle them by looking at a secret.

## Limitations

Timing channels are outside the proof. Communication between partitions has to be set up in advance: deleting the last capability to another partition’s object is a two-way flow, so a spare copy of each such capability is kept where nobody can delete it. Synchronous calls also carry information both ways.

## Relevance to agentic-seL4

* **Follow its rule on open choices.** Which held call a server answers, and what it writes, must be decided by the server’s program or by the schedule. If the model leaves them open, the step to C code can leak.
* **Follow its treatment of untrusted code.** `Agentic_Flow_System.thy` already models agents as functions of what they have observed. The same can be done for tool servers.
* **Do not expect its theorem to cover our calls.** Agents and tool servers use synchronous calls, and the monitor changes their capabilities while they run. The theorem assumes a fixed policy, and treats a synchronous call as a two-way channel.
