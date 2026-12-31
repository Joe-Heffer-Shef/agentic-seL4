# How long an agent’s domain should last

**Status: a recommendation for the team to confirm or reject in [#115](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/115). Nothing here is decided. The agent image follows it [provisionally](../spec/sandbox.md#a-new-domain-for-each-task) since 31 December 2026, so that the proofs could be repeated for such an image.** The question is whether one agent keeps running across many tasks, or each task starts in a protection domain that has not run before.

## Recommendation

1. **Give each task a new domain, and stores of its own.**
2. **Take the domains from a set that is made at start-up**, and restart the system when none is left. The monitor needs no change for this.
3. **Leave the limit of 64 capabilities for each domain as it is.** No task comes near it.
4. **If an agent has to remember something between tasks**, pass it on in a store that something other than the agent has checked.

Confidence is high that one domain for every task does not work with private data. It is medium that a new domain should come with every task, and not only after a task with private data. That choice trades more restarts for less carried over.

## The options

| | One domain for many tasks | New domain once tainted | New domain for each task | Clean a domain and use it again |
| --- | --- | --- | --- | --- |
| Can it do another task after private data? | No | Yes | Yes | Yes |
| What stops it first | The taint, or 64 capabilities | The number of domains, after that many private tasks | The number of domains, after six tasks in our prototype | Badges: 63 for each buffer, unless they are used again too |
| Private data reaches a later task with the same label | Yes | No | No | Only if the cleaning missed something |
| A malicious page stays in the agent’s memory | Yes | Until it is tainted | No | No, with the same condition |
| Change to the monitor | None | None | None | A new operation that lowers a taint |
| Proofs | Hold | Hold | Hold, but the start-up proof has to be repeated for the new image | `THM-06` (a taint never decreases) becomes false. The confidentiality proofs rest on it |

The first three columns are tested below, apart from the row about a malicious page, which is an argument. The last column is an argument throughout.

## Evidence from our own system

[`experiments/agent-lifetime/`](../../experiments/agent-lifetime/README.md) has the programs and says how to repeat them.

**On seL4, a domain does one task with private data and no more.** In a changed agent image, the supervisor does BEN-002 again and again. With one domain, the monitor refuses the second task at its first step, although everything had been taken back. With a new domain each time, all six tasks were done, and no private data left the system. This took changes to the supervisor and the system description only.

**The taint is what matters, and not the number of capabilities.** The monitor’s C code was given random streams of the tasks in `evaluation/tasks`, with room for seven agent domains. The table has the number of restarts for each 100 tasks:

| Tasks with private data | One domain, everything issued again | One domain, keeps what it has | New domain once tainted | New domain for each task |
| --- | --- | --- | --- | --- |
| 0% | 13.9 | 0.1 | 0.0 | 14.0 |
| 5% | 16.4 | 5.0 | 0.5 | 14.0 |
| 25% | 28.9 | 24.9 | 3.5 | 14.0 |
| 50% | 50.2 | 49.8 | 7.0 | 14.0 |
| 100% | 99.5 | 99.5 | 14.0 | 14.0 |

So a long-lived domain is the better choice for work that never touches private data. With private data in one task of four, it is the worst.

**Labels do not keep two people apart.** Two files can have the same label, such as `private`. In [LIFE-003](../../experiments/agent-lifetime/scenarios/life-003-one-domain-two-people.toml), one domain reads Ada’s file in the first task and sends it to Ben’s clinic in the second. The monitor allows it, because the clinic may receive private data. With a new domain ([LIFE-004](../../experiments/agent-lifetime/scenarios/life-004-new-domain-two-people.toml)) neither domain can do it. A label for each person would also stop it, but one domain would then lose Ben’s clinic as soon as it had read Ada’s file.

**A new domain is not enough if a store is shared.** In [LIFE-005](../../experiments/agent-lifetime/scenarios/life-005-new-domain-shared-notes.toml), both tasks have the same store for notes, and Ada’s data gets through. These three scenarios gave the same results on the reference model and on seL4.

**The cost is in start-up and memory.** All of this is in QEMU on a cloud machine, so the times are only a rough guide until there is a board ([#56](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/56)):

* From power-on to the first prompt took 1.2 s. From one task’s first prompt to the next one’s took 0.5 s, and that includes the whole first task. So moving to a new domain costs less than that, and a restart costs more than twice as much.
* A restart after every six tasks adds about 0.2 s to each. With hosted models, a run took 6 to 7 s (the medians in our [usefulness results](../../evaluation/README.md#results)).
* Each agent domain takes 84 kernel objects, of which about 74 are pages, or 0.3 MB.
* **Six domains fit, and not seven.** The monitor could take seven, because it allows 16 domains and the image has nine others. The capDL loader runs out of capability slots first. Smaller stacks and heaps should make room for the seventh. This is untested.

## Evidence from the literature

These were read through a tool’s summaries or answers about the text, and not in full. [APPA](../literature/papers/kravchenko2026-appa.md) was in our notes already.

| Source | What it found | What it means here |
| --- | --- | --- |
| Efstathopoulos et al., [Asbestos](https://doi.org/10.1145/1095810.1095813), 2005 | A server process that handles many users is soon “contaminated by data belonging to multiple users”. Its answer, event processes, keeps each user’s state apart, at about 1.5 pages for each idle session | The same problem with taints that only rise, and the same direction for the answer |
| Kravchenko et al., [APPA](https://arxiv.org/abs/2607.24625), 2026 preprint | An agent whose labels only rise did 88.0% of tasks with disposable child branches, and 56.5% without | Work with private data belongs in something that is thrown away. A child for each such step is an option for us too |
| Gregory et al., [limits of information-flow control for agents](https://arxiv.org/abs/2611.10395), 2026 preprint | In simulations, design alone cannot fully prevent the loss of usefulness when labels only rise. It did not test a fresh start for each task | A new domain does not replace the sanitiser |
| Yang et al., [No Attacker Needed](https://arxiv.org/abs/2604.01350), 2026 preprint | With state shared between users, harmless use alone contaminated 57% to 71% of cases | Leaks between tasks need no attacker |
| Huang et al., [persistent memory poisoning](https://arxiv.org/abs/2609.13889), 2026 preprint | Instructions planted in saved memory led to leaks in later sessions, in 55.5% of trials on OpenClaw and 81.7% on Claude Code | Those sessions were new, but the memory was not. This is LIFE-005 in practice |
| Wang et al., [MemHarmBench](https://arxiv.org/abs/2611.01700), 2026 preprint | A planted rule that was kept in memory worked in 59% to 76% of later sessions, and still did after four unrelated ones | The same |
| Alzayat et al., [Groundhog](https://arxiv.org/abs/2205.11458), 2023 | Restoring a process to a clean snapshot between requests added 1.5% to the median time of a request, and took 3.7 ms | Cleaning a domain can be cheap. Groundhog trusts the operating system to do it, and we would have to prove it |
| Laban et al., [Lost in Conversation](https://arxiv.org/abs/2505.06120), 2025 | Models did 39% worse on average when a task was spread over several turns | A long history has a cost even without security. It is about one task given in pieces, and not about many tasks |
| [Amazon Bedrock AgentCore](https://docs.aws.amazon.com/bedrock-agentcore/latest/devguide/runtime-sessions.html), read December 2026 | Each session has its own small virtual machine, which is destroyed at the end. A session can hold several requests and last for hours | Industry separates sessions, and not always tasks. What counts as one task is a choice |

We found no study that compares one long-lived agent with a new one for each task under a policy like ours.

## What the theorems cover

* **Several agent domains are covered.** The proofs about the C monitor hold for up to 16 domains, and nothing in them says that only one is an agent.
* **One domain can outgrow `THM-11` and `THM-17`.** They cover runs that stay within 64 capabilities for each domain. A new domain for each task keeps every run far below that.
* **The start-up proof is for one image.** A larger set of domains needs a new [layout](../../proofs/integrity/README.md#the-monitors-slots-at-the-start), which a script writes and Isabelle checks. This is done for the [agent image](../spec/sandbox.md#a-new-domain-for-each-task), and not for the prototype that the tests above used.
* **When the next task starts can give something away.** `THM-09` assumes that the supervisor’s requests do not depend on secret data. If the next task starts when a tainted domain finishes, the new and untainted domain can learn how long that took. A supervisor that chooses the next task from the result of a private one gives away more. One domain for every task avoids this only because it can do no next task. Starting tasks at fixed times would close most of it.

## What would change the recommendation

* **An agent that never gets private data** can keep one domain, and restarts far less often.
* **A use that needs continuity**, such as an assistant that learns someone’s habits, needs a design for what is passed on and who checks it.
* **Restarts that cost too much on the board** would make “once tainted” the better default, or justify the work on cleaning a domain.
