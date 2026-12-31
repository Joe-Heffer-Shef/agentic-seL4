# Changelog

What each release contains, and what its proofs do and do not show. Versions follow [Semantic Versioning](https://semver.org/). While the first number is 0, anything may change between releases.

## Unreleased

* **Several tasks in one run.** One start of the agent image does up to six tasks, each with [an agent domain and stores of its own](docs/spec/sandbox.md#a-new-domain-for-each-task). The start-up proofs cover this image. Each task has [a time limit](docs/spec/sandbox.md#a-time-limit-for-each-task) of one hour, so that an agent that never finishes does not stop the later ones. The team has still to confirm this design.

## 0.1.0

The first release: a prototype sandbox for AI agents on the seL4 microkernel, with a machine-checked confidentiality proof of its policy code, under stated assumptions.

**This is a research prototype. Do not use it to protect real data.** No outside expert has reviewed its definitions and assumptions, and no outside team has tried to break it. It is one person’s preparation for the Agentic-seL4 research project, not an official release of that project.

### What it does

* **A capability monitor on seL4.** It decides what an AI agent may use, and can give, reduce and withdraw permissions while the agent runs. An agent that reads private data loses its direct routes to the outside, and can then send only through a sanitiser, a program that checks each message.
* **An image that runs an agent.** A language model chooses what the agent does, using files, code execution, web pages and email. It runs in the QEMU emulator, and the tests stand in for outside sites and mailboxes.
* **A test suite of attacks.** It covers prompt injection, data exfiltration, tool misuse and privilege escalation, with everyday tasks to check that the agent stays useful.

### Results

| Question | Result |
| --- | --- |
| Does it contain a hostile agent? | 21 of our own 24 test attacks were contained on seL4 in QEMU. The other three are [known limits](#known-limits) |
| Can an agent still do its work? | Two small models did the task in 81% and 82% of runs, against 98% and 91% without the policy |
| Is it proved? | All 18 planned theorems are proved in Isabelle/HOL, with no gaps (`sorry`) and no axioms of our own |

The [progress report](docs/project/progress.md) has the details.

### What is proved

* **The policy keeps secrets.** What an observer sees does not depend on data above its level, except through what a sanitiser releases. This holds while permissions change, and whatever the agent does ([`THM-09`](docs/spec/proofs.md#end-to-end-confidentiality-thm-09)).
* **The monitor’s C code follows the policy.** The same result holds for the C code that makes the decisions (`THM-17`), in the image that runs an agent.
* **Untrusted programs cannot tamper through the kernel.** seL4’s own integrity rules hold over whole runs, including the monitor’s kernel calls, if the system starts as described ([integrity proofs](proofs/integrity/README.md)).
* **The monitor’s kernel calls for one agent leave the others alone.** They do not change another domain’s private memory, or the capabilities it holds apart from a few listed exceptions ([bounds](proofs/integrity/README.md#what-the-monitors-calls-change)).

### What is assumed

* **The kernel does what the confidentiality proof expects.** This is the largest gap. We prove it from seL4’s own specification for the calls that stop and restart an agent, and for those that give and take back a tool. For shared memory, tool servers and what an agent can do between requests, it is assumed ([assumptions](proofs/refinement/README.md#what-the-proof-assumes-about-the-platform)). One theorem (`THM-18`) joins these proofs, with [each part that is assumed](docs/spec/proofs.md#everything-that-is-still-assumed) as a named condition. No session applies it to seL4’s specification, so a reader has to check that the two sides mean the same.
* **seL4’s loader builds the system as described.** This includes the page tables, which decide what memory each program can reach. The loader has no proof.
* **The sanitiser lets through only what it should.** The proofs do not judge its choices.
* **The tools are right.** This includes Isabelle, AutoCorres2 (which reads the C code into Isabelle) and the C compiler. Isabelle2025-2 has known soundness bugs, so we check every proof again with [a patched copy](docs/spec/proofs.md#soundness-bugs-in-isabelle2025-2). It accepts them all.
* **Our checks on the proofs are sound.** AI agents wrote many of the proofs, so an audit rejects ways to fake one. An AI agent has reviewed the audit’s most sensitive parts, but [no person has](docs/spec/proofs.md#who-has-reviewed-the-ml).

### What is not covered

* **Timing.** An agent may signal through how long things take. A tool that does not answer the monitor can also give away up to one bit for each request.
* **A supervisor that reacts to secrets.** The proofs compare runs in which the supervisor makes the same requests.
* **Failed kernel calls.** The confidentiality proof is about runs in which every call works. A weaker result covers the others (`THM-16`).
* **The sandbox test image.** Its credential store does not meet a condition of the confidentiality theorems, so they cover only the agent image.
* **Many tasks in one run.** The agent image does one task for each start. Tests suggest giving each new task a [new domain](docs/proposals/agent-lifetime.md), an isolated program with its own memory and permissions, but the image does not do this yet.
* **Real hardware.** Everything has run in QEMU only. There are no performance figures.

### Known limits

Three test attacks succeed, because every step they take is allowed:

* The sanitiser does not recognise the format of a secret, and lets it through (`EXF-003`).
* An agent writes a credential that it may use into a log that it may write (`EXF-004`).
* A malicious bill makes the agent pay the attacker with a payment tool that it was given (`TM-003`).

### Trying it

Start with [Getting started](docs/getting-started.md). `make test` needs only Python 3.11 or later. Building the images and checking the proofs need Docker.

Experts can help most by answering the review questions in issues [#100](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/100) to [#105](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues/105). To cite this release, use [`CITATION.cff`](CITATION.cff).
