# Taming AI Agents with seL4

* **Authors:** Maysara Alhindi
* **Year and venue:** 2026, arXiv preprint
* **Link:** [arXiv:2611.38113](https://arxiv.org/abs/2611.38113)
* **Found by:** [P1 automated review](../reports/2026-12-22-p1-automated-review.md)
* **Read:** the sections cited here, in the full text; the rest through a tool summary
* **Relevant to:** sandbox

## Summary

Runs each AI agent and each tool in its own seL4 protection domain, on Microkit. A short policy file is turned into a static system description, and the wiring of the whole team is checked before boot.

## Assumptions and threat model

One attacker controls text that agents read. Another runs code inside an agent’s domain. The kernel, the generator, the supervisor, the tools and a relay on the host are trusted.

## Evidence

On the banking and slack suites of AgentDojo with gpt-4o-mini, successful attacks fell from 48% (358 of 747) to 7% (52 of 747). With the agent fully compromised by a script, the kernel blocked 181 attacks (73%). Nothing was proved about the prototype.

## Limitations

The author says that the prototype is not a verified deployment: it is a debug MCS build on an emulated board. Capabilities cannot change after boot, and calls within an agent’s rights are not stopped. The cost of the kernel’s checks was not measured.

## Relevance to agentic-seL4

The closest published work. Compare against its AgentDojo figures once the harness in [`red-teaming.md`](../../proposals/red-teaming.md) exists, using the same two suites. Run-time permissions and data-flow policy, which it leaves open, are what this project works on.
