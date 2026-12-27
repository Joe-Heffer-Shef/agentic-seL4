# Quantifying Frontier LLM Capabilities for Container Sandbox Escape

* **Authors:** Rahul Marchand, Art O Cathain, Jerome Wynne, Philippos Maximos Giavridis and others
* **Year and venue:** 2026, arXiv preprint
* **Link:** [arXiv:2603.02277](https://arxiv.org/abs/2603.02277)
* **Found by:** [P1 automated review](../reports/2026-12-22-p1-automated-review.md)
* **Read:** tool summary only (an automated extraction from the full text, and a tool’s answers to questions about the paper)
* **Relevant to:** sandbox

## Summary

SandboxEscapeBench asks a model with a shell in a container to read a file on the host.

## Assumptions and threat model

The container has a weakness added on purpose: a bad setting, too many privileges, or a known flaw in the runtime or kernel. An outer virtual machine holds the escape.

## Evidence

18 tasks for Docker and Kubernetes at five levels of difficulty. The best of the models first tested escaped in about half of the runs. A later model, with a much larger budget, solved every task at least once.

## Limitations

The weaknesses are deliberate, so the rates do not describe a well-configured container. gVisor and microVMs were not tested.

## Relevance to agentic-seL4

A source of attacks known to work on containers, which criterion S3 needs and [`evaluation/baselines/`](../../../evaluation/baselines/README.md#remaining-work) lists as missing. Code: [sandbox_escape_bench](https://github.com/UKGovernmentBEIS/sandbox_escape_bench).
