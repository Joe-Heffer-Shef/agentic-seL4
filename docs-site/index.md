---
title: Home
hide:
  - navigation
  - toc
---

<div class="agentic-hero">
  <div class="agentic-hero__eyebrow">
    <span class="agentic-pill">Strand 1 · Secure sandbox</span>
    <span class="agentic-pill">Strand 2 · Isabelle/HOL proofs</span>
    <span class="agentic-pill">ARIA Safeguarded AI</span>
  </div>
  <h1>agentic-seL4</h1>
  <p class="agentic-hero__lead">
    A sandbox for exploring safeguarded AI agents on the <strong>seL4 microkernel</strong>.
    Even if indirect prompt injection compromises an agent, dynamic capabilities, monotonic
    tainting, revocation clean-up and machine-checked Isabelle/HOL proofs bound what it can do.
  </p>
  <div class="agentic-hero__actions">
    <a class="md-button md-button--primary" href="docs/getting-started/">Get started</a>
    <a class="md-button md-button--secondary" href="docs/">Browse learning path</a>
    <a class="md-button md-button--secondary" href="https://github.com/Joe-Heffer/agentic-seL4">View on GitHub</a>
  </div>
</div>

## Progressive learning path

New to the repository? Start with the Python-only checks, learn the capability model in plain English, and then dive into either strand.

<div class="grid cards" markdown>

* **Getting started**

    ---

    Tiered quick start from zero-dependency Python checks to Docker/QEMU seL4 tutorials, Isabelle2025-2 and Stanage HPC sweeps.

    [:octicons-arrow-right-24: Start Tier 1](docs/getting-started.md)

* **Core concepts &amp; CDT**

    ---

    Threat model, object capabilities, badges, the capability derivation tree (CDT), monotonic tainting and revocation clean-up.

    [:octicons-arrow-right-24: Core concepts](docs/concepts.md) · [CDT guide](docs/capabilities-and-cdt.md)

* **Strand 1 · Secure sandbox**

    ---

    Authoritative capability monitor specification (`I1`–`I8`), Python reference model, C11 control interface and agent-escape suite.

    [:octicons-arrow-right-24: Sandbox spec](docs/spec/sandbox.md) · [Model](sandbox/index.md) · [Evaluation](evaluation/index.md)

* **Strand 2 · Formal proving**

    ---

    Dynamic policy non-interference (`THM-12`), declassification, Isabelle/HOL theories, static proof auditor and AI prover orchestrator.

    [:octicons-arrow-right-24: Proof spec](docs/spec/proofs.md) · [Proofs](proofs/index.md) · [Prover](proofs/prover/index.md)

* **Project &amp; live progress**

    ---

    Objectives (`O1`–`O10`), success criteria (`S1`–`S10`), metrics and the generated progress report driven by `project/plan.toml`.

    [:octicons-arrow-right-24: Progress report](docs/project/progress.md) · [Objectives](docs/project/objectives.md)

* **Research &amp; references**

    ---

    Project overview, earlier research grounding the design, curated external reading on seL4 and Isabelle/HOL, and cluster guides.

    [:octicons-arrow-right-24: Overview](overview.md) · [Related work](docs/related-work.md) · [Resources](docs/resources.md)

</div>

## How the two strands fit together

A single machine-readable register (`project/plan.toml`) ties runtime sandbox engineering to formal verification and generated reporting.

```mermaid
flowchart TB
    Plan["project/plan.toml<br/>Objectives, criteria, metrics &amp; theorems"]

    subgraph S1["Strand 1: Secure sandbox (O1–O5)"]
        Spec1["Sandbox spec<br/>Invariants I1–I8"]
        Model["Python reference model<br/>&amp; monitor.h"]
        Eval["Agent-escape scenarios<br/>&amp; safeguarding gates"]
        Spec1 --> Model --> Eval
    end

    subgraph S2["Strand 2: Formal proving (O6–O10)"]
        Spec2["Proof spec<br/>Dynamic policy &amp; declassification"]
        Theories["Isabelle/HOL theories<br/>&amp; static proof auditor"]
        Prover["Premise search &amp;<br/>AI prover orchestrator"]
        Spec2 --> Theories
        Prover --> Theories
    end

    Plan --> S1
    Plan --> S2
    Model -. "mirrored by" .-> Theories
    Eval -. "cross-checks" .-> Theories
```

## Quick start (Python 3.11+ only)

Every core check runs with standard-library Python—no Docker, Isabelle or seL4 sources required:

```sh
make test          # scripts, reference model, scenarios, proof auditor, docs check & progress
make scenarios     # run agent-escape scenarios against the reference model
make evaluate      # compare model, static-model and unconstrained-model backends
make audit-proofs  # verify theories for axioms, sorries, witnesses and AI provenance
```

Ready to go deeper? Follow [Getting started](docs/getting-started.md) for Docker/QEMU seL4 tutorials, premise search over `l4v` and the Archive of Formal Proofs, and reproducible HPC workflows.
