# Scopus search strings

These have not been test-run, so expect to adjust them after the first results. The related prompts are in [ai-search.md](ai-search.md).

## S1: Agent sandboxing and permissions

Related prompts: P1, P2.

```text
TITLE-ABS-KEY(("LLM agent*" OR "AI agent*" OR "language model agent*") AND (sandbox* OR isolation OR "access control" OR "least privilege" OR "information flow")) AND PUBYEAR > 2022
```

## S2: seL4 and microkernel verification

Related prompts: P3, P4, P5.

```text
TITLE-ABS-KEY((seL4 OR microkernel OR "separation kernel") AND ("formal verification" OR "information flow" OR noninterference OR capabilit* OR revocation))
```

## S3: AI-assisted theorem proving

Related prompt: P6.

```text
TITLE-ABS-KEY((Isabelle OR "interactive theorem prov*" OR "proof assistant*") AND ("language model*" OR "neural theorem proving" OR "proof synthesis" OR "proof repair")) AND PUBYEAR > 2019
```
