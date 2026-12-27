# THM-08 and the Archive of Formal Proofs

`Agentic_BD_Security.thy` states the run bound behind `THM-08` (`high_run_bounded`) as an instance of the published definition of [bounded-deducibility security](https://isa-afp.org/entries/Bounded_Deducibility_Security.html). It is a session of its own, so `Agentic_seL4` still imports nothing but HOL. No registered theorem depends on it.

```bash
make check-afp    # download the entry, compare its digest and check the proof
```

| File | Purpose |
| --- | --- |
| `Agentic_BD_Security.thy` | The instance, its proof and a non-vacuity witness |
| `ROOT` | The session. `proofs/library_imports.py` fixes its text |
| `reviewed.sha256` | The digest of the one library file that the build may read |

[The specification](../../docs/spec/proofs.md#importing-from-the-archive-of-formal-proofs) has the conditions for the import, the review, and what the instance does and does not show.
