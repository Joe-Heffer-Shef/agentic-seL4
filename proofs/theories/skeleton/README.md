# Proof skeleton

Planned theorems, stated in Isabelle, with `sorry` where a proof is still missing. There are none at present.

```sh
make check-skeleton    # Isabelle checks the statements and the proofs that connect them
```

Nothing here counts as proved. `sorry` tells Isabelle to accept a statement without a proof, so a false one would make everything above it worthless. The session is therefore separate from `Agentic_seL4`, which never contains `sorry`, and `make audit-proofs` rejects a theorem marked `proved` while it is still in this directory.

## What was here

Nothing is left to prove here at present, so the session is empty. It is kept for the next theorem that is stated before it is proved.

`THM-01` to `THM-07` started here and are now proved in [`Agentic_Preservation.thy`](../Agentic_Preservation.thy), `THM-08` in [`Agentic_Declassification.thy`](../Agentic_Declassification.thy), and `THM-09`, `THM-10`, `THM-13` and `THM-14` in [`Agentic_Confidentiality.thy`](../Agentic_Confidentiality.thy). `THM-10` was one theorem with three parts here, and is now three theorems.

`THM-11` was the last. [`Agentic_Refinement.thy`](../Agentic_Refinement.thy) says what an implementation has to show and what follows from it, and [`proofs/refinement/`](../../refinement/README.md#the-main-theorem) proves that the C monitor shows it. It stays `planned` until the audit reads the proofs there.

## Filling in a blank

1. Pick a lemma marked `sorry`. The lemmas do not depend on each other.
2. Prove it as stated. If it turns out to be false, stop and report it, because the statement or the model needs a decision.
3. Run `make check-skeleton`, then `make progress`.
4. When a file has no `sorry`, and neither does any file it imports, move it to `proofs/theories/`, add it to that `ROOT`, and mark its theorems `proved` with their provenance records.
