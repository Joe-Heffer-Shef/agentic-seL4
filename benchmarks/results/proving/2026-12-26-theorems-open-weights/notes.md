# The project's theorems with open-weight models, 26 December 2026

The suite is [`theorem_suite.toml`](../../../proving/theorem_suite.toml): the 13 theorems that `project/plan.toml` marks as proved. Each theory is cut just before its theorem, so the lemmas that people and models wrote on the way to it are still there. This tests whether the tooling can finish each proof from those lemmas, not whether it could have found them.

The set-up below was written before the model runs started.

## Set-up

| Item | Value |
| --- | --- |
| Commit | `0bbc144ac5e3d6d1837499a222518b897ebbf1a7`, no uncommitted changes |
| Models | `openai/gpt-oss-120b` at `b5c939de8f754692c1647ca79fbf85e8c1e70f8a` and `Qwen/Qwen3.8-27B` at `1d4bf0f2ff6012fd82039f2fa52739d0dd7c60c0`, open weights, served by vLLM with no web access or tools |
| Training cut-off | gpt-oss-120b: June 2024 ([OpenAI](https://developers.openai.com/api/docs/models/gpt-oss-120b)). Qwen3.8-27B: no cut-off found, so the date of its weights, 13 August 2026, is used as the latest possible |
| Request settings | At most 32,000 tokens per reply, no `temperature` or `seed`; reasoning effort high for gpt-oss-120b and medium for Qwen3.8-27B |
| Prices | 0, because the models run on the University's own cluster |
| Isabelle | Isabelle2025-2, four servers in the job |
| Hardware | Stanage, one GPU, 8 CPUs and 82 GB of memory for each model |

## Commands

`hpc/stanage/submit.sh` with `prover_eval_gpu.sbatch` and `NUM_WORKERS=4`, `VLLM_MAX_MODEL_LEN=65536`. `EVAL_ARGS` for both models:

```text
--parallel-obligations 12 --llm-no-sampling --llm-max-tokens 32000 --llm-timeout 3000 --check-timeout 120 --obligation-timeout 3600
```

The baseline without a model used `prover_eval_cpu.sbatch` at the same commit with `--no-model --parallel-obligations 4 --check-timeout 600 --tool-timeout 30`. It tries six Isabelle tactics, then six proofs built from Sledgehammer's suggestions.

## Result

Every obligation finished in every configuration.

| Configuration | No model | gpt-oss-120b | Qwen3.8-27B |
| --- | --- | --- | --- |
| Isabelle automation, 12 attempts | 5 of 13 | | |
| `single_no_rag` | | 2 of 13 | 2 of 13 |
| `parallel_4_no_rag` | | 4 of 13 | 2 of 13 |
| `sketcher_parallel_4_rag` | | 7 of 13 | 9 of 13 |

| Theorem | No model | gpt-oss-120b, full tooling | Qwen3.8-27B, full tooling |
| --- | --- | --- | --- |
| THM-02, 03, 04, 05, 14 | Yes | Yes | Yes |
| THM-06 | | | Yes |
| THM-07 | | Yes | |
| THM-08 | | | Yes |
| THM-10 | | Yes | Yes |
| THM-13 | | | Yes |
| THM-01, 09, 12 | | | |

Together the two models finished 10 of the 13. Nothing finished THM-01, THM-09 or THM-12.

## What this does and does not show

* **Only the last step was tested.** The proofs that the models found mainly combine the lemmas that come before the theorem, and those lemmas were already written.
* **The models cannot have memorised the proofs.** Both sets of weights are older than this project's theories, which date from December 2026.
* **`AI1` is unchanged.** It counts theorems whose recorded proof was found without human help. The recorded proofs here were `ai-assisted`, and proving a theorem again from the same lemmas does not change how it was first proved.
* **Each configuration ran once,** so differences of one or two theorems between models may be chance.

## Failures

* 5 of 124 attempts by gpt-oss-120b and 10 of 116 by Qwen3.8-27B reached the 32,000 token limit without an answer. One more reply from Qwen3.8-27B was empty.
* The first run of the baseline also scored 5 of 13. It rejected suggestions that prove only the first of several goals, because nothing closed the others. That was fixed before the runs above, and the score did not change.
* A test on the dev suite came first (commit `fae0720`). In the order of the first table, gpt-oss-120b solved 1, 1 and 5 of 9, and Qwen3.8-27B solved 0, 4 and 7 of 9. The dev suite is not held out.
