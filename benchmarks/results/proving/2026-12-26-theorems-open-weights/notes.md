# The project's theorems with open-weight models, 26 December 2026

The suite is [`theorem_suite.toml`](../../../proving/theorem_suite.toml): the 13 theorems that `project/plan.toml` marks as proved. Each theory is cut just before its theorem, so the lemmas that people and models wrote on the way to it are still there. This tests whether the tooling can finish each proof from those lemmas, not whether it could have found them.

The set-up below was written before the model runs started.

## Set-up

| Item | Value |
| --- | --- |
| Commit | The commit that added this file; `run_manifest.json` has its hash |
| Models | `openai/gpt-oss-120b` at `b5c939de8f754692c1647ca79fbf85e8c1e70f8a` and `Qwen/Qwen3.8-27B` at `1d4bf0f2ff6012fd82039f2fa52739d0dd7c60c0`, open weights, served by vLLM with no web access or tools |
| Training cut-off | gpt-oss-120b: June 2024 ([OpenAI](https://developers.openai.com/api/docs/models/gpt-oss-120b)). Qwen3.8-27B: no cut-off found, so the date of its weights, 13 August 2026, is used as the latest possible |
| Request settings | At most 32,000 tokens per reply, no `temperature` or `seed`; reasoning effort high for gpt-oss-120b and medium for Qwen3.8-27B |
| Prices | 0, because the models run on the University's own cluster |
| Isabelle | Isabelle2025-2, four servers in the job |
| Hardware | Stanage, one GPU, 8 CPUs and 82 GB of memory for each model |

## Commands

`hpc/stanage/submit.sh` with `prover_eval_gpu.sbatch` and `NUM_WORKERS=4`, `VLLM_MAX_MODEL_LEN=65536`. `EVAL_ARGS` for both models:

```
--parallel-obligations 12 --llm-no-sampling --llm-max-tokens 32000 --llm-timeout 3000 --check-timeout 120 --obligation-timeout 3600
```
