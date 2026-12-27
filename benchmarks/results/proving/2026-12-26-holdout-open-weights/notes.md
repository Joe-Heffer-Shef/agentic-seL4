# Held-out benchmark with open-weight models, 26 December 2026

The suite is [`holdout_suite.toml`](../../../proving/holdout_suite.toml), run under its [protocol](../../../../docs/proposals/holdout-protocol.md#rules-for-a-run). It does not cover the kernel proofs.

The set-up below was written before the model runs started. The main result is configuration `main_4_rag`, as [chosen beforehand](https://github.com/Joe-Heffer/agentic-seL4/issues/34#issuecomment-8101625998); `main_sketch_4_rag` is secondary.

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

All 24 lemmas were published on or after 30 August 2026, which is after both dates.

## Commands

`hpc/stanage/submit.sh` with `prover_eval_gpu.sbatch` and `NUM_WORKERS=4`, `VLLM_MAX_MODEL_LEN=65536`. `EVAL_ARGS` for both models:

```text
--parallel-obligations 12 --llm-no-sampling --llm-max-tokens 32000 --llm-timeout 3000 --check-timeout 120 --obligation-timeout 3600 --ablation factors --configs main_4_rag,main_sketch_4_rag --no-feedback --model-cutoff <2024-06-30 or 2026-08-13>
```

The baseline without a model ran at commit `d293c78`, before the model runs, with `--no-model --parallel-obligations 4 --check-timeout 600 --tool-timeout 30`. The checkout was updated while it ran, so its `summary.json` names `fae0720`. A fault in how it used some Sledgehammer suggestions was fixed later. No attempt here received such a suggestion, so it was not run again.

## Contamination checks

[`checks.txt`](checks.txt) is the output on the commit used, against l4v at `9b7b14847dbf` and the AFP of 6 February 2026: no held-out lemma was found.

## Result

All 24 lemmas are after the cut-off of both models. They were tried as published and with their identifiers renamed. The models had no feedback between attempts.

| Model and configuration | Form | Solved | pass@1 | pass@4 |
| --- | --- | --- | --- | --- |
| **gpt-oss-120b, `main_4_rag`** | original | 4 of 24 | 0.083 | 0.167 |
| | renamed | 4 of 24 | 0.042 | 0.167 |
| **Qwen3.8-27B, `main_4_rag`** | original | 5 of 24 | 0.146 | 0.208 |
| | renamed | 5 of 24 | 0.104 | 0.208 |
| gpt-oss-120b, `main_sketch_4_rag` | original | 6 of 24 | 0.133 | 0.233 |
| | renamed | 4 of 24 | 0.067 | 0.142 |
| Qwen3.8-27B, `main_sketch_4_rag` | original | 6 of 24 | 0.175 | 0.250 |
| | renamed | 3 of 24 | 0.058 | 0.108 |
| No model | original | 3 of 24 | | |
| | renamed | 4 of 24 | | |

The baseline had 12 attempts at each obligation and feedback from Sledgehammer, so its pass rates are left out: its attempts are not independent.

## What this does and does not show

* **The models did little better than Isabelle's own automation** in the main configuration: 4 or 5 lemmas against 3 or 4. With 24 lemmas and one run, that difference may be chance. The attempt limits also differ.
* **They solved different lemmas.** In `main_4_rag`, gpt-oss-120b solved 5 obligations that the baseline did not, and Qwen3.8-27B solved 6. Neither solved `HO-01`, which the baseline did.
* **This does not cover the kernel proofs.** The lemmas are from l4v's libraries and the AFP.
* **Neither model can have seen the published proofs**, given the dates above. For Qwen3.8-27B this rests on the date of its weights.

## Lost attempts

Attempts with no answer count as failures, so the models might do better with higher limits.

| Model | Configuration | Attempts | Token limit reached | No reply in 3,000 seconds | Empty reply |
| --- | --- | --- | --- | --- | --- |
| gpt-oss-120b | `main_4_rag` | 192 | 44 | 0 | 0 |
| gpt-oss-120b | `main_sketch_4_rag` | 228 | 40 | 0 | 0 |
| Qwen3.8-27B | `main_4_rag` | 192 | 22 | 27 | 2 |
| Qwen3.8-27B | `main_sketch_4_rag` | 224 | 41 | 20 | 8 |

The limits were set before the run, and the runs were not repeated. One GPU served up to 48 requests at once, which probably explains the replies that took too long.

Slurm lists both model jobs as failed. The evaluation had finished and written its results, and then deleting a temporary directory failed. The job scripts now tolerate that.

## Where the attempts are

They contain the held-out statements, so they are not in this repository. They are in the project's `results/` directory on Stanage, under `prover-cpu-12769039`, `prover-gpu-12770853` and `prover-gpu-12770854`. That storage is not backed up.
