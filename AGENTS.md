# AGENTS.md

Instructions for AI coding agents working in `agentic-seL4`, a project on safeguarded AI agents on the seL4 microkernel. [`README.md`](README.md) describes the project and its layout.

## Where to look

Read the linked instructions before working in an area.

| Area | Instructions |
| --- | --- |
| Capability monitor, reference model and seL4 code (`sandbox/`) | [`sandbox/AGENTS.md`](sandbox/AGENTS.md) |
| Isabelle/HOL proofs and prover (`proofs/`) | [`proofs/AGENTS.md`](proofs/AGENTS.md) |
| Agent-escape scenarios (`evaluation/`) | [`evaluation/README.md`](evaluation/README.md) |
| seL4 tutorials, Docker and QEMU, including cloud sessions | [`docs/running-sel4.md`](docs/running-sel4.md) |
| Literature searches and paper notes (`docs/literature/`) | [`docs/literature/README.md`](docs/literature/README.md) |

Step-by-step skills for common tasks are in [`.claude/skills/`](.claude/skills/).

## Planning

Plans live in this repository’s [issues](https://github.com/Joe-Heffer-Shef/agentic-seL4/issues). Do not add roadmaps, task lists or milestones to this repository.

* Order of work is recorded with “blocked by” links between issues, and larger pieces of work with sub-issues.
* Some issues list decisions that a person must settle. Do not guess the answer.
* `#12` means an issue or pull request in this repository. Write one in the earlier repository in full, as `Joe-Heffer/agentic-seL4#12`. Pages in `docs/proposals/` say where they differ.
* `project/plan.toml` holds what the checks measure: objectives, criteria, metrics, and the status of operations, tools and theorems.

## Working here

* Before starting on an issue, check that no open pull request or branch already covers it. Then comment on the issue to say that you have started, and name your branch.
* Outside Claude Code cloud sessions and the devcontainer, run `scripts/setup-env.sh` once per checkout.
* Do not skip the Git hooks with `git commit --no-verify`.
* Keep the specifications in `docs/spec/` up to date with the code.
* Record your work with `python3 -m agentlog` ([`agentlog/README.md`](agentlog/README.md)): `start` a task, `note` each milestone (`--needs-human` if blocked on a person) and `finish` it. Do not put secrets in these messages.

## Commit and PR attribution

Always use the GitHub PR template.

When commits or pull requests are assisted by Gemini Neon in Google Antigravity:

* Add a `Co-Authored-By` trailer at the end of the commit message: `Co-Authored-By: Gemini Neon <noreply@google.com>` (optionally noting the thinking level, e.g. `Gemini Neon (High)`).
* Include a footer line in the PR description: `*Assisted by Google Antigravity (Gemini Neon).*`

## Before finishing a task

* Merge `main` into your branch before the final checks, not after them, so that they run once.
* Run `make test`.
* Leave the full `make check-planted` to CI. While working, build only the shard that holds the entries you changed (`scripts/isabelle.sh planted I/N`).
* If `project/plan.toml`, `sandbox/model/`, `evaluation/scenarios/` or `proofs/` changed, run `make progress` and commit what it writes: `docs/project/progress.md`, `docs/project/badges/` and the figures at the top of `README.md`. Never edit these by hand.
* Tick the tasks you finished in the GitHub issue.

## Merging

`ci-ok` is the check that covers all of CI ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)). Never merge before it passes.

If you are asked to merge a pull request, turn on GitHub’s auto-merge (squash). Do not wait in a loop, or schedule yourself a reminder to merge, since a reminder is lost when the session is archived. If GitHub refuses auto-merge, say so.
