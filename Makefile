# Thin wrapper around scripts/sel4.sh. Each target runs inside the seL4 build
# container unless SEL4_NATIVE=1 is set. Example: make check TUT=capabilities

TUT ?= capabilities
SEL4 := scripts/sel4.sh

.PHONY: help shell fetch init solution build simulate check check-start check-solution test-solution sandbox-build sandbox-simulate sandbox-check sandbox-scenarios sandbox-probes container-probes sandbox-agent sandbox-bench sandbox-capabilities board-card test lint-c scenarios evaluate progress audit-proofs check-proofs crosscheck-proofs check-skeleton check-afp check-refinement check-calls check-integrity check-joined check-unifier check-planted check-planted-c check-planted-calls statements agents docs docs-serve clean check-citations references

help:
	@$(SEL4) help
	@echo
	@echo "Make targets: shell fetch init solution build simulate check check-start check-solution test-solution sandbox-build sandbox-simulate sandbox-check sandbox-scenarios sandbox-probes container-probes sandbox-agent sandbox-bench sandbox-capabilities board-card test lint-c scenarios evaluate progress audit-proofs check-proofs crosscheck-proofs check-skeleton check-afp check-refinement check-calls check-integrity check-joined check-unifier check-planted check-planted-c check-planted-calls statements agents docs docs-serve clean references check-citations"
	@echo "Pick a tutorial with TUT=<name> (default: $(TUT))"

shell:
	@$(SEL4) shell

fetch:
	@$(SEL4) fetch

init:
	@$(SEL4) init $(TUT)

solution:
	@$(SEL4) init $(TUT) --solution

build:
	@$(SEL4) build $(TUT)

simulate:
	@$(SEL4) simulate $(TUT)

check:
	@$(SEL4) check $(TUT)

check-start:
	@$(SEL4) check $(TUT) --start

check-solution:
	@$(SEL4) check $(TUT) --solution

test-solution:
	@$(SEL4) test-solution $(TUT)

# The sandbox image (sandbox/system): monitor, stub supervisor and stub agent.
sandbox-build:
	@$(SEL4) sandbox-build

sandbox-simulate:
	@$(SEL4) sandbox-simulate

sandbox-check:
	@$(SEL4) sandbox-check

# Agent-escape scenarios on the seL4 monitor in QEMU, compared with the recorded
# results. To record them again: make sandbox-scenarios ARGS="--record evaluation/results/sel4-qemu.json"
sandbox-scenarios:
	@$(SEL4) sandbox-scenarios $(ARGS)

# What each sandbox exposes to an agent (evaluation/baselines/README.md): the seL4
# image in QEMU, and containers on this machine's Docker.
sandbox-probes:
	@$(SEL4) sandbox-probes $(ARGS)

container-probes:
	@python3 evaluation/boundary_probes.py container gvisor $(ARGS)

# A language model drives the agent on seL4 (evaluation/README.md). A real one:
# make sandbox-agent ARGS="--model <name on OpenRouter> --runs 5"
sandbox-agent:
	@$(SEL4) sandbox-agent $(ARGS)

# Build the benchmark images and try them in QEMU, whose timings mean nothing
# (benchmarks/sandbox/README.md). Needs SEL4_PLAT=bcm2711.
sandbox-bench:
	@$(SEL4) sandbox-bench $(ARGS)

# Every capability and shared page in the sandbox and agent images, from the kernel,
# compared with evaluation/results/capabilities/. Record again with ARGS=--record.
sandbox-capabilities:
	@$(SEL4) sandbox-capabilities $(ARGS)

# The files for the SD card of a Raspberry Pi 4 (docs/raspberry-pi.md). Needs
# SEL4_PLAT=bcm2711.
board-card:
	@$(SEL4) board-card

# Fast checks of the scripts, the reference model, the scenario suite and the
# progress report; needs neither Docker nor seL4 sources.
test:
	@scripts/test.sh

# Architecture, quality and format of the seL4 C code (sandbox/README.md). Needs GCC
# and pre-commit, which brings its own clang-format and clang-tidy.
lint-c:
	@python3 scripts/check_c.py --compile
	@pre-commit run --all-files clang-format
	@pre-commit run --all-files clang-tidy

# Agent-escape scenarios against the reference model (evaluation/).
scenarios:
	@python3 evaluation/run_scenarios.py

# Multi-backend safeguarding scorecard, coverage audit and policy gates.
evaluate:
	@python3 evaluation/evaluate.py --all-backends --check-gates --strict-expect

# Compare docs/related-work.md with publishers’ records (needs the network).
check-citations:
	@python3 scripts/citations.py --online

# Rebuild the reference list in docs/related-work.md from docs/references.bib.
references:
	@python3 scripts/citations.py --write

# Regenerate docs/project/progress.md from project/plan.toml.
progress:
	@python3 scripts/progress.py

# Static audit of Isabelle/HOL theories, theorem status, AI provenance and proof style.
audit-proofs:
	@python3 proofs/audit.py
	@python3 proofs/lint.py

# Machine-check the Agentic_seL4 Isabelle/HOL session (Docker or ISABELLE_NATIVE=1).
check-proofs:
	@scripts/isabelle.sh build

# Compare the Isabelle monitor semantics with the reference model (Docker or ISABELLE_NATIVE=1).
crosscheck-proofs:
	@scripts/isabelle.sh crosscheck

# Check the proof skeleton, where sorry is allowed (proofs/theories/skeleton/README.md).
check-skeleton:
	@scripts/isabelle.sh skeleton

# Check THM-09 and THM-08's run bound against the definition in the AFP (proofs/afp/README.md).
check-afp:
	@scripts/isabelle.sh afp

# Check the C refinement proofs, which need AutoCorres2 (proofs/refinement/README.md).
check-refinement:
	@scripts/isabelle.sh refinement

# Check the proofs in an Isabelle with soundness fixes, whose kernel checks its unifier's results (proofs/unifier/Dockerfile).
check-unifier:
	@scripts/isabelle.sh typed-unifier build afp refinement calls joined

# Check which kernel calls the monitor's C code makes (proofs/calls/README.md).
check-calls:
	@scripts/isabelle.sh calls

# Check what seL4's integrity theorem says of the sandbox (proofs/integrity/README.md).
# The first run checks l4v's own proofs too, which takes up to an hour.
check-integrity:
	@scripts/isabelle.sh integrity

# Check that the C proofs and the proofs about seL4 fit together (proofs/joined/README.md).
# Runs check-integrity first.
check-joined:
	@scripts/isabelle.sh joined

# Plant deliberate errors in the model and theories, and check each is caught.
check-planted:
	@python3 proofs/planted.py model
	@python3 proofs/planted.py audit
	@scripts/isabelle.sh planted

# The same for the monitor's C code and the proofs about it. Slow, so set ISABELLE_CACHE_DIR.
check-planted-c:
	@scripts/isabelle.sh planted-c

# The same for the C code that makes the kernel calls.
check-planted-calls:
	@scripts/isabelle.sh planted-calls

# Rewrite proofs/statements/ after a theorem or definition changes on purpose.
statements:
	@python3 proofs/statements.py

# What the agents working on this project are doing (agentlog/README.md).
agents:
	@python3 -m agentlog status

# Build the GitHub Pages documentation site strictly (needs docs-site/requirements.txt).
docs:
	@python3 scripts/build_docs.py build --strict

# Serve the documentation site locally with live reload.
docs-serve:
	@python3 scripts/build_docs.py serve

clean:
	@$(SEL4) clean
