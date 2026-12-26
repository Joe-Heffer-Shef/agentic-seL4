#!/usr/bin/env bash
#
# Submit a job script of this directory with the variables that it reads.
#
# Usage: [NAME=value ...] hpc/stanage/submit.sh [sbatch options] <script.sbatch>
#
# Stanage sets SBATCH_EXPORT so that a job gets only HOME, PATH and TERM. Do not use
# --export=ALL instead: it also passes the login node's module paths, whose programs
# are built for Intel processors and crash on the AMD nodes (A100, H100 and most CPU nodes).

set -euo pipefail

REPO_ROOT="${REPO_ROOT:-$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)}"
export REPO_ROOT

names="HOME,TERM,PATH=/usr/local/bin:/usr/bin"
for name in REPO_ROOT OUT_DIR SUITE NUM_WORKERS BASE_PORT WORKER_WAIT_S EVAL_ARGS \
    ISABELLE_SESSION ISABELLE_SESSION_DIR BUILD_AFP BUILD_LIB BUILD_MOCK PROVER_MOCK \
    LLM_MODEL LLM_BASE_URL LLM_API_KEY_ENV LLM_INPUT_COST LLM_OUTPUT_COST "${LLM_API_KEY_ENV:-OPENAI_API_KEY}" \
    MODEL_PATH VLLM_SIF VLLM_PORT VLLM_WAIT_S VLLM_MAX_MODEL_LEN VLLM_EXTRA_ARGS \
    PYTHON_MODULE STANAGE_FASTDATA STANAGE_FIX_PERMS; do
    if [ -n "${!name:-}" ]; then
        export "${name?}"
        names+=",$name"
    fi
done
exec sbatch --export="$names" "$@"
