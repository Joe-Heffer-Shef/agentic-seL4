#!/bin/bash
#SBATCH --job-name=agentic-prover-gpu
#SBATCH --partition=gpu
#SBATCH --qos=gpu
#SBATCH --gres=gpu:a100:1
#SBATCH --nodes=1
#SBATCH --ntasks=1
#SBATCH --cpus-per-task=8
#SBATCH --mem=82G
#SBATCH --time=06:00:00
#SBATCH --output=slurm-%x-%j.out
#
# Fully offline Stanage GPU job: serves a pre-downloaded open-weights model via
# vLLM inside Apptainer alongside an isolated pool of Isabelle server workers.
#
# Default matches Stanage per-GPU guidance for 1x A100 (80 GB) to avoid stranding.
# Override at submit time for other GPU types:
#   H100 (80 GB, AMD Zen 3):
#     sbatch --gres=gpu:h100:1 --cpus-per-task=12 --mem=82G hpc/stanage/prover_eval_gpu.sbatch
#   H100 NVL (94 GB, Intel Ice Lake):
#     sbatch --gres=gpu:h100nvl:1 --cpus-per-task=12 --mem=96G hpc/stanage/prover_eval_gpu.sbatch
#
# Required env var:
#   LLM_MODEL=<hf-repo-id pre-downloaded via 00_setup.sh --model <repo-id>>
# To serve a directory under STANAGE_MODELS_DIR instead, such as one pinned to a revision, also
# set MODEL_PATH=/models/<directory>. LLM_MODEL is then only the name recorded in the results.

set -euo pipefail
export SLURM_EXPORT_ENV=ALL

REPO_ROOT="${REPO_ROOT:-${SLURM_SUBMIT_DIR:-$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)}}"
# shellcheck source=hpc/stanage/env.sh
source "${REPO_ROOT}/hpc/stanage/env.sh"

stanage_ensure_fastdata
stanage_ensure_python

LLM_MODEL="${LLM_MODEL:-}"
[ -n "$LLM_MODEL" ] || stanage_die "LLM_MODEL must be set (pre-downloaded via hpc/stanage/00_setup.sh --model <id>)"

SUITE="${SUITE:-benchmarks/proving/dev_suite.toml}"
NUM_WORKERS="${NUM_WORKERS:-4}"
# Jobs that share a node share its loopback ports, so derive them from the job number.
PORT_SLOT="$(( ${SLURM_JOB_ID:-0} % 400 ))"
BASE_PORT="${BASE_PORT:-$((20000 + 50 * PORT_SLOT))}"
VLLM_PORT="${VLLM_PORT:-$((BASE_PORT + 49))}"
VLLM_MAX_MODEL_LEN="${VLLM_MAX_MODEL_LEN:-8192}"
VLLM_EXTRA_ARGS="${VLLM_EXTRA_ARGS:-}"
ISABELLE_SESSION="${ISABELLE_SESSION:-Agentic_seL4}"
# Where that session's ROOT is inside the container. For the held-out suite:
#   ISABELLE_SESSION=Lib ISABELLE_SESSION_DIR=/opt/agentic-sel4/l4v
ISABELLE_SESSION_DIR="${ISABELLE_SESSION_DIR:-/work/proofs/theories}"
# More options for `python3 -m proofs.prover eval`, separated by spaces.
EVAL_ARGS="${EVAL_ARGS:-}"
read -r -a eval_args <<< "$EVAL_ARGS"
WORKER_WAIT_S="${WORKER_WAIT_S:-180}"
VLLM_WAIT_S="${VLLM_WAIT_S:-600}"

command -v apptainer >/dev/null 2>&1 || stanage_die "apptainer not found on PATH"
[ -f "$ISABELLE_SIF" ] || stanage_die "Isabelle SIF not found at $ISABELLE_SIF (run hpc/stanage/00_setup.sh first)"
[ -f "$VLLM_SIF" ] || stanage_die "vLLM SIF not found at $VLLM_SIF (run hpc/stanage/00_setup.sh --with-vllm first)"

JOB_ID="${SLURM_JOB_ID:-local-$(date +%Y%m%dT%H%M%S)}"
OUT_DIR="${OUT_DIR:-${STANAGE_RESULTS_DIR}/prover-gpu-${JOB_ID}}"
mkdir -p "$OUT_DIR"

BASE_TMP="${TMPDIR:-${STANAGE_FASTDATA}/tmp}"
mkdir -p "$BASE_TMP"
chmod 700 "$BASE_TMP"
JOB_TMP="$(mktemp -d "${BASE_TMP}/agentic-prover-gpu-${JOB_ID}-XXXXXX")"

PIDS=()
cleanup() {
    local pid
    for pid in "${PIDS[@]:-}"; do
        if [ -n "$pid" ] && kill -0 "$pid" 2>/dev/null; then
            kill "$pid" 2>/dev/null || true
            wait "$pid" 2>/dev/null || true
        fi
    done
    if [ -n "$JOB_TMP" ] && [ -d "$JOB_TMP" ]; then
        # A container that is still stopping can hold files open. Slurm clears this directory anyway,
        # so that must not turn a finished run into a failed job.
        rm -rf "$JOB_TMP" 2>/dev/null || printf 'warning: could not remove all of %s\n' "$JOB_TMP" >&2
    fi
}
trap cleanup EXIT

# 1. Start offline vLLM OpenAI-compatible server on loopback.
mkdir -p "${JOB_TMP}/vllm_tmp" "${JOB_TMP}/vllm_cache"
VLLM_ARGS=(
    --model "${MODEL_PATH:-$LLM_MODEL}"
    --served-model-name "$LLM_MODEL"
    --host 127.0.0.1
    --port "$VLLM_PORT"
    --max-model-len "$VLLM_MAX_MODEL_LEN"
)
if [ -n "$VLLM_EXTRA_ARGS" ]; then
    read -r -a extra_tokens <<< "$VLLM_EXTRA_ARGS"
    VLLM_ARGS+=("${extra_tokens[@]}")
fi

# Other users of the node can reach its loopback ports, so the server asks for a key. It is
# passed in the environment, because they can also read command lines.
LLM_API_KEY="$(python3 -c 'import secrets; print(secrets.token_urlsafe(32))')"
export LLM_API_KEY
# A directory of Python packages that replace those in the image, such as the torchcodec that
# stanage-llm installs for the CUDA 12.9 builds of vLLM.
VLLM_OVERLAY_DIR="${VLLM_OVERLAY_DIR:-}"
OVERLAY_ARGS=()
if [ -n "$VLLM_OVERLAY_DIR" ]; then
    OVERLAY_ARGS=(--bind "${VLLM_OVERLAY_DIR}:/overlay:ro" --env "PYTHONPATH=/overlay")
fi

printf 'step starting offline vLLM server for %s on 127.0.0.1:%s\n' "$LLM_MODEL" "$VLLM_PORT"
APPTAINERENV_VLLM_API_KEY="$LLM_API_KEY" apptainer exec \
    --nv \
    "${OVERLAY_ARGS[@]}" \
    --containall \
    --cleanenv \
    --cwd /tmp \
    --bind "${STANAGE_MODELS_DIR}:/models:ro" \
    --bind "${JOB_TMP}/vllm_cache:/cache" \
    --bind "${JOB_TMP}/vllm_tmp:/tmp" \
    --env "HF_HOME=/models" \
    --env "HF_HUB_OFFLINE=1" \
    --env "TRANSFORMERS_OFFLINE=1" \
    --env "XDG_CACHE_HOME=/cache" \
    --env "TRITON_CACHE_DIR=/cache/triton" \
    --env "TIKTOKEN_ENCODINGS_BASE=/models/tiktoken" \
    "$VLLM_SIF" \
    vllm serve "${VLLM_ARGS[@]}" > "${OUT_DIR}/vllm.log" 2>&1 &
VLLM_PID="$!"
PIDS+=("$VLLM_PID")

# 2. Start NUM_WORKERS isolated Isabelle server workers on loopback.
INFO_DIR="${JOB_TMP}/info"
SCRATCH_DIR="${JOB_TMP}/scratch"
mkdir -p "$INFO_DIR" "$SCRATCH_DIR"
chmod 755 "$SCRATCH_DIR"
SERVER_PASSWORD="$(python3 -c 'import secrets; print(secrets.token_hex(24))')"

for ((i = 0; i < NUM_WORKERS; i++)); do
    worker_dir="${JOB_TMP}/worker-${i}"
    mkdir -p "${worker_dir}/isabelle_home/heaps" "${worker_dir}/tmp"
    stanage_isabelle_worker "$i" "$worker_dir" "$((BASE_PORT + 2 * i))" "${OUT_DIR}/worker-${i}.log" &
    PIDS+=("$!")
done

# 3. Wait for Isabelle workers.
printf 'step waiting for %s Isabelle server worker(s)\n' "$NUM_WORKERS"
isa_deadline="$(( $(date +%s) + WORKER_WAIT_S ))"
while true; do
    ready=0
    for ((i = 0; i < NUM_WORKERS; i++)); do
        if [ -s "${INFO_DIR}/worker-${i}.json" ]; then
            ready="$((ready + 1))"
        fi
    done
    if [ "$ready" -eq "$NUM_WORKERS" ]; then
        break
    fi
    if [ "$(date +%s)" -ge "$isa_deadline" ]; then
        stanage_die "timed out waiting for Isabelle workers (${ready}/${NUM_WORKERS} ready); inspect ${OUT_DIR}/worker-*.log"
    fi
    sleep 1
done
printf 'ok   all %s Isabelle worker(s) ready\n' "$NUM_WORKERS"

# 4. Wait for vLLM readiness.
printf 'step waiting for vLLM health endpoint\n'
vllm_deadline="$(( $(date +%s) + VLLM_WAIT_S ))"
until python3 -c 'import sys, urllib.request; urllib.request.urlopen(sys.argv[1], timeout=2)' \
    "http://127.0.0.1:${VLLM_PORT}/health" >/dev/null 2>&1; do
    if ! kill -0 "$VLLM_PID" 2>/dev/null; then
        stanage_die "vLLM exited before becoming ready; inspect ${OUT_DIR}/vllm.log"
    fi
    if [ "$(date +%s)" -ge "$vllm_deadline" ]; then
        stanage_die "timed out waiting for vLLM on port ${VLLM_PORT}; inspect ${OUT_DIR}/vllm.log"
    fi
    sleep 2
done
printf 'ok   vLLM ready on 127.0.0.1:%s\n' "$VLLM_PORT"

# 5. Run prover evaluation completely offline against loopback vLLM + Isabelle pool.
(
    cd "$REPO_ROOT"
    python3 -m proofs.prover eval \
        --suite "$SUITE" \
        --isabelle-info-dir "$INFO_DIR" \
        --isabelle-session "$ISABELLE_SESSION" \
        --isabelle-session-dir "$ISABELLE_SESSION_DIR" \
        --scratch-dir "$SCRATCH_DIR" \
        --container-scratch-dir /scratch \
        --llm-base-url "http://127.0.0.1:${VLLM_PORT}/v1" \
        --llm-model "$LLM_MODEL" \
        --llm-api-key-env LLM_API_KEY \
        --output "$OUT_DIR" \
        "${eval_args[@]}"
)

stanage_record_manifest "$REPO_ROOT" "$OUT_DIR"
printf 'ok   offline GPU results and run_manifest.json written to %s\n' "$OUT_DIR"
