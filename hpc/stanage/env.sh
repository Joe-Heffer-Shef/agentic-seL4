#!/usr/bin/env bash
# Shared configuration and helpers for University of Sheffield Stanage HPC workflows.
# Every variable can be overridden via the environment before sourcing or calling sbatch.

# Pinned container & source versions (kept in sync with proofs/docker/Dockerfile
# and docs/spec/proofs.md; verified by scripts/test.sh).
ISABELLE_IMAGE_URI="${ISABELLE_IMAGE_URI:-docker://makarius/isabelle:Isabelle2025-2}"
AFP_VERSION="${AFP_VERSION:-2026-02-06}"
L4V_COMMIT="${L4V_COMMIT:-3f1683ca0e020a137c9c9ab3873eaecb0f8fa75f}"
SEL4_COMMIT="${SEL4_COMMIT:-6afa59fbcddffdb7029ab5559c10a0cad5caaa74}"
VLLM_IMAGE_URI="${VLLM_IMAGE_URI:-docker://vllm/vllm-openai:v0.35.0}"

# Modules to try if system python3 is older than 3.11 (tomllib). A Python module built for
# another processor crashes with "Illegal instruction", so the next one is tried. Anaconda3 is
# built for every node, and is also what https://github.com/rcgsheffield/stanage-llm uses.
PYTHON_MODULES="${PYTHON_MODULE:-Python/3.13.5-GCCcore-14.3.0 Anaconda3/2025.06-1}"

# Stanage storage layout: keep large images, heaps, sources, models and logs on
# Lustre fastdata (/mnt/parscratch/users/$USER), NOT in the 50 GB $HOME quota.
STANAGE_USER="${STANAGE_USER:-${USER:-$(id -un)}}"
STANAGE_PARSCRATCH_USER="${STANAGE_PARSCRATCH_USER:-/mnt/parscratch/users/${STANAGE_USER}}"
STANAGE_FASTDATA="${STANAGE_FASTDATA:-${STANAGE_PARSCRATCH_USER}/agentic-sel4}"

STANAGE_IMAGES_DIR="${STANAGE_IMAGES_DIR:-${STANAGE_FASTDATA}/images}"
STANAGE_HEAPS_DIR="${STANAGE_HEAPS_DIR:-${STANAGE_FASTDATA}/heaps}"
STANAGE_SOURCES_DIR="${STANAGE_SOURCES_DIR:-${STANAGE_FASTDATA}/sources}"
STANAGE_MODELS_DIR="${STANAGE_MODELS_DIR:-${STANAGE_FASTDATA}/models}"
STANAGE_RESULTS_DIR="${STANAGE_RESULTS_DIR:-${STANAGE_FASTDATA}/results}"
STANAGE_LOGS_DIR="${STANAGE_LOGS_DIR:-${STANAGE_FASTDATA}/logs}"
STANAGE_APPTAINER_CACHE="${STANAGE_APPTAINER_CACHE:-${STANAGE_FASTDATA}/apptainer-cache}"

ISABELLE_SIF="${ISABELLE_SIF:-${STANAGE_IMAGES_DIR}/isabelle-2025-2.sif}"
# The tag is part of the name, so changing the pin fetches a new image.
VLLM_SIF="${VLLM_SIF:-${STANAGE_IMAGES_DIR}/vllm-openai-${VLLM_IMAGE_URI##*:}.sif}"
# Downloaded by scripts/fetch-proof-sources.sh, which uses the same layout as workspace/proof-sources.
PROOF_SOURCES_DIR="${PROOF_SOURCES_DIR:-${STANAGE_SOURCES_DIR}/proof-sources}"
HOLDOUT_L4V_DIR="${HOLDOUT_L4V_DIR:-${PROOF_SOURCES_DIR}/l4v-${L4V_COMMIT}}"

# Export so child tools read them when sourced.
export ISABELLE_IMAGE_URI AFP_VERSION L4V_COMMIT SEL4_COMMIT VLLM_IMAGE_URI
export PYTHON_MODULES STANAGE_USER STANAGE_PARSCRATCH_USER STANAGE_FASTDATA
export STANAGE_IMAGES_DIR STANAGE_HEAPS_DIR STANAGE_SOURCES_DIR
export STANAGE_MODELS_DIR STANAGE_RESULTS_DIR STANAGE_LOGS_DIR
export STANAGE_APPTAINER_CACHE ISABELLE_SIF VLLM_SIF PROOF_SOURCES_DIR HOLDOUT_L4V_DIR

stanage_die() {
    printf 'error: %s\n' "$*" >&2
    exit 1
}

stanage_check_dir_private() {
    local dir="$1"
    local perms
    if [ ! -d "$dir" ]; then
        return 0
    fi
    if ! perms="$(stat -c '%a' "$dir" 2>/dev/null)"; then
        return 0
    fi
    # Warn if group or other permission bits are non-zero.
    if [ "$((0${perms} & 0077))" -ne 0 ]; then
        if [ "${STANAGE_FIX_PERMS:-0}" = "1" ]; then
            chmod 700 "$dir"
            printf 'note: tightened permissions on %s from %s to 700\n' "$dir" "$perms" >&2
        else
            printf 'warning: %s has mode %s (group/other accessible on shared Lustre).\n' "$dir" "$perms" >&2
            printf '         Run: chmod 700 %q  (or set STANAGE_FIX_PERMS=1)\n' "$dir" >&2
        fi
    fi
}

stanage_ensure_fastdata() {
    if [ ! -d "$STANAGE_PARSCRATCH_USER" ]; then
        mkdir -p "$STANAGE_PARSCRATCH_USER"
        chmod 700 "$STANAGE_PARSCRATCH_USER"
    fi
    stanage_check_dir_private "$STANAGE_PARSCRATCH_USER"

    local d
    for d in \
        "$STANAGE_FASTDATA" \
        "$STANAGE_IMAGES_DIR" \
        "$STANAGE_HEAPS_DIR" \
        "$STANAGE_SOURCES_DIR" \
        "$STANAGE_MODELS_DIR" \
        "$STANAGE_RESULTS_DIR" \
        "$STANAGE_LOGS_DIR" \
        "$STANAGE_APPTAINER_CACHE"; do
        if [ ! -d "$d" ]; then
            mkdir -p "$d"
            chmod 700 "$d"
        fi
    done
    stanage_check_dir_private "$STANAGE_FASTDATA"
}

stanage_python_ok() {
    command -v python3 >/dev/null 2>&1 \
        && python3 -c 'import sys; raise SystemExit(0 if sys.version_info >= (3, 11) else 1)' 2>/dev/null
}

stanage_ensure_python() {
    local name
    if stanage_python_ok; then
        return 0
    fi
    if ! command -v module >/dev/null 2>&1 && [ -f /etc/profile.d/modules.sh ]; then
        # shellcheck disable=SC1091
        source /etc/profile.d/modules.sh
    fi
    for name in $PYTHON_MODULES; do
        module load "$name" 2>/dev/null || continue
        if stanage_python_ok; then
            return 0
        fi
        module unload "$name" 2>/dev/null || true
    done
    stanage_die "python3 >= 3.11 required (set PYTHON_MODULE to an available Python 3.11+ module on Stanage)"
}

# Run one Isabelle server until the job kills this process, starting it again when it exits.
# entrypoint.sh exits when stopping a session has broken its server, and leaves the restart to
# its caller. Set INFO_DIR, SCRATCH_DIR and SERVER_PASSWORD first.
stanage_isabelle_worker() {
    local index="$1" dir="$2" port="$3" log="$4" child=""
    local binds=(
        --bind "${REPO_ROOT}:/work:ro"
        --bind "${REPO_ROOT}/proofs/docker/entrypoint.sh:/usr/local/bin/entrypoint.sh:ro"
        --bind "${dir}/isabelle_home:/home/isabelle/.isabelle"
        --bind "${STANAGE_HEAPS_DIR}:/home/isabelle/.isabelle/heaps:ro"
        --bind "${SCRATCH_DIR}:/scratch:ro"
        --bind "${INFO_DIR}:/info"
        --bind "${dir}/tmp:/tmp"
    )
    if [ -d "$HOLDOUT_L4V_DIR" ]; then
        binds+=(--bind "${HOLDOUT_L4V_DIR}:/opt/agentic-sel4/l4v:ro")
    fi
    trap '[ -z "$child" ] || kill "$child" 2>/dev/null; exit 0' TERM INT
    while true; do
        apptainer exec \
            --containall \
            --cleanenv \
            --cwd /tmp \
            "${binds[@]}" \
            --env "ISABELLE_HOME_USER=/home/isabelle/.isabelle" \
            --env "ISABELLE_SERVER_NAME=worker-${index}" \
            --env "ISABELLE_LISTEN_HOST=127.0.0.1" \
            --env "ISABELLE_SERVER_PORT=${port}" \
            --env "ISABELLE_INTERNAL_PORT=$((port + 1))" \
            --env "ISABELLE_SERVER_PASSWORD=${SERVER_PASSWORD}" \
            --env "ISABELLE_INFO_FILE=/info/worker-${index}.json" \
            --env "L4V_ARCH=AARCH64" \
            "$ISABELLE_SIF" \
            env HOME=/home/isabelle /usr/local/bin/entrypoint.sh >> "$log" 2>&1 &
        child="$!"
        wait "$child" || true
        printf 'note: Isabelle worker %s exited, starting it again\n' "$index" >> "$log"
        sleep 2
    done
}

stanage_record_manifest() {
    local repo_root="$1"
    local out_dir="$2"
    mkdir -p "$out_dir"

    local apptainer_ver="unavailable"
    if command -v apptainer >/dev/null 2>&1; then
        apptainer_ver="$(apptainer --version 2>/dev/null || printf 'unknown')"
    fi

    local git_sha="unknown"
    local git_dirty="false"
    if command -v git >/dev/null 2>&1 && git -C "$repo_root" rev-parse HEAD >/dev/null 2>&1; then
        git_sha="$(git -C "$repo_root" rev-parse HEAD)"
        if [ -n "$(git -C "$repo_root" status --porcelain 2>/dev/null)" ]; then
            git_dirty="true"
        fi
    fi

    python3 - \
        "$out_dir/run_manifest.json" \
        "$git_sha" \
        "$git_dirty" \
        "$apptainer_ver" \
        "$ISABELLE_SIF" \
        "$ISABELLE_IMAGE_URI" \
        "$AFP_VERSION" \
        "$L4V_COMMIT" \
        "$SEL4_COMMIT" \
        "$VLLM_IMAGE_URI" <<'PY'
import hashlib
import json
import os
import socket
import sys
from datetime import datetime, timezone
from pathlib import Path

(
    out_path,
    git_sha,
    git_dirty,
    apptainer_ver,
    isabelle_sif,
    isabelle_image_uri,
    afp_version,
    l4v_commit,
    sel4_commit,
    vllm_image_uri,
) = sys.argv[1:]

sif_sha256 = None
if os.environ.get("STANAGE_SKIP_SIF_HASH", "") != "1" and Path(isabelle_sif).is_file():
    h = hashlib.sha256()
    with open(isabelle_sif, "rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    sif_sha256 = h.hexdigest()

slurm_keys = (
    "SLURM_JOB_ID",
    "SLURM_ARRAY_JOB_ID",
    "SLURM_ARRAY_TASK_ID",
    "SLURM_JOB_NAME",
    "SLURM_JOB_NODELIST",
    "SLURM_JOB_PARTITION",
    "SLURM_JOB_QOS",
    "SLURM_CPUS_PER_TASK",
    "SLURM_MEM_PER_NODE",
    "CUDA_VISIBLE_DEVICES",
)

manifest = {
    "timestamp_utc": datetime.now(timezone.utc).isoformat(),
    "hostname": socket.gethostname(),
    "git_commit": git_sha,
    "git_dirty": git_dirty == "true",
    "apptainer_version": apptainer_ver,
    "pins": {
        "isabelle_image_uri": isabelle_image_uri,
        "afp_version": afp_version,
        "l4v_commit": l4v_commit,
        "sel4_commit": sel4_commit,
        "vllm_image_uri": vllm_image_uri,
    },
    "isabelle_sif": {
        "path": isabelle_sif,
        "sha256": sif_sha256,
    },
    "slurm": {k: os.environ.get(k) for k in slurm_keys if os.environ.get(k) is not None},
}

Path(out_path).write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
PY
}
