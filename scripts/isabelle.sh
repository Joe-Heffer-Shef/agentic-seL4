#!/usr/bin/env bash
#
# Build and check the Agentic_seL4 Isabelle/HOL session with quick_and_dirty=false.
# The skeleton command checks proofs/theories/skeleton, where sorry is allowed.
# Uses makarius/isabelle:Isabelle2025-2 in Docker unless ISABELLE_NATIVE=1 is set.

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
ISABELLE_IMAGE="${ISABELLE_IMAGE:-makarius/isabelle:Isabelle2025-2}"
ISABELLE_SESSION="${ISABELLE_SESSION:-Agentic_seL4}"
ISABELLE_CACHE_DIR="${ISABELLE_CACHE_DIR:-}"
# l4v takes too long to check without a cache, so the integrity command always has one.
INTEGRITY_CACHE_DIR="$ROOT/workspace/.isabelle-integrity"

die() {
    printf 'error: %s\n' "$*" >&2
    exit 1
}

usage() {
    cat <<EOF
Usage: scripts/isabelle.sh <command>

Commands:
  build       Build and check the ${ISABELLE_SESSION} Isabelle/HOL session (quick_and_dirty=false)
  skeleton    Check the proof skeleton (${ISABELLE_SESSION}_Skeleton), where sorry is allowed
  afp         Check THM-09 and the run bound of THM-08 against the AFP's definition (proofs/afp)
  refinement  Check the C refinement proofs in proofs/refinement. The first run also
              builds AutoCorres2; set ISABELLE_CACHE_DIR to keep it
  calls       Check which kernel calls the monitor's C code makes (proofs/calls). Builds on
              AutoCorres2 too, with the same cache
  integrity   Check proofs/integrity against seL4's own proofs (l4v). The first run also
              checks l4v's invariants and access control, which takes up to an hour
              and 16 GB of memory. Its results are always kept
  joined      Check proofs/joined, which has the C proofs and those about seL4 in one session.
              Runs integrity first, in the same cache
  typed-unifier [build|afp|refinement|calls|integrity|joined ...]
              Check the proofs again in an Isabelle whose kernel has later soundness fixes
              and checks the types of its unifier's results (proofs/unifier). Default:
              build and afp. Needs Docker
  crosscheck  Compare the semantics with the reference model, on scenarios and planted errors
  planted [I/N]
              Plant each error in proofs/planted_errors.toml and check that a proof
              fails. With I/N, only the I-th of N parts of the errors.
  planted-c [I/N]
              The same for errors in the monitor's C code and the proofs about it
  planted-calls
              The same for errors in the C code that makes the kernel calls
  help        Show this help message

Environment:
  ISABELLE_IMAGE      Docker image (default: ${ISABELLE_IMAGE})
  ISABELLE_NATIVE     Set to 1 to run a locally installed \`isabelle\` binary
  ISABELLE_CACHE_DIR  Optional host directory mounted at /home/isabelle/.isabelle for heap caching
  ISABELLE_SESSION    Isabelle session name (default: ${ISABELLE_SESSION})
EOF
}

# Prints the dependencies that a check theory exports for each theorem, for
# proofs/statements.py to compare. Runs wherever the session was built.
# Arguments: isabelle binary, session, session directories.
# shellcheck disable=SC2016 # expanded by the inner shell
LIST_DEPENDENCIES='
set -euo pipefail
out="$(mktemp -d)"
trap "rm -rf \"$out\"" EXIT
isabelle="$1" session="$2"
shift 2
for dir in "$@"; do set -- "$@" -d "$dir"; shift; done
"$isabelle" export -n "$@" -o quick_and_dirty=false -O "$out" -x "*:statements/*" "$session" >/dev/null
find "$out" -type f -path "*/statements/*" | sort | while read -r file; do
    sed "s|^|statement-check: $(basename "$file") |" "$file"
done'

# Usage: run_build SESSION [isabelle build option ...]
# Options may refer to the repository as @ROOT@.
run_build() {
    local session="$1"
    shift

    local start_s end_s elapsed_s
    start_s="$(date +%s)"

    if [ "${ISABELLE_NATIVE:-0}" = "1" ]; then
        if ! command -v isabelle >/dev/null 2>&1; then
            die "isabelle binary not found on PATH (unset ISABELLE_NATIVE to use Docker)"
        fi
        isabelle build -v "${@//@ROOT@/$ROOT}" "$session"
        if [ -n "${AFTER_BUILD:-}" ]; then
            bash -c "$AFTER_BUILD" _ isabelle "$session" "$ROOT/proofs/theories"
        fi
    else
        if ! command -v docker >/dev/null 2>&1; then
            die "docker not found on PATH (install Docker or set ISABELLE_NATIVE=1)"
        fi
        local docker_args=(--rm --entrypoint /bin/bash -v "$ROOT:/work:ro")
        if [ -n "$ISABELLE_CACHE_DIR" ]; then
            mkdir -p "$ISABELLE_CACHE_DIR"
            docker_args+=(-v "$ISABELLE_CACHE_DIR:/home/isabelle/.isabelle")
        fi
        # The build is not kept without a cache, so AFTER_BUILD runs in the same container.
        # shellcheck disable=SC2016 # expanded by the shell in the container
        docker run -e AFTER_BUILD="${AFTER_BUILD:-}" -e SESSION="$session" \
            "${docker_args[@]}" "$ISABELLE_IMAGE" \
            -c 'isabelle=/home/isabelle/Isabelle/bin/isabelle
                "$isabelle" build -v "$@" || exit
                if [ -n "$AFTER_BUILD" ]; then
                    exec /bin/bash -c "$AFTER_BUILD" _ "$isabelle" "$SESSION" /work/proofs/theories
                fi' \
            _ "${@//@ROOT@//work}" "$session"
    fi

    end_s="$(date +%s)"
    elapsed_s=$((end_s - start_s))
    printf 'isabelle: %s built cleanly in %ss\n' "$session" "$elapsed_s"
}

cmd_build() {
    if [ "$#" -ne 0 ]; then
        die "unexpected argument(s) for build: $*"
    fi
    local log
    log="$(mktemp)"
    # shellcheck disable=SC2064 # expand now: log is local
    trap "rm -f '$log'" EXIT
    # -b keeps the heap image, so that the skeleton and cross-check sessions,
    # which build on this one, do not build it again.
    AFTER_BUILD="$LIST_DEPENDENCIES" \
        run_build "$ISABELLE_SESSION" -b -D "@ROOT@/proofs/theories" -o quick_and_dirty=false |
        tee "$log" | grep -v '^statement-check: '
    python3 "$ROOT/proofs/statements.py" --confirm "$log"
}

cmd_skeleton() {
    if [ "$#" -ne 0 ]; then
        die "unexpected argument(s) for skeleton: $*"
    fi
    run_build "${ISABELLE_SESSION}_Skeleton" -d "@ROOT@/proofs/theories" \
        -D "@ROOT@/proofs/theories/skeleton"
    printf 'skeleton: %s sorry placeholder(s) remain, so nothing in it counts as proved\n' \
        "$(python3 "$ROOT/proofs/audit.py" --json | python3 -c 'import json, sys; print(len(json.load(sys.stdin)["sorries"]))')"
}

# Isabelle sees one file of the entry, whose digest is on record, and no other. The
# session here replaces the entry's own, which would need all of its files.
cmd_afp() {
    if [ "$#" -ne 0 ]; then
        die "unexpected argument(s) for afp: $*"
    fi
    "$ROOT/scripts/fetch-proof-sources.sh" bd-security
    local version entry copy="workspace/afp-import"
    version="$(sed -n 's/^ARG AFP_VERSION=//p' "$ROOT/proofs/docker/Dockerfile")"
    entry="${PROOF_SOURCES_DIR:-$ROOT/workspace/proof-sources}/afp-$version/thys/Bounded_Deducibility_Security"
    (cd "$entry" && sha256sum --check --strict --quiet "$ROOT/proofs/afp/reviewed.sha256") ||
        die "the library file differs from the one that was reviewed (proofs/afp/reviewed.sha256)"
    rm -rf "${ROOT:?}/$copy"
    mkdir -p "$ROOT/$copy"
    cp "$entry/Abstract_BD_Security.thy" "$ROOT/$copy/"
    printf 'session Bounded_Deducibility_Security = HOL +\n  theories Abstract_BD_Security\n' >"$ROOT/$copy/ROOT"
    run_build "${ISABELLE_SESSION}_AFP" -d "@ROOT@/proofs/theories" -d "@ROOT@/$copy" \
        -D "@ROOT@/proofs/afp" -o quick_and_dirty=false
}

# AutoCorres2 writes generated files beside its sources, so the build uses a copy.
# Its path must not change between runs: Isabelle rebuilds a session whose
# directory has moved, even if a cache holds its heap.
# AFP_PATCH, if set, is a patch in this repository that the copy needs.
# shellcheck disable=SC2016 # expanded by the inner shell
COPY_AFP='set -eu
isabelle="$1" repo="$2" afp="$3" copy="$4" planted="${5:-}"
rm -rf "$copy"
trap "rm -rf \"$copy\"" EXIT
mkdir -p "$copy"
cp -r "$afp"/. "$copy"
chmod -R u+w "$copy"
[ -z "${AFP_PATCH:-}" ] || patch -d "$copy" -p2 --fuzz=0 <"$repo/$AFP_PATCH"
for root in "$copy"/*/ROOT; do basename "$(dirname "$root")"; done >"$copy/ROOTS"
'
# shellcheck disable=SC2016
REFINEMENT_RUN="$COPY_AFP"'"$isabelle" build -b -v -o quick_and_dirty=false -d "$copy" \
    -d "$repo/proofs/theories" -D "$repo/proofs/refinement"
/bin/bash -c "$AFTER_BUILD" _ "$isabelle" "$SESSION" "$copy" "$repo/proofs/theories" "$repo/proofs/refinement"'
# shellcheck disable=SC2016
CALLS_RUN="$COPY_AFP"'"$isabelle" build -b -v -o quick_and_dirty=false -d "$copy" -D "$repo/proofs/calls"'
# A planted session in the cache would not be built again, and so not appear in the log.
# shellcheck disable=SC2016
PLANTED_C_RUN="$COPY_AFP"'heaps="$("$isabelle" getenv -b ISABELLE_HEAPS)"
find "$heaps" -name "Planted_*" -delete 2>/dev/null || true
"$isabelle" build -b -o quick_and_dirty=false -d "$copy" -d "$repo/proofs/theories" \
    -d "$repo/proofs/refinement" Agentic_seL4_C_Base
"$isabelle" build -j 2 -o threads=1 -o quick_and_dirty=false -d "$copy" -d "$repo/proofs/theories" \
    -d "$repo/proofs/refinement" -D "$planted" || true
find "$heaps" -name "Planted_*" -delete 2>/dev/null || true'
# shellcheck disable=SC2016
PLANTED_CALLS_RUN="$COPY_AFP"'heaps="$("$isabelle" getenv -b ISABELLE_HEAPS)"
find "$heaps" -name "Planted_*" -delete 2>/dev/null || true
"$isabelle" build -b -o quick_and_dirty=false -d "$copy" AutoCorres2_Main
"$isabelle" build -j 2 -o threads=1 -o quick_and_dirty=false -d "$copy" -D "$planted" || true
find "$heaps" -name "Planted_*" -delete 2>/dev/null || true'

# Usage: run_with_autocorres SCRIPT [PLANTED]
# Runs COPY_AFP and what follows it in SCRIPT. PLANTED is the directory of planted sessions.
run_with_autocorres() {
    "$ROOT/scripts/fetch-proof-sources.sh" refinement
    local version afp script="$1" planted="${2:-}"
    version="$(sed -n 's/^ARG AFP_VERSION=//p' "$ROOT/proofs/docker/Dockerfile")"
    afp="${PROOF_SOURCES_DIR:-$ROOT/workspace/proof-sources}/afp-$version/thys"
    if [ "${ISABELLE_NATIVE:-0}" = "1" ]; then
        command -v isabelle >/dev/null 2>&1 ||
            die "isabelle binary not found on PATH (unset ISABELLE_NATIVE to use Docker)"
        AFTER_BUILD="$LIST_DEPENDENCIES" SESSION="${ISABELLE_SESSION}_Refinement" L4V_ARCH=ARM64 \
            bash -c "$script" _ isabelle "$ROOT" "$afp" "$(dirname "$afp")/build" "$planted"
    else
        command -v docker >/dev/null 2>&1 ||
            die "docker not found on PATH (install Docker or set ISABELLE_NATIVE=1)"
        local image=agentic-sel4-refinement
        docker build -q -t "$image" --build-arg "ISABELLE_IMAGE=$ISABELLE_IMAGE" \
            "$ROOT/proofs/refinement" >/dev/null
        local docker_args=(--rm --entrypoint /bin/bash -v "$ROOT:/work:ro" -v "$afp:/afp:ro")
        if [ -n "$planted" ]; then
            docker_args+=(-v "$planted:/planted:ro")
        fi
        if [ -n "$ISABELLE_CACHE_DIR" ]; then
            mkdir -p "$ISABELLE_CACHE_DIR"
            docker_args+=(-v "$ISABELLE_CACHE_DIR:/home/isabelle/.isabelle")
        fi
        docker run -e AFP_PATCH="${AFP_PATCH:-}" -e AFTER_BUILD="$LIST_DEPENDENCIES" \
            -e SESSION="${ISABELLE_SESSION}_Refinement" \
            "${docker_args[@]}" "$image" -c "$script" \
            _ /home/isabelle/Isabelle/bin/isabelle /work /afp /tmp/afp /planted
    fi
}

cmd_refinement() {
    if [ "$#" -ne 0 ]; then
        die "unexpected argument(s) for refinement: $*"
    fi
    local log
    log="$(mktemp)"
    # shellcheck disable=SC2064 # expand now: log is local
    trap "rm -f '$log'" EXIT
    run_with_autocorres "$REFINEMENT_RUN" | tee "$log" | grep -v '^statement-check: '
    python3 "$ROOT/proofs/statements.py" --confirm "$log" --session "${ISABELLE_SESSION}_Refinement"
}

cmd_calls() {
    if [ "$#" -ne 0 ]; then
        die "unexpected argument(s) for calls: $*"
    fi
    run_with_autocorres "$CALLS_RUN"
}

# Isabelle2025-2 has soundness bugs in its kernel. This rules out the ones that are known to us
# as the reason that a proof was accepted (proofs/unifier). Remove it with the move to a
# release that has the fixes.
cmd_typed_unifier() {
    local part image=agentic-sel4-typed-unifier
    [ "$#" -gt 0 ] || set -- build afp
    for part in "$@"; do
        case "$part" in
            build | afp | refinement | calls | integrity | joined) ;;
            *) die "typed-unifier cannot check '$part'" ;;
        esac
    done
    [ "${ISABELLE_NATIVE:-0}" != 1 ] || die "typed-unifier needs Docker, because it changes Isabelle"
    command -v docker >/dev/null 2>&1 || die "docker not found on PATH"
    docker build -t "$image" "$ROOT/proofs/unifier"
    # Heaps from the ordinary Isabelle must not stand in for a check.
    ISABELLE_IMAGE="$image"
    AFP_PATCH=proofs/unifier/autocorres.patch
    INTEGRITY_CACHE_DIR="$INTEGRITY_CACHE_DIR-typed-unifier"
    [ -z "$ISABELLE_CACHE_DIR" ] || ISABELLE_CACHE_DIR="$ISABELLE_CACHE_DIR/typed-unifier"
    for part in "$@"; do
        "cmd_$part"
    done
    printf 'typed unifier: the patched kernel accepts %s, with no ill-typed result\n' "$*"
}

# l4v generates part of its specification from the kernel's source, with tools that are
# in the seL4 image and not in the Isabelle one. The configuration is the one that the
# sandbox runs on with SEL4_KERNEL=verified, for the Raspberry Pi 4.
# shellcheck disable=SC2016 # expanded by the inner shell
INTEGRITY_GENERATE='set -eu
git config --global --add safe.directory "*"
cd /build/l4v/spec
make ASpec-files design-spec >/build/generate.log 2>&1 || { tail -n 40 /build/generate.log >&2; exit 1; }'

# The build uses a copy of l4v, for the generated files. The copy stays where it is,
# because Isabelle rebuilds a session whose directory has moved.
prepare_l4v() {
    command -v docker >/dev/null 2>&1 || die "docker not found on PATH"
    "$ROOT/scripts/fetch-proof-sources.sh" integrity
    local sources="${PROOF_SOURCES_DIR:-$ROOT/workspace/proof-sources}" build="$ROOT/workspace/integrity"
    local l4v sel4
    l4v="$(sed -n 's/^ARG L4V_COMMIT=//p' "$ROOT/proofs/docker/Dockerfile")"
    sel4="$(sed -n 's/.*<project name="seL4.git" .*revision="\([0-9a-f]*\)".*/\1/p' "$ROOT/sel4/tutorials-manifest.xml")"

    if [ "$(cat "$build/ready" 2>/dev/null)" != "$l4v $sel4" ]; then
        rm -rf "$build"
        mkdir -p "$build"
        cp -r "$sources/l4v-git-$l4v" "$build/l4v"
        cp -r "$sources/sel4-git-$sel4" "$build/seL4"
        # The documents of some sessions need LaTeX.
        find "$build/l4v" -name ROOT -exec sed -i 's/document *= *pdf/document = false/' {} +
        docker run --rm --entrypoint /bin/bash -e HOME=/tmp -e L4V_ARCH=AARCH64 -e L4V_PLAT=bcm2711 -e L4V_REPO_PATH=/build/l4v \
            -v "$build:/build" "${SEL4_IMAGE:-trustworthysystems/camkes:latest}" -c "$INTEGRITY_GENERATE"
        docker run --rm --entrypoint /bin/chmod -v "$build:/build" \
            "${SEL4_IMAGE:-trustworthysystems/camkes:latest}" -R a+rwX /build
        printf '%s %s\n' "$l4v" "$sel4" >"$build/ready"
    fi
}

# Usage: build_with_l4v IMAGE MAXHEAP [docker argument ...] -- [isabelle build argument ...]
# With Isabelle's own limits, Poly/ML and Java together take more than 16 GB. MAXHEAP is Poly/ML's, in MB.
build_with_l4v() {
    local image="$1" heap="$2" cache="${ISABELLE_CACHE_DIR:-$INTEGRITY_CACHE_DIR}" docker_args=()
    shift 2
    while [ "$1" != -- ]; do
        docker_args+=("$1")
        shift
    done
    shift
    mkdir -p "$cache/etc"
    printf '%s\n' "ML_OPTIONS=\"--minheap 1000 --maxheap $heap --gcthreads 2\"" \
        'ISABELLE_TOOL_JAVA_OPTIONS="-Djava.awt.headless=true -Xms512m -Xmx2g -Xss16m"' >"$cache/etc/settings"
    chmod a+rwX "$cache"
    chmod -R a+rX "$cache/etc"
    docker run --rm --entrypoint /home/isabelle/Isabelle/bin/isabelle -e L4V_ARCH=AARCH64 -v "$ROOT:/work:ro" \
        -v "$cache:/home/isabelle/.isabelle" ${docker_args[@]+"${docker_args[@]}"} "$image" \
        build -b -v -o quick_and_dirty=false -o skip_proofs=false \
        -d /work/workspace/integrity/l4v -d /work/proofs/theories "$@"
}

cmd_integrity() {
    if [ "$#" -ne 0 ]; then
        die "unexpected argument(s) for integrity: $*"
    fi
    prepare_l4v
    build_with_l4v "$ISABELLE_IMAGE" 7500 -- -D /work/proofs/integrity
}

# The C proofs and the proofs about seL4 in one session. AutoCorres2 and l4v have theories with the
# same names, so AutoCorres2 comes from a copy in which prepare.py has renamed them. Everything
# in proofs/refinement/ that the joined theorem needs is checked again here, on that copy.
cmd_joined() {
    if [ "$#" -ne 0 ]; then
        die "unexpected argument(s) for joined: $*"
    fi
    cmd_integrity
    "$ROOT/scripts/fetch-proof-sources.sh" refinement
    local version image=agentic-sel4-refinement copy="$ROOT/workspace/joined"
    version="$(sed -n 's/^ARG AFP_VERSION=//p' "$ROOT/proofs/docker/Dockerfile")"
    rm -rf "$copy"
    mkdir -p "$copy"
    python3 "$ROOT/proofs/joined/prepare.py" \
        "${PROOF_SOURCES_DIR:-$ROOT/workspace/proof-sources}/afp-$version/thys" "$copy/afp"
    [ -z "${AFP_PATCH:-}" ] || patch -d "$copy/afp" -p2 --fuzz=0 <"$ROOT/$AFP_PATCH"
    # AutoCorres2 writes generated files beside its sources.
    chmod -R a+rwX "$copy"
    docker build -q -t "$image" --build-arg "ISABELLE_IMAGE=$ISABELLE_IMAGE" "$ROOT/proofs/refinement" >/dev/null
    build_with_l4v "$image" 9500 -v "$copy/afp:/afp" -- \
        -d /afp -d /work/proofs/refinement -d /work/proofs/integrity -D /work/proofs/joined
}

# Every session but the baseline is expected to fail, so the build's exit status
# is ignored and planted.py decides from the log. No cache is used: a cached
# session would not appear in the log. One thread per session makes Isabelle stop
# at the first broken proof, so the lemma that catches an error is always the same.
cmd_planted() {
    if [ "$#" -gt 1 ]; then
        die "unexpected argument(s) for planted: $*"
    fi
    local shard=()
    if [ "$#" -eq 1 ]; then
        shard=(--shard "$1")
    fi

    local dir
    dir="$(mktemp -d)"
    # shellcheck disable=SC2064 # expand now: dir is local
    trap "rm -rf '$dir'" EXIT
    python3 "$ROOT/proofs/planted.py" prepare "$dir/theories" ${shard[@]+"${shard[@]}"}
    chmod -R a+rX "$dir"

    printf 'isabelle: building the planted errors (all of them take about half an hour on four cores)\n'
    if [ "${ISABELLE_NATIVE:-0}" = "1" ]; then
        command -v isabelle >/dev/null 2>&1 ||
            die "isabelle binary not found on PATH (unset ISABELLE_NATIVE to use Docker)"
        isabelle build -f -j 4 -o threads=1 -o quick_and_dirty=false -D "$dir/theories" \
            >"$dir/build.log" 2>&1 || true
    else
        command -v docker >/dev/null 2>&1 ||
            die "docker not found on PATH (install Docker or set ISABELLE_NATIVE=1)"
        docker run --rm --entrypoint /home/isabelle/Isabelle/bin/isabelle \
            -v "$dir/theories:/planted:ro" "$ISABELLE_IMAGE" \
            build -j 4 -o threads=1 -o quick_and_dirty=false -D /planted \
            >"$dir/build.log" 2>&1 || true
    fi

    if ! python3 "$ROOT/proofs/planted.py" judge "$dir/theories" "$dir/build.log" ${shard[@]+"${shard[@]}"}; then
        printf '\nLast lines of the build log:\n' >&2
        tail -n 40 "$dir/build.log" >&2
        return 1
    fi
}

# Usage: judge_planted_code KIND SCRIPT [--shard I/N]
# The same for errors in the C code and in the proofs about it. Each session here may need
# four gigabytes of memory, so fewer run at once.
judge_planted_code() {
    local kind="$1" script="$2" dir
    shift 2
    dir="$(mktemp -d)"
    # shellcheck disable=SC2064 # expand now: dir is local
    trap "rm -rf '$dir'" EXIT
    python3 "$ROOT/proofs/planted.py" "prepare-$kind" "$dir/theories" "$@"
    chmod -R a+rX "$dir"
    printf 'isabelle: building the planted errors in the C code and its proofs\n'
    run_with_autocorres "$script" "$dir/theories" >"$dir/build.log" 2>&1 || true
    if ! python3 "$ROOT/proofs/planted.py" "judge-$kind" "$dir/theories" "$dir/build.log" "$@"; then
        printf '\nLast lines of the build log:\n' >&2
        tail -n 40 "$dir/build.log" >&2
        return 1
    fi
}

cmd_planted_c() {
    if [ "$#" -gt 1 ]; then
        die "unexpected argument(s) for planted-c: $*"
    fi
    judge_planted_code c "$PLANTED_C_RUN" ${1:+--shard "$1"}
}

cmd_planted_calls() {
    if [ "$#" -ne 0 ]; then
        die "unexpected argument(s) for planted-calls: $*"
    fi
    judge_planted_code calls "$PLANTED_CALLS_RUN"
}

# Runs in the container, or on the host with ISABELLE_NATIVE=1.
# Arguments: isabelle binary, theory directory, scratch directory, session.
# shellcheck disable=SC2016 # expanded by the inner shell
CROSSCHECK_RUN='set -eu
isabelle="$1" theories="$2" work="$3" session="$4"
trap '\''chmod -R a+rwX "$work/ml" "$work/results" 2>/dev/null || true'\'' EXIT
# The planted session first: it builds the image of its parent, which the other needs.
for s in "${session}_Planted" "$session"; do
    "$isabelle" export -d "$theories" -d "$work/planted" -x "*:code/*" -O "$work/ml" "$s"
done
run_one() {
    name="${1##*.}"; name="${name#Export_}"
    [ "$name" != Agentic_Export ] || name=faithful
    AGENTIC_MONITOR_ML="$1/code/agentic_monitor.ML" "$isabelle" env bash -c \
        "exec \"\$POLYML_HOME/\$ISABELLE_PLATFORM64/poly\" -q --use \"\$1\"" _ "$work/driver.sml" \
        > "$work/results/$name.jsonl" || { tail -n 20 "$work/results/$name.jsonl" >&2; return 1; }
}
export -f run_one
export isabelle work
printf "%s\0" "$work"/ml/*/ | xargs -0 -n 1 -P "$(nproc 2>/dev/null || echo 1)" bash -c "run_one \"\${1%/}\"" _'

cmd_crosscheck() {
    if [ "$#" -ne 0 ]; then
        die "unexpected argument(s) for crosscheck: $*"
    fi

    CROSSCHECK_TMP="$(mktemp -d)"
    trap 'rm -rf "$CROSSCHECK_TMP"' EXIT
    mkdir "$CROSSCHECK_TMP/ml" "$CROSSCHECK_TMP/results"
    python3 "$ROOT/proofs/crosscheck_scenarios.py" prepare "$CROSSCHECK_TMP" --session "$ISABELLE_SESSION"
    # The container runs as another user.
    chmod -R a+rwX "$CROSSCHECK_TMP"

    if [ "${ISABELLE_NATIVE:-0}" = "1" ]; then
        if ! command -v isabelle >/dev/null 2>&1; then
            die "isabelle binary not found on PATH (unset ISABELLE_NATIVE to use Docker)"
        fi
        bash -c "$CROSSCHECK_RUN" _ isabelle "$ROOT/proofs/theories" "$CROSSCHECK_TMP" "$ISABELLE_SESSION"
    else
        if ! command -v docker >/dev/null 2>&1; then
            die "docker not found on PATH (install Docker or set ISABELLE_NATIVE=1)"
        fi
        local docker_args=(--rm --init --entrypoint /bin/bash -v "$ROOT:/work:ro" -v "$CROSSCHECK_TMP:/out")
        if [ -n "$ISABELLE_CACHE_DIR" ]; then
            mkdir -p "$ISABELLE_CACHE_DIR"
            docker_args+=(-v "$ISABELLE_CACHE_DIR:/home/isabelle/.isabelle")
        fi
        docker run "${docker_args[@]}" "$ISABELLE_IMAGE" -c "$CROSSCHECK_RUN" \
            _ /home/isabelle/Isabelle/bin/isabelle /work/proofs/theories /out "$ISABELLE_SESSION"
    fi

    python3 "$ROOT/proofs/crosscheck_scenarios.py" compare "$CROSSCHECK_TMP"
}

main() {
    if [ "$#" -eq 0 ]; then
        usage
        exit 0
    fi

    local cmd="$1"
    shift

    case "$cmd" in
        build)
            cmd_build "$@"
            ;;
        crosscheck)
            cmd_crosscheck "$@"
            ;;
        skeleton)
            cmd_skeleton "$@"
            ;;
        afp)
            cmd_afp "$@"
            ;;
        refinement)
            cmd_refinement "$@"
            ;;
        typed-unifier)
            cmd_typed_unifier "$@"
            ;;
        calls)
            cmd_calls "$@"
            ;;
        integrity)
            cmd_integrity "$@"
            ;;
        joined)
            cmd_joined "$@"
            ;;
        planted)
            cmd_planted "$@"
            ;;
        planted-c)
            cmd_planted_c "$@"
            ;;
        planted-calls)
            cmd_planted_calls "$@"
            ;;
        help | -h | --help)
            usage
            ;;
        *)
            die "unknown command: $cmd (try 'scripts/isabelle.sh help')"
            ;;
    esac
}

main "$@"
