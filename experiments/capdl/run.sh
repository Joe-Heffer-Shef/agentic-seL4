#!/usr/bin/env bash
#
# Build the capDL experiment for each kernel, boot it in QEMU and compare the output with
# check_texts.py. Needs `make fetch` first. Output goes to workspace/capdl-<kernel>_build/.
#
# Usage: experiments/capdl/run.sh [pc99] [bcm2711] [bcm2711-verified]

set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
IMAGE="$(sed -n 's/^: "${SEL4_IMAGE:=\(.*\)}"$/\1/p' "$ROOT/scripts/sel4.sh")"
TOOL="$ROOT/workspace/capdl-tool"

# In the container: the capDL tool, once for all kernels.
build_tool() {
    [ -x "$TOOL/parse-capDL" ] && return
    mkdir -p "$TOOL"
    cp -a "$ROOT/workspace/projects/capdl/capDL-tool/." "$TOOL/"
    cd "$TOOL"
    export STACK_ROOT=/etc/stack # where the image keeps the compiler and libraries
    stack --allow-different-user build --fast
    stack --allow-different-user install
    chown -R "$HOST_UID:$HOST_GID" "$TOOL"
}

# In the container: one kernel.
run_one() {
    local name="$1" dir="$ROOT/workspace/capdl-$1_build" kernel=debug cross=()
    trap 'chown -R "$HOST_UID:$HOST_GID" "'"$dir"'"' EXIT
    case "$name" in *-verified) kernel=verified ;; esac
    case "$name" in bcm2711*) cross=(-DCROSS_COMPILER_PREFIX=aarch64-linux-gnu-) ;; esac
    mkdir -p "$dir"
    cd "$dir"
    if [ ! -f build.ninja ]; then
        cmake -G Ninja -DSEL4_WORKSPACE="$ROOT/workspace" -DAGENTIC_PLATFORM="${name%-verified}" \
            -DAGENTIC_KERNEL="$kernel" -DCAPDL_TOOL="$TOOL/parse-capDL" "${cross[@]}" \
            -DCMAKE_TOOLCHAIN_FILE="$ROOT/workspace/kernel/gcc.cmake" \
            -C "$ROOT/sandbox/system/settings.cmake" "$HERE"
    fi
    ninja
    python3 "$ROOT/scripts/check_run.py" "$dir" --timeout 20 --settle 1
}

case "${1:-}" in
    --tool) build_tool; exit ;;
    --one) run_one "$2"; exit ;;
esac
[ "$#" -gt 0 ] || set -- pc99 bcm2711 bcm2711-verified

in_container() {
    docker run --rm --platform linux/amd64 -v "$ROOT:/host" -e HOST_UID="$(id -u)" \
        -e HOST_GID="$(id -g)" "${SEL4_IMAGE:-$IMAGE}" bash /host/experiments/capdl/run.sh "$@"
}

for name in "$@"; do
    case "$name" in
        pc99 | bcm2711 | bcm2711-verified) ;;
        *) echo "unknown kernel: $name" >&2; exit 1 ;;
    esac
done
in_container --tool > "$ROOT/workspace/capdl-tool.log" 2>&1 ||
    { echo "cannot build the capDL tool (workspace/capdl-tool.log)" >&2; exit 1; }
pids=()
for name in "$@"; do
    in_container --one "$name" > "$ROOT/workspace/capdl-$name.log" 2>&1 &
    pids+=($!)
done
status=0
for name in "$@"; do
    if wait "${pids[0]}"; then
        echo "PASS $name"
    else
        echo "FAIL $name (workspace/capdl-$name.log)"
        status=1
    fi
    pids=("${pids[@]:1}")
done
exit "$status"
