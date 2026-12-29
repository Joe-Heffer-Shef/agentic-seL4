#!/usr/bin/env bash
#
# Build the agent image with several agent domains (pool.patch) and run tasks on it in QEMU.
#
#     experiments/agent-lifetime/run.sh [arguments for pool.py]
#
# Needs Docker and `make fetch`. Works in a copy, so the repository and its builds stay as they are.

set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../.." && pwd)"
: "${SEL4_IMAGE:=trustworthysystems/camkes:latest}"

[ -x "$root/workspace/init" ] || { echo "error: run 'make fetch' first" >&2; exit 1; }
copy="$(mktemp -d "${TMPDIR:-/tmp}/agent-lifetime.XXXXXX")"
# The container runs as root, so it has to remove what it made.
trap 'docker run --rm -v "$copy:/copy" "$SEL4_IMAGE" find /copy -mindepth 1 -delete; rmdir "$copy"' EXIT

(cd "$root" && git ls-files -z --cached --others --exclude-standard | tar --null -cf - -T -) | tar -C "$copy" -xf -
mkdir "$copy/workspace"
(cd "$root/workspace" && tar --exclude='./*_build' --exclude='./.repo' --exclude=.git -cf - .) | tar -C "$copy/workspace" -xf -
patch --directory="$copy" --strip=1 --fuzz=0 --quiet --input="$here/pool.patch"

SEL4_PLAT=pc99 SEL4_KERNEL=debug "$copy/scripts/sel4.sh" sandbox-agent --task BEN-001 --arm policy > "$copy/build.log" 2>&1 \
    || true # the unchanged judge expects one task, so only pool.py's result counts
docker run --rm --platform linux/amd64 -v "$copy:/host" -w /host "$SEL4_IMAGE" \
    python3 experiments/agent-lifetime/pool.py "$@"
