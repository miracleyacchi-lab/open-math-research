#!/usr/bin/env bash
set -euo pipefail
self=$(cd -- "$(dirname -- "$0")" && pwd)
base=/workspace/scratch/2ad3bf610b58/h3-lean-v433
lock=/tmp/h3-wave22-heavy.lock
p="$self:/tmp/h3-wave24-small70:/tmp/h3-wave24-root:/tmp/h3-wave23-root:/tmp/h3-wave23-blockassemble:/tmp/h3-wave23-protolean:/tmp/friedland-paper/out/lean:/tmp/friedland-selflean:$base/mathlib/.lake/build/lib/lean"
for x in "$base"/mathlib/.lake/packages/*/.lake/build/lib/lean; do p="$p:$x"; done
p="$p:$(sed -n s/\^p=//p /tmp/h3-wave24-root/build)"
export LEAN_PATH="$p" PATH="$base/lean-4.33.1-linux/bin:$PATH"
for n in "$@"; do
  flock -w 40 "$lock" timeout 35s lean -M3800 -j1 -DwarningAsError=true \
    --root="$self" -o "$self/$n.olean" "$self/$n.lean" 2>&1 | tee "$self/$n.log"
done
