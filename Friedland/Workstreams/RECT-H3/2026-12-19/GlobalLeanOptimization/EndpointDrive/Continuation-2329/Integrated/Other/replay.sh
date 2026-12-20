#!/bin/bash
set -eu
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root/h3-restored-v4"
export PATH="$root/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
lake env bash -c 'set -eo pipefail; w="$1/h3-centered-next42"; shift; cd "$w/src"; export LEAN_PATH="$w/obj:/tmp/centered-width-recovery/obj:$LEAN_PATH"; for m in "$@"; do (flock -w 240 9 || exit 19; awk "/^MemAvailable:/ {exit \$2<4450000?1:0}" /proc/meminfo || exit 18; timeout 110 lean -j1 -M3350 -DwarningAsError=true -o "$w/obj/$m.olean" "$m.lean" 2>&1 | tee "$w/log/$m.strict"; timeout 110 leanchecker -v "$m" 2>&1 | tee "$w/log/$m.kernel") 9>"$w/../h3-recovery-tools/lean.lock"; done' _ "$root" "$@"
