#!/usr/bin/env bash
set -eu
W=/workspace/scratch/2ad3bf610b58/h3-dot-fa-lead
B=/workspace/scratch/2ad3bf610b58/h3-dot-base-recovery/base
cd "$B/v"
source env65.sh
export LEAN_PATH="$W:/workspace/scratch/2ad3bf610b58/h3-dot-fa-window:$B/old/parent:$B/old/math-full:$LEAN_PATH"
cd "$W"
(
flock -x 9
for m in "$@"; do
  if test -f "$m.PASS" && sha256sum -c "$m.PASS" >/dev/null 2>&1; then
    echo "EXISTING EXACT TYPE PASS: $m NOT RERUN"; continue
  fi
  awk '/MemAvailable/{if($2<4450000)exit 1}' /proc/meminfo || exit 2
  stamp=$(date -u +%H%M%S)
  for f in "$m.log" "$m.stats"; do
    if test -f "$f"; then cp "$f" "$f.previous-$stamp"; fi
  done
  timeout 60s python "$ROOT65/time65.py" "$m.stats" "$ROOT65/runtime/bin/lean" --load-dynlib="$ROOT65/runtime/n.so" -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
  cat "$m.log"
  if grep -E 'error:|sorryAx|Lean.ofReduceBool' "$m.log"; then exit 1; fi
  sha256sum "$m".{lean,stats,log} > "$m.PASS"
  echo "TYPE PASS $m"
done
) 9> /workspace/scratch/2ad3bf610b58/h3-dot-lean.lock
