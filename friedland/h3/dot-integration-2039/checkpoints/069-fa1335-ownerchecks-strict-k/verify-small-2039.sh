#!/usr/bin/env bash
set -u
W=/workspace/scratch/2ad3bf610b58/h3-dot-fa-lead
B=/workspace/scratch/2ad3bf610b58/h3-dot-base-recovery/base
cd "$B/v"
source env65.sh
export LEAN_PATH="$W:/workspace/scratch/2ad3bf610b58/h3-dot-fa-window:$B/old/parent:$B/old/math-full:$LEAN_PATH"
cd "$W"
(
flock -x 9
for m in "$@"; do
  date -u
  if test -f "$m.PASS" && sha256sum -c "$m.PASS" >/dev/null 2>&1; then
    echo "EXISTING EXACT PASS: $m NOT RERUN"
    continue
  fi
  awk '/MemAvailable/{if($2<4450000)exit 1}' /proc/meminfo || { echo 'resource gate'; exit 2; }
  stamp=$(date -u +%H%M%S)
  for f in "$m.strict.log" "$m.strict.stats" "$m.K.log" "$m.K.stats"; do
    if test -f "$f"; then cp "$f" "$f.previous-$stamp"; fi
  done
  timeout 180s python "$ROOT65/time65.py" "$m.strict.stats" "$ROOT65/runtime/bin/lean"     --load-dynlib="$ROOT65/runtime/n.so" -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false     -o "$m.olean" "$m.lean" > "$m.strict.log" 2>&1
  rc=$?; cat "$m.strict.log"
  if test "$rc" -ne 0; then echo "FAIL STRICT rc=$rc $m"; continue; fi
  if grep -E 'error:|sorryAx|Lean.ofReduceBool' "$m.strict.log"; then echo "FAIL AXIOMS $m"; continue; fi
  timeout 180s python "$ROOT65/time65.py" "$m.K.stats" "$ROOT65/runtime/bin/leanchecker" -v "$m" > "$m.K.log" 2>&1
  rc=$?; tail -10 "$m.K.log"
  if test "$rc" -ne 0; then echo "FAIL K rc=$rc $m"; continue; fi
  if ! grep -F "replaying $m" "$m.K.log"; then echo "NO ACTUAL REPLAY $m"; continue; fi
  sha256sum "$m".{lean,olean,strict.log,strict.stats,K.log,K.stats} > "$m.PASS"
  echo "PASS $m"
done
) 9> /workspace/scratch/2ad3bf610b58/h3-dot-lean.lock
