#!/usr/bin/env bash
# Resume the existing physical path; no temporal arithmetic replay.
set -euo pipefail
audit=/tmp/h3-conn
pass() {
  test -s "$audit/obj/$1.olean" &&
    grep -q 'exit=0' "$audit/logs/$1.strict" 2>/dev/null &&
    grep -q 'exit=0' "$audit/logs/$1.kernel" 2>/dev/null
}
for prereq in G29Small01Words0 G29Small01Tail0 G29Temporal01LActual8Core; do
  pass "$prereq" || { printf 'missing already-checked prerequisite: %s\n' "$prereq"; exit 2; }
done
queue=(G29Small01Words0Exec G29Small01Words0RangeJoin)
for k in $(seq 0 16); do queue+=("G29Small01Words0Receipt$k"); done
queue+=(G29Small01Words0All G29Temporal01LActual8Joined)
for m in "${queue[@]}"; do
  if pass "$m"; then continue; fi
  # A guard denial produces no new Lean log. Preserve its queue position.
  # A fresh Lean or independent-kernel error must stop this sequence.
  while ! pass "$m"; do
    before=$(stat -c %y "$audit/logs/$m.log" 2>/dev/null || true)
    if bash "$audit/replay-g29-prereqs.sh" "$m"; then break; fi
    after=$(stat -c %y "$audit/logs/$m.log" 2>/dev/null || true)
    if [[ "$before" != "$after" ]]; then exit 1; fi
    printf 'waiting for unchanged shared guard: %s
' "$m"
    sleep 12
  done
done
