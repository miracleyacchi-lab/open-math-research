#!/usr/bin/env bash
# Run one new module. LEAN_PATH and LEAN_KERNEL_PATH must be the independently
# reconstructed exact search surfaces. This script does not bless a missing audit.
set -euo pipefail
[[ $# == 3 ]] || { echo 'usage: guarded_verify.sh TOOL_BIN MODULE_SYSNAME /path/to/stage-with-source' >&2; exit 2; }
BIN=$(realpath "$1"); M=$2; W=$(realpath "$3"); OPS=$(dirname "$(realpath "$0")")
export PATH="$BIN:$PATH"
: "${H3_LEAN_SHARED_LOCK:?set the single common validation lock path}"
: "${LEAN_PATH:?exact strict search path required}"
: "${LEAN_KERNEL_PATH:?exact independent search path required}"
[[ $M =~ ^[A-Za-z0-9_]+$ ]] || exit 2
[[ $("$BIN/lean" --version) == *'version 4.33.1,'* ]] || exit 2
cd "$W"
[[ -f "$M.lean" && ! -e "$M.accepted" && ! -e "$M.olean" ]] || exit 2
[[ -s "$M.audit-decls" ]] || { echo 'required audit declaration list missing' >&2; exit 2; }
T=$(date +%s.%N); printf 'queued\t%s\n' "$T" > "$M.guard.tsv"
exec 9>>"$H3_LEAN_SHARED_LOCK"
flock -E 75 -w 120 9
awk '/^MemAvailable:/ {found=1; if($2<4450000)bad=1} END{exit !found||bad}' /proc/meminfo
printf 'entered\t%s\n' "$(date +%s.%N)" >> "$M.guard.tsv"
trap 'printf "left\t%s\n" "$(date +%s.%N)" >> "$M.guard.tsv"' EXIT
python3 "$OPS/process_metrics.py" timeout 22 "$BIN/lean" -j1 -M3350 -DwarningAsError=true -o "$M.olean" "$M.lean" > "$M.strict.log" 2>&1
A=$(mktemp -d)
trap 'rm -rf -- "$A"; printf "left\t%s\n" "$(date +%s.%N)" >> "$M.guard.tsv"' EXIT
printf 'import %s\n' "$M" > "$A/Audit.lean"
while IFS= read -r d; do
  [[ "$d" =~ ^[[:alnum:]_][[:alnum:]_.\']*$ ]] || exit 2
  printf '#print axioms %s\n' "$d" >> "$A/Audit.lean"
done < "$M.audit-decls"
LEAN_PATH="$W:$LEAN_PATH" python3 "$OPS/process_metrics.py" timeout 22 "$BIN/lean" -j1 -M3350 -DwarningAsError=true "$A/Audit.lean" >> "$M.strict.log" 2>&1
python3 - "$M.strict.log" "$M.audit-decls" <<'PY'
import re, sys
from pathlib import Path
s = Path(sys.argv[1]).read_text()
ds = Path(sys.argv[2]).read_text().splitlines()
matches = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
if not all(any(a == d for a,b in matches) for d in ds):
    raise SystemExit('audit output does not cover declared target list')
if any(set(re.findall(r'[^,\s]+',b)) - {'propext','Classical.choice','Quot.sound'} for a,b in matches):
    raise SystemExit('axiom out of allowed set')
PY
LEAN_PATH="$W:$LEAN_KERNEL_PATH" python3 "$OPS/process_metrics.py" timeout 17 "$BIN/leanchecker" -v "$M" > "$M.kernel.log" 2>&1
sha256sum "$M.lean" "$M.olean" "$M.strict.log" "$M.kernel.log" > "$M.accepted"
