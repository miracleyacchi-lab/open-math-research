#!/bin/bash
set -euo pipefail
# usage: replay_finite_narrow.sh <verified finite-only work directory> [module]
R=/workspace/scratch/2ad3bf610b58
C=$R/h3-dot-integration-candidates
B=$R/h3-dot-base-recovery/base/v
W=$(cd "$1" && pwd)
mod=${2:-FinitePortNarrow2039}
case "$mod" in FAGuard2039|FinitePortNarrow2039|FinitePortOld2039|FinitePort1275Adapter) ;; *) echo 'unknown module';exit 2;; esac
cd "$W"
sha256sum -c dependencies.sha256 > "$mod.dependency-check.log"
if [[ "$mod" == FAGuard2039 ]]; then
  src="$R/h3-dot-fa-lead/FAGuard2039.lean"
  echo "b897756236eedf3a1041a0de113447588826988e8abad77408599a4c160f0165  $src" | sha256sum -c -
else src="$C/$mod.lean"; fi
cp "$src" "$W/$mod.lean"
if [[ "$mod" == FinitePortNarrow2039 ]]; then
  grep -Fx "strict_exit=0" FAGuard2039.status.txt
  grep -Fx "K_exit=0" FAGuard2039.status.txt
  sha256sum -c FAGuard2039.SHA256SUMS
fi
# Never start while another heavy Lean task holds this lock.
exec 9>"$R/h3-dot-lean.lock"
flock -w 1800 9
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
if [[ $mem -lt 7077888 ]]; then echo "Insufficient available memory for large direct closure $mem KiB; no Lean attempt"; exit 5; fi
cap=4800
if [[ $mem -ge 7340032 ]]; then cap=5000; fi
printf "mem_available_kib=%s\nlean_cap_mib=%s\n" "$mem" "$cap" > "$W/$mod.resource-gate.txt"
cd "$B"; source env65.sh
math_full="$R/h3-dot-base-recovery/base/old/math-full"
[[ -d "$math_full" ]] || { echo "missing verified complete Mathlib overlay"; exit 5; }
export LEAN_PATH="$W:$W/objects:$math_full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W"; ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
set +e
python "$C/run_monitored.py" 1800 lean "${opts[@]}" -o "$mod.olean" "$mod.lean" > "$mod.strict.log" 2>&1
strict=$?
if [[ $strict -eq 0 ]]; then
  python "$C/run_monitored.py" 1800 leanchecker -v "$mod" > "$mod.independent.kernel" 2>&1
  kernel=$?
else kernel=not_run; fi
set -e
printf 'strict_exit=%s\nK_exit=%s\n' "$strict" "$kernel" > "$mod.status.txt"
cat "$mod.status.txt"
cat "$mod.strict.log"
if [[ $strict -ne 0 || $kernel != 0 ]]; then
  [[ $kernel == not_run ]] || tail -30 "$mod.independent.kernel"
  exit 6
fi
cat "$mod.independent.kernel"
grep -Fx "replaying $mod" "$mod.independent.kernel"
python - "$mod.strict.log" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
if re.search(r'\b(sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler)\b|error\(|error:|warning\(|warning:',s): raise SystemExit('banned/warning/error marker in strict log')
rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s)
counts={'FAGuard2039.strict.log':5,'FinitePortNarrow2039.strict.log':11,'FinitePortOld2039.strict.log':6,'FinitePort1275Adapter.strict.log':7}
# A theorem with no axioms can print 'does not depend on any axioms'.
none=s.count('does not depend on any axioms')
if len(rows)+none!=counts[sys.argv[1]]: raise SystemExit(f'unexpected axiom audit count {len(rows)}+{none}')
for row in rows:
 names={x.strip() for x in row.split(',') if x.strip()}
 if names-{'propext','Classical.choice','Quot.sound'}: raise SystemExit(f'unapproved axioms {names}')
print(f'AXIOM AUDIT PASS {len(rows)+none} declarations')
PY
sha256sum "$mod.lean" "$mod.olean" "$mod.strict.log" "$mod.independent.kernel" "$mod.status.txt" "$mod.dependency-check.log" "$mod.resource-gate.txt" > "$mod.SHA256SUMS"
