#!/bin/bash
set -euo pipefail
R=/workspace/scratch/2ad3bf610b58; B="$R/restored-h3-1227"; C="$R/u4-1227/paper685-native-rational-geometry/pivot-reconstruction-R2-1857"; M=U4EveryActualLinearPreimageInOneNativeCoefficientFieldHasOnlyItsTrueNullityManyFreeParametersDec27
export PATH="$B/toolchain/lean-4.33.1-linux/bin:$PATH"; export LEAN_PATH="$C:$R/u2-restore-1227/cold-27-literal-rank:$(cat "$B/standard-lean-path.txt")"
cd "$C"; printf '%s\n' "$LEAN_PATH" > physical.path;sha256sum "$M.lean" "Audit$M.lean" > source.sha256
exec 9>>"$B/lean.lock";echo "actual pivot reconstruction wait $(date -Is)";flock -w 1200 -x 9 || { echo WAIT_NO_START; exit 75; }
awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo || { echo MEM_NO_START;exit 75; }
echo "actual start $(date -Is)"
set +e
{ time timeout 150 lean -j1 -M3350 -DwarningAsError=true -o "$M.olean" "$M.lean"; } > strict.log 2>&1;s=$?;echo "$s" > strict.exit;cat strict.log;test "$s" = 0 || exit "$s";sha256sum "$M.olean"|tee raw.sha256
{ time timeout 120 lean -j1 -M3350 -DwarningAsError=true "Audit$M.lean"; } > audit.log 2>&1;s=$?;echo "$s" > audit.exit;cat audit.log;test "$s" = 0 || exit "$s"
python - <<'PY'
from pathlib import Path
import re
for f in ['strict.log','audit.log']:
 a=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',Path(f).read_text(),re.S); assert a
 for x in a: assert {v.strip() for v in x.split(',') if v.strip()}<= {'propext','Classical.choice','Quot.sound'},x
 print(f,'standard only')
PY
s=$?;test "$s" = 0 || exit "$s"
{ time timeout 150 leanchecker -v "$M"; } > K.log 2>&1;s=$?;echo "$s" > K.exit;cat K.log;test "$s" = 0 || exit "$s"
echo "actual accepted $(date -Is)"|tee accepted
