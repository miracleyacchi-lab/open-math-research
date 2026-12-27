#!/usr/bin/env bash
set -euo pipefail
R=/workspace/scratch/2ad3bf610b58;B="$R/restored-h3-1227";W="$R/u4-1227/external-high-near-square-parity-minimal";D="$W/remote-both-exact-1801";C="$D/cold-source-and-physical"
export PATH="$B/toolchain/lean-4.33.1-linux/bin:$PATH";export LEAN_PATH="$(cat "$D/cold-physical.path")"
M=U4OriginalV24BothGenuinePhysicalParityAndSliceModesOnTheActualTwoPrefixesDec27
N=U4OriginalBothNativeModesExactOneChoiceEachActualScopeAndNecessaryParityDec27R2
cd "$C";test ! -e "$M.olean";test ! -e "$N.olean"
exec 9>>"$B/lean.lock";echo "one genuine two-terminal cold ticket $(date -Is)"
flock -w 1200 -x 9 || { echo WAIT_NO_START;exit 75; }
awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo || { echo MEM_NO_START;exit 75; }
echo "actual cold start $(date -Is)"
{ time timeout 180 lean -j1 -M6000 -DwarningAsError=true -o "$M.olean" "$M.lean"; } > "$D/physical.strict.log" 2>&1 || { tail -30 "$D/physical.strict.log";exit 2; }
echo "e5819ffa8d3875c20bc8e79961d8d7b5cea098ad21811ccf9c961ba9ff4eac02  $M.olean" | sha256sum -c -
tail -4 "$D/physical.strict.log"
{ time timeout 180 lean -j1 -M6000 -DwarningAsError=true -o "$N.olean" "$N.lean"; } > "$D/scope.strict.log" 2>&1 || { tail -30 "$D/scope.strict.log";exit 3; }
echo "36c1c65b58ead8c59a79423f9f2c7f147ae72b7125cd4d5cb6fd1a79ae038963  $N.olean" | sha256sum -c -
tail -4 "$D/scope.strict.log"
{ time timeout 150 lean -j1 -M6000 -DwarningAsError=true "Audit$N.lean"; } > "$D/scope.audit.log" 2>&1 || { tail -30 "$D/scope.audit.log";exit 4; }
python - "$D/physical.strict.log" "$D/scope.strict.log" "$D/scope.audit.log" <<'PY'
import sys,re
from pathlib import Path
for p in sys.argv[1:]:
 a=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",Path(p).read_text(),re.S);assert a
 for x in a:assert set(v.strip() for v in x.split(',') if v.strip())<={"propext","Classical.choice","Quot.sound"},x
 print(p,'standard only',len(a))
PY
tail -4 "$D/scope.audit.log"
{ time timeout 210 leanchecker -v "$N"; } > "$D/scope.K.log" 2>&1 || { tail -30 "$D/scope.K.log";exit 5; }
tail -5 "$D/scope.K.log"; echo "cold terminal actual successful $(date -Is)"|tee "$D/cold.accepted"
