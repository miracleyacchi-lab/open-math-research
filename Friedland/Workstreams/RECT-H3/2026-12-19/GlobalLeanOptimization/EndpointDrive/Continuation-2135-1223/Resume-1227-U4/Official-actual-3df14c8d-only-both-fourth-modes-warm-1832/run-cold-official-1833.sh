#!/usr/bin/env bash
set -euo pipefail
R=/workspace/scratch/2ad3bf610b58;B="$R/restored-h3-1227";D="$R/u4-1227/official-both-physical-modes-on-new-first33150-candidate/remote-warm-1832";C="$D/cold-source";M=ActualH3AfterTheWholeNativeFirst33150AndBothOriginalFourthPhysicalModesEveryOtherInputUnchangedDec27
export PATH="$B/toolchain/lean-4.33.1-linux/bin:$PATH";export LEAN_PATH="$(cat "$D/cold-physical.path")"
cd "$C";test ! -e "$M.olean"
exec 9>>"$B/lean.lock";echo "official b43fc272 one real remote cold ticket $(date -Is)"
flock -w 1200 -x 9 || { echo WAIT_NO_START;exit 75; }
awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo || { echo MEM_NO_START;exit 75; }
echo "actual official cold start $(date -Is)"
{ time timeout 190 lean -j1 -M6000 -DwarningAsError=true -o "$M.olean" "$M.lean"; } > "$D/cold.strict.log" 2>&1 || { tail -50 "$D/cold.strict.log";exit 2; }
echo "b43fc2723a95ddd60b8470732110769b1ecfaefef75bfc6c990e5300e9b2e4e3  $M.olean"|sha256sum -c -
tail -4 "$D/cold.strict.log"
{ time timeout 150 lean -j1 -M6000 -DwarningAsError=true "Audit$M.lean"; } > "$D/cold.audit.log" 2>&1 || { tail -50 "$D/cold.audit.log";exit 3; }
python - "$D/cold.strict.log" "$D/cold.audit.log" <<'PY'
from pathlib import Path
import sys,re
for p in sys.argv[1:]:
 a=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",Path(p).read_text(),re.S);assert a
 for x in a: assert set(v.strip() for v in x.split(',') if v.strip())<={"propext","Classical.choice","Quot.sound"},x
 print(p,'standard only',len(a))
PY
tail -4 "$D/cold.audit.log"
{ time timeout 240 leanchecker -v "$M"; } > "$D/cold.K.log" 2>&1 || { tail -50 "$D/cold.K.log";exit 4; }
tail -5 "$D/cold.K.log"; echo "actual official b43fc272 cold accepted $(date -Is)"|tee "$D/cold.accepted"
