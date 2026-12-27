#!/usr/bin/env bash
set -euo pipefail
R=/workspace/scratch/2ad3bf610b58;D="$R/u4-1227/external-high-middle-square-minimal";N="$D/remote-high-middle-1649";M=U4OriginalHighMiddleInteriorCostAndCertDec27; base="$R/restored-h3-1227"
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$N/cold-source:$(cat $N/original/physical.path)"
cd "$N/cold-source"; test ! -e "$M.olean"
exec 9>>"$base/lean.lock"
echo "cold high-middle single FIFO $(date -Is)"
flock -w 1200 -x 9 || { echo WAIT_NO_START;exit 75; }
awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo || { echo MEM_NO_START;exit 75; }
echo "actual start $(date -Is)"
{ time timeout 150 lean -j1 -M6000 -DwarningAsError=true -o "$M.olean" "$M.lean"; } >"$N/cold-strict.log" 2>&1
sha256sum "$M.olean"|tee "$N/cold-raw.sha256"
test "$(sha256sum "$M.olean"|cut -d' ' -f1)" = 0fb89d5c53fd1521d18f42d07ee00ae5113fe4395d396e929bc21b7e847bc415
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true "Audit$M.lean"; } >"$N/cold-audit.log" 2>&1
python - "$N/cold-strict.log" "$N/cold-audit.log" <<'PY'
from pathlib import Path
import sys,re
for p in sys.argv[1:]:
 a=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",Path(p).read_text(),re.S);assert a
 for x in a: assert set(v.strip() for v in x.split(',') if v.strip())<={"propext","Classical.choice","Quot.sound"},x
PY
{ time timeout 180 leanchecker -v "$M"; } >"$N/cold-K.log" 2>&1
echo accepted >"$N/cold.accepted"
tail -5 "$N/cold-strict.log";tail -5 "$N/cold-audit.log";tail -5 "$N/cold-K.log"
