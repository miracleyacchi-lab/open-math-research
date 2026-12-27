#!/usr/bin/env bash
set -euo pipefail
R=/workspace/scratch/2ad3bf610b58;D="$R/u4-1227/external-high-middle-square-minimal";N="$D/remote-high-full75-G-shape-1707";base="$R/restored-h3-1227"
M=U4OriginalHighNearSquareCentralCostAndCertDec27;F=U4OriginalHighNearSquareAndInteriorActualFull75AndTrueGShapeDec27R2
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
parent="$(cat "$D/remote-near-square-1700/original/physical.path")"
exec 9>>"$base/lean.lock"
echo "one FIFO cold original scalar parent and actual G shape $(date -Is)"
flock -w 1200 -x 9 || { echo WAIT_NO_START;exit 75; }
awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo || { echo MEM_NO_START;exit 75; }
echo "actual start $(date -Is)"
checkone() {
  local m="$1" loc="$2" sha="$3" tag="$4"
  cd "$loc";test ! -e "$m.olean";test ! -e "$N/$tag-strict.log"
  { time timeout 150 lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean"; } >"$N/$tag-strict.log" 2>&1
  sha256sum "$m.olean"|tee "$N/$tag-raw.sha256"
  test "$(sha256sum "$m.olean"|cut -d' ' -f1)" = "$sha"
  { time timeout 120 lean -j1 -M6000 -DwarningAsError=true "Audit$m.lean"; } >"$N/$tag-audit.log" 2>&1
  python - "$N/$tag-strict.log" "$N/$tag-audit.log" <<'PY'
from pathlib import Path
import sys,re
for p in sys.argv[1:]:
 a=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",Path(p).read_text(),re.S);assert a
 for x in a: assert set(v.strip() for v in x.split(',') if v.strip())<={"propext","Classical.choice","Quot.sound"},x
PY
  { time timeout 180 leanchecker -v "$m"; } >"$N/$tag-K.log" 2>&1
  echo accepted >"$N/$tag.accepted"
  tail -3 "$N/$tag-strict.log";tail -3 "$N/$tag-audit.log";tail -3 "$N/$tag-K.log"
}
export LEAN_PATH="$N/cold-square-source:$parent"
checkone "$M" "$N/cold-square-source" b0e605b9431f50a8757557aeeddc50d7288790833e5a94a7741a9addd2f2d3cc square
export LEAN_PATH="$N/cold-final-source:$N/cold-square-source:$parent"
checkone "$F" "$N/cold-final-source" c41a793816e46354af6ddacdc327ab3dcad475df158b07205ce5031ba45636e8 shape
echo "$LEAN_PATH" >"$N/cold-physical.path"
