#!/usr/bin/env bash
set -euo pipefail
R=/workspace/scratch/2ad3bf610b58;B="$R/restored-h3-1227";D="$R/u4-1227/official-both-physical-modes-on-new-first33150-candidate";M=ActualH3AfterTheWholeNativeFirst33150AndBothOriginalFourthPhysicalModesEveryOtherInputUnchangedDec27
export PATH="$B/toolchain/lean-4.33.1-linux/bin:$PATH";export LEAN_PATH="$D/source:$(cat "$D/preflight/complete-physical.path")"
cd "$D/source";test ! -e "$M.olean";test ! -e "$D/logs/$M.strict.log"
exec 9>>"$B/lean.lock";echo "official actual 3df14c8d only-fourth one root warm ticket $(date -Is)"
flock -w 1200 -x 9 || { echo WAIT_NO_START;exit 75; }
awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo || { echo MEM_NO_START;exit 75; }
echo "actual official start $(date -Is)"
set +e
{ time timeout 190 lean -j1 -M6000 -DwarningAsError=true -o "$M.olean" "$M.lean"; } > "$D/logs/$M.strict.log" 2>&1
s=$?;echo "$s" > "$D/logs/$M.strict.exit";echo strict=$s;if test "$s" -ne 0;then tail -90 "$D/logs/$M.strict.log";exit "$s";fi
sha256sum "$M.olean"|tee "$D/logs/$M.raw.sha256"
{ time timeout 150 lean -j1 -M6000 -DwarningAsError=true "Audit$M.lean"; } > "$D/logs/$M.audit.log" 2>&1
s=$?;echo "$s" > "$D/logs/$M.audit.exit";echo exact=$s;if test "$s" -ne 0;then tail -70 "$D/logs/$M.audit.log";exit "$s";fi
python - "$D/logs/$M.strict.log" "$D/logs/$M.audit.log" <<'PY'
from pathlib import Path
import sys,re
for p in sys.argv[1:]:
 a=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",Path(p).read_text(),re.S);assert a
 for x in a: assert set(v.strip() for v in x.split(',') if v.strip())<={"propext","Classical.choice","Quot.sound"},x
 print(p,'standard only',len(a))
PY
s=$?;test "$s" = 0 || exit "$s"
{ time timeout 240 leanchecker -v "$M"; } > "$D/logs/$M.K.log" 2>&1
s=$?;echo "$s" > "$D/logs/$M.K.exit";echo independent=$s;if test "$s" -ne 0;then tail -70 "$D/logs/$M.K.log";exit "$s";fi
tail -7 "$D/logs/$M.strict.log";tail -7 "$D/logs/$M.audit.log";tail -5 "$D/logs/$M.K.log"
