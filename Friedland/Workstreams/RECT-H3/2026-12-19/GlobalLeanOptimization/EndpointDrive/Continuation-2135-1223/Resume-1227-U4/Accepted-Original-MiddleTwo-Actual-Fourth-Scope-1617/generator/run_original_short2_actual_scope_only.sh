#!/usr/bin/env bash
set -eu
R=/workspace/scratch/2ad3bf610b58;W="$R/u4-1227";D="$W/short2-fourth-exact-scope";C="$W/cold-original-short2-from-remote-exact-parents"
base="$R/restored-h3-1227";m=U4OriginalShort2WholeMiddleTwoAsActualEveryScopeDec27
test "$(cat "$C/logs/K.exit")" = 0
test "$(sha256sum "$C/source/U4MiddleTwoOriginalWholeGridDec27.olean"|cut -d' ' -f1)" = 026dcf5762c62566258f6033686a11940dae5ec7f602b549d827e57a3ac8aefa
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$(cat "$D/physical.path")"
cd "$D/source";test ! -e "$m.olean"
exec 9>>"$base/lean.lock"
echo "one original MiddleTwo exact-scope FIFO $(date -Is)"
flock -w 1200 -x 9 || { echo WAIT_NO_START;exit 75; }
awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo || { echo MEM_NO_START;exit 75; }
echo "actual start $(date -Is)"
set +e
{ time timeout 150 lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean"; } > "$D/logs/strict.log" 2>&1
s=$?;echo "$s" > "$D/logs/strict.exit";echo strict=$s;if test "$s" -ne 0;then tail -80 "$D/logs/strict.log";exit "$s";fi
sha256sum "$m.olean" | tee "$D/logs/raw.sha256"
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true "Audit$m.lean"; } > "$D/logs/audit.log" 2>&1
s=$?;echo "$s" > "$D/logs/audit.exit";echo exact=$s;if test "$s" -ne 0;then tail -70 "$D/logs/audit.log";exit "$s";fi
python - "$D/logs/strict.log" "$D/logs/audit.log" <<'PY'
from pathlib import Path
import sys,re
for p in sys.argv[1:]:
 a=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",Path(p).read_text(),re.S);assert a
 for x in a:
  assert set(v.strip() for v in x.split(',') if v.strip())<={"propext","Classical.choice","Quot.sound"},x
 print(p,'standard only',len(a))
PY
s=$?;test "$s" = 0 || exit "$s"
{ time timeout 180 leanchecker -v "$m"; } > "$D/logs/K.log" 2>&1
s=$?;echo "$s" > "$D/logs/K.exit";echo independent=$s;if test "$s" -ne 0;then tail -70 "$D/logs/K.log";exit "$s";fi
tail -7 "$D/logs/strict.log";tail -7 "$D/logs/audit.log";tail -5 "$D/logs/K.log"
