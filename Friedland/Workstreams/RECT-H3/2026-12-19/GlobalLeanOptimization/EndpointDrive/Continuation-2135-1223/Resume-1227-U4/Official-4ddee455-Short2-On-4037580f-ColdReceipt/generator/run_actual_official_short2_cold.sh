#!/usr/bin/env bash
set -eu
R=/workspace/scratch/2ad3bf610b58;W="$R/u4-1227";D="$W/official-short2-on-parity-FC-candidate";C="$D/cold-source-from-remote";base="$R/restored-h3-1227";m=OfficialH3OnTheActualSharpParityFCAndBothTrueFiniteCapsWithTheWholeOriginalMiddleTwoFourthDec27
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$(cat "$C/physical.path")"
cd "$C/source";test ! -e "$m.olean"
exec 9>>"$base/lean.lock"
echo "one official Short2 cold FIFO $(date -Is)"
flock -w 1200 -x 9 || { echo WAIT_NO_START;exit 75; }
awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo || { echo MEM_NO_START;exit 75; }
echo "actual start $(date -Is)"
set +e
{ time timeout 150 lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean"; } > "$C/logs/strict.log" 2>&1
s=$?;echo "$s" > "$C/logs/strict.exit";echo strict=$s;if test "$s" -ne 0;then tail -80 "$C/logs/strict.log";exit "$s";fi
sha256sum "$m.olean"|tee "$C/logs/raw.sha256"
test "$(sha256sum "$m.olean"|cut -d' ' -f1)" = 4ddee45568a48e1feb2cdddfbc7000e4745089ab94a53338bcdf127833ddbbff || exit 67
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true "Audit$m.lean"; } > "$C/logs/audit.log" 2>&1
s=$?;echo "$s" > "$C/logs/audit.exit";echo exact=$s;if test "$s" -ne 0;then tail -70 "$C/logs/audit.log";exit "$s";fi
python - "$C/logs/strict.log" "$C/logs/audit.log" <<'PY'
from pathlib import Path
import sys,re
for p in sys.argv[1:]:
 a=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",Path(p).read_text(),re.S);assert a
 for x in a:
  assert set(v.strip() for v in x.split(',') if v.strip())<={"propext","Classical.choice","Quot.sound"},x
 print(p,'standard only',len(a))
PY
s=$?;test "$s" = 0 || exit "$s"
{ time timeout 180 leanchecker -v "$m"; } > "$C/logs/K.log" 2>&1
s=$?;echo "$s" > "$C/logs/K.exit";echo independent=$s;if test "$s" -ne 0;then tail -70 "$C/logs/K.log";exit "$s";fi
tail -7 "$C/logs/strict.log";tail -7 "$C/logs/audit.log";tail -5 "$C/logs/K.log"
