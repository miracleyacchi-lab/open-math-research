#!/usr/bin/env bash
set -eu
R=/workspace/scratch/2ad3bf610b58;W="$R/u4-1227";D="$W/official-short2-on-parity-FC-candidate";S="$W/short2-fourth-exact-scope/cold-scope-from-remote";base="$R/restored-h3-1227";m=OfficialH3OnTheActualSharpParityFCAndBothTrueFiniteCapsWithTheWholeOriginalMiddleTwoFourthDec27
P="$R/finite-high-1227/fc16/official-sharp-parity-only-on-same-FC-v45/official-on-actual-48153838/cold"
test "$(sha256sum "$P/objects/ActualOriginalFiniteCOnlyAboveTheSharpParityFloorOnTheWholeOriginalFourthAndBothGenuineFiniteCapsDec27.olean"|cut -d' ' -f1)" = 4037580f27f21acc1686e1d94a16b5d63bb66a07cc81641525208a23b0aee0db
test "$(sha256sum "$P/source/ActualOriginalFiniteCOnlyAboveTheSharpParityFloorOnTheWholeOriginalFourthAndBothGenuineFiniteCapsDec27.lean"|cut -d' ' -f1)" = fbdfe8299ca10c1ea97b3539b659bcc0f3eb1b5e33fdb6b16928a83e6f8d55ca
test "$(cat "$S/logs/K.exit")" = 0
test "$(sha256sum "$S/source/U4OriginalShort2WholeMiddleTwoAsActualEveryScopeDec27.olean"|cut -d' ' -f1)" = c844399af248a9873c4d164e970e7b7bb5e359c770e99fc27458e0bcb2fc589a
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$(cat "$D/physical.path")"
cd "$D/source";test ! -e "$m.olean"
exec 9>>"$base/lean.lock"
echo "one official Short2 warm FIFO $(date -Is)"
flock -w 1200 -x 9 || { echo WAIT_NO_START;exit 75; }
awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo || { echo MEM_NO_START;exit 75; }
echo "actual start $(date -Is)"
set +e
{ time timeout 150 lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean"; } > "$D/logs/strict.log" 2>&1
s=$?;echo "$s" > "$D/logs/strict.exit";echo strict=$s;if test "$s" -ne 0;then tail -80 "$D/logs/strict.log";exit "$s";fi
sha256sum "$m.olean"|tee "$D/logs/raw.sha256"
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
