#!/usr/bin/env bash
set -eu
R=/workspace/scratch/2ad3bf610b58;W="$R/u4-1227";D="$W/official-initial4-on-caba90c6";base="$R/restored-h3-1227";m=OfficialH3OnActualLatestFiniteCapsAfterExactWholeOriginalInitialFourDec27
test "$(cat "$D/logs/strict.exit")" = 0
test "$(sha256sum "$D/source/$m.olean"|cut -d' ' -f1)" = 60ed93e7f840f6ced3ed33bb20db725cae9b96b6cdbcb2e29930275f7b8fea03
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$(cat "$D/physical.path")"
cd "$D/source"
exec 9>>"$base/lean.lock"
echo "one official exact/K only FIFO $(date -Is)"
flock -w 1200 -x 9 || { echo WAIT_NO_START;exit 75; }
awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo || { echo MEM_NO_START;exit 75; }
echo "actual start $(date -Is)"
set +e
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
sha256sum "$m.olean"|tee -a "$D/logs/K.log"
tail -8 "$D/logs/audit.log";tail -5 "$D/logs/K.log"
