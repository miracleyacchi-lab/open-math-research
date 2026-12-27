#!/usr/bin/env bash
set -eu
R=/workspace/scratch/2ad3bf610b58
W="$R/u4-1227"; D="$W/external-midwidth-minimal"; base="$R/restored-h3-1227"
m=U4OriginalInitialFourWholeGridDec27
test "$(cat "$W/logs/$m.strict.exit")" = 0
test "$(sha256sum "$D/$m.olean"|cut -d' ' -f1)" = 9394c76014793569c4e2532650fee06fc2c1cb1300dd93ee71f8c5402d35f768
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$(cat "$W/logs/$m.physical.path")"
verify_axioms() {
 python - "$1" <<'PY'
from pathlib import Path
import sys,re
s=Path(sys.argv[1]).read_text()
a=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",s,re.S)
assert len(a)>=4,(len(a),s)
for x in a:
 assert set(v.strip() for v in x.split(',') if v.strip()) <= {"propext","Classical.choice","Quot.sound"},x
print('all',len(a),'explicit axioms lists standard only')
PY
}
verify_axioms "$W/logs/$m.strict.log"
cd "$D"
exec 9>>"$base/lean.lock"
echo "one FIFO only audit/K (strict already accepted): $(date -Is)"
flock -w 1200 -x 9 || { echo WAIT_TIMEOUT_NOT_STARTED;exit 75; }
awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo || { echo MEMORY_NOT_STARTED;exit 75; }
echo "actual audit start $(date -Is)"
set +e
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true "Audit$m.lean"; } > "$W/logs/$m.audit.log" 2>&1
s=$?;echo "$s" > "$W/logs/$m.audit.exit"; echo exact=$s
if test "$s" -ne 0;then tail -60 "$W/logs/$m.audit.log";exit "$s";fi
verify_axioms "$W/logs/$m.audit.log" || exit 66
{ time timeout 150 leanchecker -v "$m"; } > "$W/logs/$m.K.log" 2>&1
s=$?;echo "$s" > "$W/logs/$m.K.exit";echo independent=$s
if test "$s" -ne 0;then tail -60 "$W/logs/$m.K.log";exit "$s";fi
sha256sum "$m.olean"|tee -a "$W/logs/$m.K.log"
tail -20 "$W/logs/$m.audit.log"
tail -5 "$W/logs/$m.K.log"
