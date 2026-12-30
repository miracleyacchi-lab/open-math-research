#!/bin/bash
set -euo pipefail
W=$(cd "$(dirname "$0")";pwd); R=$(dirname "$(dirname "$W")"); B="$R/h3-dot-base-recovery/base"; V="$R/h3-dot-integration-verified"; F="$R/h3-dot-fa-lead"; FB="$R/h3-dot-fb-lead"; C="$R/h3-dot-fa-window"
cd "$W"; sha256sum -c RESTORED-OBJECTS.sha256
exec 9>"$R/h3-dot-lean.lock";flock -n 9
test "$(df -Pk .|awk 'NR==2{print $4}')" -ge 1677722
awk '/MemAvailable/{if($2<7500000)exit 1}' /proc/meminfo
cd "$B/v";source env65.sh
export LEAN_PATH="$W:$V/fa-r192-first-six-pure-radial-pilot-2039-v1:$V/fa-r192-prime-pure-cell-pilot-2039-v1:$F/R5-r207-RadialPureBackwardFromForwardV4Source-2039:$F/R5-r207-RadialPureSplitV4-2039:$V/fa-r192-remaining-pure-radial-b1-2039-v1:$V/fa-r192-remaining-pure-radial-b2-2039-v1:$V/fa-r192-remaining-pure-radial-b3-2039-v1:$V/fa-r192-remaining-pure-radial-b4-2039-v1:$V/fa-r192-remaining-pure-radial-valid-2039-v1:$V/fa-r192-radial-packed-pilot-2039-v1:$F:$FB:$C:$B/old/parent:$B/old/math-full:$LEAN_PATH"
cd "$W";ulimit -s 262144
test ! -e RestoreR192Audit2039.strict.log
MON="$R/h3-dot-integration-candidates/run_monitored.py"
python "$MON" 45 lean --load-dynlib="$B/v/runtime/n.so" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o RestoreR192Audit2039.olean RestoreR192Audit2039.lean > RestoreR192Audit2039.strict.log 2>&1
cat RestoreR192Audit2039.strict.log
python "$MON" 45 leanchecker -v RestoreR192Audit2039 > RestoreR192Audit2039.independent.kernel 2>&1
grep -Fx "replaying RestoreR192Audit2039" RestoreR192Audit2039.independent.kernel
python - <<'PY'
import re,pathlib
s=pathlib.Path('RestoreR192Audit2039.strict.log').read_text();assert not re.search('error:|sorryAx|Lean.ofReduceBool',s)
rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);assert len(rows)==2 and all({x.strip() for x in r.split(',')}<={'propext','Classical.choice','Quot.sound'} for r in rows)
PY
printf 'strict_exit=0\nK_exit=0\nrestored object SHA exact\n' > RestoreR192Audit2039.status.txt
sha256sum RestoreR192Audit2039.{lean,olean,strict.log,independent.kernel,status.txt} RESTORED-OBJECTS.sha256 replay-restored-r192.sh > RESTORE-AUDIT.sha256
