#!/bin/bash
# Exact 5-declaration checked replay, prior actual no-add preflight must already PASS. 
set -euo pipefail
R=$(cd "$(dirname "$0")/../.."&&pwd)
C=$R/h3-dot-integration-candidates/fb-v3-native-bank-new-scalar-source2039-v1
I=$R/h3-dot-integration-verified; V=$R/h3-dot-base-recovery/base/v
[[ $# == 1 && ${H3_FB_V3_DEFS_REPLAY_PARENT_APPROVAL:-} == yes && ! -e "$1" ]] || exit 5
OUT=$1
(cd "$C";sha256sum -c DEF-STAGE-SOURCE.sha256 >/dev/null)
(cd "$C";sha256sum -c BANK-DEFS-REPLAY-SOURCE.sha256 >/dev/null)
PRE=$I/fb-v3-native-bank-defs-preflight-2039-v1
test "$(sha256sum "$PRE/PRECHECK-RESULT.sha256"|cut -d' ' -f1)" = 94d9634c477c41bb7bde4571af64c0bd135550a2d91039f2e32bfe743842cabe
(cd "$PRE";sha256sum -c PRECHECK-RESULT.sha256 >/dev/null;grep -Fx 'preflight_exit=0' preflight.status.txt;grep -Fx 'EXACT EXPECTED AND NORMALIZED CHOSEN SET 5' preflight.log;grep -Fx 'ALL EXPECTED EXTERNALS PRESENT 71' preflight.log;grep -Fx 'EXACT ACTUAL IMPORT PREFLIGHT ONLY, NO REPLAY OR WRITE' preflight.log)
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'Lock busy; no attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);disk=$(df --output=avail -B1 "$R"|tail -1|tr -d ' ')
[[ $mem -ge 6500000 && $disk -ge 1717986919 ]] || { echo "Resource gate mem=$mem disk=$disk";exit 5; }
mkdir "$OUT";OUT=$(cd "$OUT"&&pwd)
export R C OUT
python3 - <<'PY'
import os,json,hashlib
from pathlib import Path
R,C,O=map(Path,[os.environ[x] for x in ['R','C','OUT']]);H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
j=json.loads((C/'RAW-PROVIDERS.json').read_text());assert H(C/'RAW-PROVIDERS.json')=='ef10214663d41e2c21633d432af0c2c10266ecd6a760ddd6cd53c86279104423'
ps=[j['raw_providers'][0]]+j['accepted_base'][:6]
for x in ps:
 p=R/x['path'];m=R/x['manifest'];assert p.stat().st_size==x['bytes'] and H(p)==x['sha256'] and H(m)==x['manifest_sha256'] and x['sha256'] in m.read_text()
(O/'providers.txt').write_text(str(R/ps[0]['path'])+'\n')
assert len((C/'DEF-STAGE-SELECTED.txt').read_text().splitlines())==5
assert len((C/'DEF-STAGE-EXTERNAL.txt').read_text().splitlines())==71
assert len((C/'DEF-STAGE-BASE-EXACT.txt').read_text().splitlines())==8
PY
printf 'mem_kib=%s\ndisk_bytes=%s\ncap_mib=4000\nmode=checked-add\n' "$mem" "$disk" > "$OUT/resource-gate.txt"
cp "$C"/BuildSelectedFBV3Exact2039.lean "$C"/DEF-STAGE-*.txt "$C"/DEF-STAGE-SOURCE.sha256 "$C"/SelectedActualFBV3BankDefs2039Type.lean "$C"/BANK-DEFS-REPLAY-SOURCE.sha256 "$OUT/"
cd "$V";source env65.sh
export LEAN_PATH="$OUT:$I/selected-flexible-v4-2039-v2:$I/strong49-selected-2039-v1:$I/selected-DP29-stage-C2039-v1:$I/selected-DP29-stage-B2039-v1:$I/selected-DP29-stage-A2039-v1:$I/selected-finite-core-2039-v1:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH:$ROOT65/check65/local-objects" MIMALLOC_PURGE_DELAY=0
cd "$OUT";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M4000 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
MON="$C/../run_monitored.py"; n=SelectedActualFBV3BankDefs2039
set +e
python3 "$MON" 65 lean "${opts[@]}" --run BuildSelectedFBV3Exact2039.lean "$n" DEF-STAGE-ROOTS.txt providers.txt DEF-STAGE-IMPORTS.txt DEF-STAGE-EXTERNAL.txt DEF-STAGE-SELECTED.txt parent-approved-checked-add > strict.log 2>&1;strict=$?
kernel=not_run;ty=not_run;tyK=not_run
if [[ $strict == 0 ]];then python3 "$MON" 65 leanchecker -v "$n" > kernel.log 2>&1;kernel=$?;fi
if [[ $kernel == 0 ]];then python3 "$MON" 65 lean "${opts[@]}" -o "${n}Type.olean" "${n}Type.lean" > type.log 2>&1;ty=$?;fi
if [[ $ty == 0 ]];then python3 "$MON" 65 leanchecker -v "${n}Type" > type.kernel.log 2>&1;tyK=$?;fi
set -e
printf 'strict_exit=%s\nK_exit=%s\nexact_type_exit=%s\nexact_type_K_exit=%s\n' "$strict" "$kernel" "$ty" "$tyK" > status.txt
cat status.txt
if [[ $strict != 0 || $kernel != 0 || $ty != 0 || $tyK != 0 ]];then
 sha256sum *.txt *.log *.lean *.sha256 > BANK-DEFS-FAILED.sha256;tail -20 strict.log;exit 6
fi
grep -Fx 'EXACT EXPECTED AND NORMALIZED CHOSEN SET 5' strict.log
grep -Fx 'ALL EXPECTED EXTERNALS PRESENT 71' strict.log
grep -Fx 'ALL CHOSEN RAW VALUES CHECKED 5' strict.log
grep -Fx "MODULE SAVED $n; independent K required, no new mathematical closure." strict.log
grep -Fx "replaying $n" kernel.log
grep -Fx "replaying ${n}Type" type.kernel.log
python3 - <<'PYAX'
import re
s=open('type.log').read();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms');assert len(rows)+none==2,(len(rows),none)
for row in rows:
 names={re.sub(r'\.\{[^}]*\}$','',x.strip()) for x in row.split(',') if x.strip()}
 assert not names-{'propext','Classical.choice','Quot.sound'},names
print('Both original roots standard3; checked raw selected definitions only.')
PYAX
sha256sum *.txt *.log *.lean *.olean *.sha256 > BANK-DEFS-ACTUAL-ACCEPTED.sha256
