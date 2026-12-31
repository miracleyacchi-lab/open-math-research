#!/bin/bash
# Exact checked second128 old supply declarations. Actual import-only preflight already PASS.
set -euo pipefail
R=$(cd "$(dirname "$0")/../.."&&pwd)
C=$R/h3-dot-integration-candidates/fb-v3-native-bank-new-scalar-source2039-v1
P=$R/h3-dot-integration-candidates/fb-v3-native-bank-supply-exact-stage-plan-2039-v1
I=$R/h3-dot-integration-verified;V=$R/h3-dot-base-recovery/base/v;D=$P/stage-002
B=$I/fb-v3-native-bank-defs-actual-2039-v1
MINI=$R/h3-dot-fb-window;SC=$I/finite-scalar985-2039-v1
[[ $# == 1 && ${H3_FB_V3_SUPPLY_STAGE002_REPLAY_PARENT_APPROVAL:-} == yes && ! -e "$1" ]] || exit 5
OUT=$1
(cd "$C";sha256sum -c SUPPLY-STAGE002-PREFLIGHT-SOURCE.sha256 >/dev/null)
test "$(sha256sum "$P/PLAN.json"|cut -d' ' -f1)" = f8275bf3a4aaed2ff5537e546efbeb8d72cfbec2e2d7b2cbe9668a0ced3308a3
test "$(sha256sum "$P/SOURCE.sha256"|cut -d' ' -f1)" = e81f9ffbd7ef8c5c0706dffc83be0501ca30e968e8fbce459fe60b1318906625
(cd "$P";sha256sum -c SOURCE.sha256 >/dev/null)
(cd "$R";sha256sum -c "$D/providers.sha256" >/dev/null)
test "$(sha256sum "$B/BANK-DEFS-ACTUAL-ACCEPTED.sha256"|cut -d' ' -f1)" = 8661992fb5c6f3f9a5817d62dda7993d66a3e9502094d0196848989718a06e92
(cd "$B";sha256sum -c BANK-DEFS-ACTUAL-ACCEPTED.sha256 >/dev/null;for t in strict_exit K_exit exact_type_exit exact_type_K_exit;do grep -Fx "$t=0" status.txt;done)
test "$(sha256sum "$MINI/SelectedActualPlanMini2039.olean"|cut -d' ' -f1)" = d8c99de26e361e3dc2f3e0e033d3a254f9007630f86fcd1d0c140527270e77d3
test "$(sha256sum "$MINI/PLAN-MINI-FINAL-PASS.txt"|cut -d' ' -f1)" = c1296ab8189e33f24531f78ec8f8fe244b10bd338d42d98b9cd69b809f2a6960
test "$(sha256sum "$SC/SCALAR985-SELECTED-ACCEPTED.sha256"|cut -d' ' -f1)" = 89e08e5d2a47409af66dd09259d037ec9320ceaef67f77d6e4e30cd2527443dd
(cd "$SC";sha256sum -c SCALAR985-SELECTED-ACCEPTED.sha256 >/dev/null)
(cd "$C";sha256sum -c SUPPLY-STAGE002-ACTUAL-V2-SOURCE.sha256 >/dev/null)
PRE=$I/fb-v3-native-bank-supply-stage002-preflight-2039-v1
test "$(sha256sum "$PRE/PRECHECK-RESULT.sha256"|cut -d' ' -f1)" = a9f0c5f1f443d51b1dd6c884c7364cfa65d7b8617589e175d5cce221c26c7b61
(cd "$PRE";sha256sum -c PRECHECK-RESULT.sha256 >/dev/null;grep -Fx preflight_exit=0 preflight.status.txt;grep -Fx 'EXACT EXPECTED AND NORMALIZED CHOSEN SET 128' preflight.log;grep -Fx 'ALL EXPECTED EXTERNALS PRESENT 1488' preflight.log;grep -Fx 'EXACT ACTUAL IMPORT PREFLIGHT ONLY, NO REPLAY OR WRITE' preflight.log)
S1=$I/fb-v3-native-bank-supply-stage001-actual-2039-v1
test "$(sha256sum "$S1/STAGE001-ACTUAL-ACCEPTED.sha256"|cut -d' ' -f1)" = e33830eb487a172508594beb342f7920802cef82110b06ec3200f5335335e918
test "$(sha256sum "$S1/SelectedActualFBV3SupplyStage0012039.olean"|cut -d' ' -f1)" = 7479f3e85eba987226f649401160bfe925277c0c5878d2f82d71a38219d5cc30
(cd "$S1";sha256sum -c STAGE001-ACTUAL-ACCEPTED.sha256 >/dev/null;for t in strict_exit K_exit exact_type_exit exact_type_K_exit;do grep -Fx "$t=0" status.txt;done;grep -Fx 'ALL CHOSEN RAW VALUES CHECKED 128' strict.log)
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'Lock busy; no attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);disk=$(df --output=avail -B1 "$R"|tail -1|tr -d ' ')
[[ $mem -ge 6500000 && $disk -ge 1717986919 ]] || { echo "Resource gate mem=$mem disk=$disk";exit 5; }
cap=4000; if [[ $mem -ge 7077888 ]];then cap=4500;fi
mkdir "$OUT";OUT=$(cd "$OUT"&&pwd)
export R C D OUT
python3 - <<'PYAX'
from pathlib import Path
import os,json,hashlib
R,C,D,O=map(Path,[os.environ[x] for x in ['R','C','D','OUT']]);H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
J=json.loads((C/'RAW-PROVIDERS-V5.json').read_text());assert H(C/'RAW-PROVIDERS-V5.json')=='cb0094045d80ad5a7a048399259227e15591e11ad46270311919ef314be9f945'
for x in J['accepted_base']:
 p=R/x['path'];m=R/x['manifest'];assert p.stat().st_size==x['bytes'] and H(p)==x['sha256'] and H(m)==x['manifest_sha256'] and x['sha256'] in m.read_text()
assert len((D/'selected.txt').read_text().splitlines())==128
assert len((D/'roots.txt').read_text().splitlines())==42
assert len((D/'external.txt').read_text().splitlines())==1488
assert (D/'generated.txt').read_text()==''
(O/'providers-absolute.txt').write_text(''.join(str(R/x)+'\n' for x in (D/'providers.txt').read_text().splitlines()))
PYAX
cp "$C/BuildSelectedFBV3Exact2039.lean" "$D/"*.txt "$D/providers.sha256" "$C/SUPPLY-STAGE002-PREFLIGHT-SOURCE.sha256" "$C/SUPPLY-STAGE002-ACTUAL-V2-SOURCE.sha256" "$C/SelectedActualFBV3SupplyStage0022039Type.lean" "$OUT/"
printf 'mem_kib=%s\ndisk_bytes=%s\ncap_mib=%s\nmode=checked-add\n' "$mem" "$disk" "$cap" > "$OUT/resource-gate.txt"
cd "$V";source env65.sh
export LEAN_PATH="$OUT:$S1:$B:$MINI:$SC:$I/selected-flexible-v4-2039-v2:$I/strong49-selected-2039-v1:$I/selected-DP29-stage-C2039-v1:$I/selected-DP29-stage-B2039-v1:$I/selected-DP29-stage-A2039-v1:$I/selected-finite-core-2039-v1:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH:$ROOT65/check65/local-objects" MIMALLOC_PURGE_DELAY=0
cd "$OUT";ulimit -s 262144
n=$(cat module-name.txt);test "$n" = SelectedActualFBV3SupplyStage0022039
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
MON="$C/../run_monitored.py"
set +e
python3 "$MON" 100 lean "${opts[@]}" --run BuildSelectedFBV3Exact2039.lean "$n" roots.txt providers-absolute.txt imports.txt external.txt selected.txt parent-approved-checked-add > strict.log 2>&1;strict=$?
kernel=not_run;ty=not_run;tyK=not_run
if [[ $strict == 0 ]];then python3 "$MON" 100 leanchecker -v "$n" > kernel.log 2>&1;kernel=$?;fi
if [[ $kernel == 0 ]];then python3 "$MON" 65 lean "${opts[@]}" -o "${n}Type.olean" "${n}Type.lean" > type.log 2>&1;ty=$?;fi
if [[ $ty == 0 ]];then python3 "$MON" 65 leanchecker -v "${n}Type" > type.kernel.log 2>&1;tyK=$?;fi
set -e
printf 'strict_exit=%s\nK_exit=%s\nexact_type_exit=%s\nexact_type_K_exit=%s\n' "$strict" "$kernel" "$ty" "$tyK" > status.txt
cat status.txt
if [[ $strict != 0 || $kernel != 0 || $ty != 0 || $tyK != 0 ]];then
 sha256sum *.txt *.log *.lean *.sha256 > STAGE002-FAILED.sha256;tail -20 strict.log;exit 6
fi
grep -Fx 'EXACT EXPECTED AND NORMALIZED CHOSEN SET 128' strict.log
grep -Fx 'ALL EXPECTED EXTERNALS PRESENT 1488' strict.log
grep -Fx 'ALL CHOSEN RAW VALUES CHECKED 128' strict.log
grep -Fx "MODULE SAVED $n; independent K required, no new mathematical closure." strict.log
grep -Fx "replaying $n" kernel.log
grep -Fx "replaying ${n}Type" type.kernel.log
python3 - <<'PYAX'
import re
from pathlib import Path
s=Path('strict.log').read_text();roots=set(Path('roots.txt').read_text().splitlines());rows=re.findall(r'^AXIOMS (.*?) #(\[.*?\])$',s,re.M)
assert len(rows)==len(roots)==42,(len(rows),len(roots))
assert {n for n,_ in rows}==roots
# Builder already rejects any nonstandard axiom for EACH actual root.
for n,raw in rows:
 names={x.strip().strip('"') for x in raw[1:-1].split(',') if x.strip()}
 assert not names-{'propext','Classical.choice','Quot.sound'},(n,names)
s=Path('type.log').read_text();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms');assert len(rows)+none==2,(len(rows),none)
for row in rows:
 names={re.sub(r'\.\{[^}]*\}$','',x.strip()) for x in row.split(',') if x.strip()};assert not names-{'propext','Classical.choice','Quot.sound'},names
print('All42 roots std3 via checked raw builder, exact ratios/wide814 imported type audit std3.')
PYAX
sha256sum *.txt *.log *.lean *.olean *.sha256 > STAGE002-ACTUAL-ACCEPTED.sha256
