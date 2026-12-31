#!/bin/bash
# Exact ACTUAL import preflight of 5 raw defs, no addDecl/writeModule. 
set -euo pipefail
R=$(cd "$(dirname "$0")/../.."&&pwd)
C=$R/h3-dot-integration-candidates/fb-v3-native-bank-new-scalar-source2039-v1
I=$R/h3-dot-integration-verified; V=$R/h3-dot-base-recovery/base/v
[[ $# == 1 && ${H3_FB_V3_DEFS_PREFLIGHT_PARENT_APPROVAL:-} == yes && ! -e "$1" ]] || exit 5
OUT=$1
(cd "$C";sha256sum -c DEF-STAGE-SOURCE.sha256 >/dev/null)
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
printf 'mem_kib=%s\ndisk_bytes=%s\ncap_mib=4000\nmode=preflight-only\n' "$mem" "$disk" > "$OUT/resource-gate.txt"
cp "$C"/BuildSelectedFBV3Exact2039.lean "$C"/DEF-STAGE-*.txt "$C"/DEF-STAGE-SOURCE.sha256 "$OUT/"
cd "$V";source env65.sh
export LEAN_PATH="$I/selected-flexible-v4-2039-v2:$I/strong49-selected-2039-v1:$I/selected-DP29-stage-C2039-v1:$I/selected-DP29-stage-B2039-v1:$I/selected-DP29-stage-A2039-v1:$I/selected-finite-core-2039-v1:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH:$ROOT65/check65/local-objects" MIMALLOC_PURGE_DELAY=0
cd "$OUT";ulimit -s 262144
set +e
python3 "$C/../run_monitored.py" 65 lean --load-dynlib="$ROOT65/runtime/n.so" -j1 -M4000 -DwarningAsError=true -Ddebug.skipKernelTC=false --run BuildSelectedFBV3Exact2039.lean SelectedActualFBV3BankDefs2039 DEF-STAGE-ROOTS.txt providers.txt DEF-STAGE-IMPORTS.txt DEF-STAGE-EXTERNAL.txt DEF-STAGE-SELECTED.txt preflight-only > preflight.log 2>&1;rc=$?
set -e
printf 'preflight_exit=%s\nactual_proof_replayed=0\n' "$rc" > preflight.status.txt
test ! -e SelectedActualFBV3BankDefs2039.olean
sha256sum *.txt *.sha256 *.lean *.log > PRECHECK-RESULT.sha256
[[ $rc == 0 ]] || { tail -25 preflight.log;exit 6; }
grep -Fx 'EXACT EXPECTED AND NORMALIZED CHOSEN SET 5' preflight.log
grep -Fx 'ALL EXPECTED EXTERNALS PRESENT 71' preflight.log
grep -Fx 'EXACT ACTUAL IMPORT PREFLIGHT ONLY, NO REPLAY OR WRITE' preflight.log
