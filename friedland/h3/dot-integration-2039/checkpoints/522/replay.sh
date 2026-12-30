#!/bin/bash
set -euo pipefail
W=$(cd "$(dirname "$0")";pwd);R=$(cd "$W/../..";pwd);V="$R/h3-dot-base-recovery/base/v";F="$R/h3-dot-fb-lead";Q="$R/h3-dot-fa-window";C="$R/h3-dot-integration-candidates"
python3 - "$W" <<'PY'
from pathlib import Path
import json,hashlib,sys
p=Path(sys.argv[1]);a=json.loads((p/'RESTORED-MEMBERS.json').read_text());assert len(a)>0
for x in a:assert hashlib.sha256((p/x['member']).read_bytes()).hexdigest()==x['sha256']
print('restored archive members exact',len(a))
PY
for mod in QRLocalPairBasicReadsV3_2039;do (cd "$Q/qr-local-template-2039-v3";sha256sum -c "$mod.ACCEPTED.sha256" >/dev/null;sha256sum -c "$mod.checksums" >/dev/null);done
(cd "$Q/qr-local-template-2039-v2";sha256sum -c QRLocalOriginalTemplate2039.ACCEPTED.sha256 >/dev/null)
(cd "$F";sha256sum -c QRLocalIntegerFactorsV2_2039.checksums >/dev/null;sha256sum -c QRLocalWitnessFromProjectedV3_2039.checksums >/dev/null)
exec 9>"$R/h3-dot-lean.lock";flock -n 9;[[ $(awk '/MemAvailable/{print $2}' /proc/meminfo) -ge 6500000 ]];[[ $(df -Pk "$W"|awk 'NR==2{print $4}') -ge 1677722 ]]
cd "$V";source env65.sh
export LEAN_PATH="$W:$W/part0:$W/part1:$W/part2:$W/part3:$W/part4:$Q/qr-local-template-2039-v3:$Q/qr-local-template-2039-v2:$Q/qr-shared-reindex-2039-v1:$Q/qr-group-generic-2039-v5:$Q/qr-group-generic-2039-v7:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";[[ ! -e RestoredQRPhysicalChainAudit2039.strict.log ]];lean --deps RestoredQRPhysicalChainAudit2039.lean > restored-imports.txt
# The resolved imported modules must be the *separate restored objects*.
for p in part0/QRFixedKey12GenericV2_2039.olean part4/QRLayoutSampleLiftV5_2039.olean;do grep -F "$W/$p" restored-imports.txt;done
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M4000 -DwarningAsError=true -Ddebug.skipKernelTC=false)
python3 "$C/run_monitored.py" 40 lean "${opts[@]}" -o RestoredQRPhysicalChainAudit2039.olean RestoredQRPhysicalChainAudit2039.lean > RestoredQRPhysicalChainAudit2039.strict.log 2>&1
python3 "$C/run_monitored.py" 40 leanchecker -v RestoredQRPhysicalChainAudit2039 > RestoredQRPhysicalChainAudit2039.kernel.log 2>&1
grep -Fx 'replaying RestoredQRPhysicalChainAudit2039' RestoredQRPhysicalChainAudit2039.kernel.log
python3 - <<'PY'
import re
s=open('RestoredQRPhysicalChainAudit2039.strict.log').read();r=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);assert len(r)==4 and all(set(map(str.strip,x.split(',')))<={'propext','Classical.choice','Quot.sound'} for x in r)
PY
sha256sum RESTORED-MEMBERS.json restored-imports.txt RestoredQRPhysicalChainAudit2039.* > RESTORE-QR-ACTUAL.sha256
echo 'Actual restored imports/type/axioms/K passed; fixed base reused, not complete offline restore.'
