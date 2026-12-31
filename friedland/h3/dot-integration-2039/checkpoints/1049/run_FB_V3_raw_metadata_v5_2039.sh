#!/bin/bash
# Explicit parent-approved metadata only, no project import, no addDecl/writeModule.
set -euo pipefail
R=$(cd "$(dirname "$0")/../.." && pwd)
C=$R/h3-dot-integration-candidates/fb-v3-native-bank-new-scalar-source2039-v1
V=$R/h3-dot-base-recovery/base/v
[[ $# == 1 && ${H3_V3_RAW_METADATA_V5_PARENT_APPROVAL:-} == yes && ! -e "$1" ]] || exit 5
OUT=$1
test "$(sha256sum "$C/RAW-PROVIDERS-V5.json"|cut -d' ' -f1)" = cb0094045d80ad5a7a048399259227e15591e11ad46270311919ef314be9f945
test "$(sha256sum "$C/../RawPrivateNormalizeNames2039V2.lean"|cut -d' ' -f1)" = f77f3c9454cc3f2fbe597e9dbe877211f311e84c7b88c8a9fafc508dc562f094
PRE=$R/h3-dot-integration-verified/fb-v3-native-bank-raw-metadata-2039-v1
test "$(sha256sum "$PRE/RAW-ONLY.sha256"|cut -d' ' -f1)" = 4767e3bc8a62857b51564aa82cdf7033d56262225a6778e2edaecd9fa8301570
(cd "$PRE";sha256sum -c RAW-ONLY.sha256 >/dev/null;grep -Fx 'root_raw_exit=0' raw.status.txt;grep -Fx 'census_exit=0' raw.status.txt)
test "$(sha256sum "$C/../RawSelectedDeclWithAcceptedBase.lean"|cut -d' ' -f1)" = f82486420246a474320de1075d1d914109efd9a323b61cf6b24732b18d389927
test "$(sha256sum "$V/env65.sh"|cut -d' ' -f1)" = 718e7f3599a70e7e607a3cd5a37194b5438afffccf541373fbb3854a3340be64
PRE2=$R/h3-dot-integration-verified/fb-v3-native-bank-raw-metadata-2039-v2
test "$(sha256sum "$PRE2/RAW-ONLY.sha256"|cut -d' ' -f1)" = 440326e16274ef7eca99bbcb3c60933d4264467ddd45346c44014a9aeced96b7
(cd "$PRE2";sha256sum -c RAW-ONLY.sha256 >/dev/null;grep -Fx 'census_exit=0' raw.status.txt;grep -Fx 'normalization_exit=1' raw.status.txt;test "$(wc -l < selected.txt)" = 394)
PRE3=$R/h3-dot-integration-verified/fb-v3-native-bank-raw-metadata-2039-v3
test "$(sha256sum "$PRE3/RAW-ONLY.sha256"|cut -d' ' -f1)" = 3b3b119cbe75904d9d24933f617d1eaadfaec7190a5ed67558c9118a8062ef3b
(cd "$PRE3";sha256sum -c RAW-ONLY.sha256 >/dev/null;grep -Fx 'census_exit=0' raw.status.txt;grep -Fx 'normalization_exit=0' raw.status.txt;test "$(wc -l < selected.txt)" = 423;grep -Fx '{}' normalized-duplicates.txt)
PRE4=$R/h3-dot-integration-verified/fb-v3-native-bank-raw-metadata-2039-v4
test "$(sha256sum "$PRE4/RAW-ONLY.sha256"|cut -d' ' -f1)" = 53ca40420af5ea9cecdb477973db36821e2d62b157fcc6beb27352349d2e5d71
(cd "$PRE4";sha256sum -c RAW-ONLY.sha256 >/dev/null;grep -Fx 'census_exit=0' raw.status.txt;grep -Fx 'normalization_exit=0' raw.status.txt;test "$(wc -l < selected.txt)" = 427;grep -Fx '{}' normalized-duplicates.txt)
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'Lock busy, no metadata attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
disk=$(df --output=avail -B1 "$R"|tail -1|tr -d ' ')
[[ $mem -ge 5500000 && $disk -ge 1717986919 ]] || { echo "Resource gate mem=$mem disk=$disk";exit 5; }
mkdir "$OUT";OUT=$(cd "$OUT"&&pwd)
export R C OUT
python3 - <<'PY'
from pathlib import Path
import os,json,hashlib
R,C,O=map(Path,[os.environ[x] for x in ['R','C','OUT']])
j=json.loads((C/'RAW-PROVIDERS-V5.json').read_text());H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert H(C/'ROOTS.txt')==j['roots_sha256'];assert len(j['raw_providers'])==13 and len(j['accepted_base'])==8
assert sum(x['bytes'] for x in j['raw_providers'])==j['raw_provider_bytes']<=j['provider_byte_cap']
for field in ['raw_providers','accepted_base']:
 for x in j[field]:
  p=R/x['path'];m=R/x['manifest']; assert p.resolve().is_relative_to(R) and m.resolve().is_relative_to(R)
  assert p.stat().st_size==x['bytes'] and H(p)==x['sha256'] and H(m)==x['manifest_sha256'] and x['sha256'] in m.read_text()
 (O/(field+'.txt')).write_text('\n'.join(str(R/x['path']) for x in j[field])+'\n')
(O/'ROOTS.txt').write_bytes((C/'ROOTS.txt').read_bytes())
print('PINNED metadata objects',j['raw_provider_bytes'],j['accepted_base_bytes'])
PY
printf 'mem_kib=%s\ndisk_bytes=%s\ncap_mib=2200\nraw_cap_mib=120\nproject_imports=0\naddDecl=0\n' "$mem" "$disk" > "$OUT/resource-gate.txt"
cp "$C/RAW-PROVIDERS-V5.json" "$C/../RawPrivateNormalizeNames2039V2.lean" "$C/../RawSelectedDeclWithAcceptedBase.lean" "$OUT/"
mapfile -t ps < "$OUT/raw_providers.txt"
cd "$V";source env65.sh
export MIMALLOC_PURGE_DELAY=0
cd "$OUT"
set +e
python3 "$C/../run_monitored.py" 60 lean -j1 -M2200 --run RawSelectedDeclWithAcceptedBase.lean ROOTS.txt raw_providers.txt accepted_base.txt > raw-census.log 2>&1;ct=$?
rt=prior_accepted_metadata
set -e
printf 'root_raw_exit=%s\ncensus_exit=%s\nmath_acceptance=none\n' "$rt" "$ct" > raw.status.txt
cat raw.status.txt
if [[ $ct == 0 ]];then python3 - <<'PY'
from pathlib import Path
from collections import Counter
s=Path('raw-census.log').read_text().splitlines();C=Counter(x.split('\t')[0] for x in s)
assert C['ROOT']==6 and C['TOTAL VISITED']==1
for key in ['SELECTED','ACCEPTED_BASE','MISSING']:
 rows=[x.split('\t')[1] for x in s if x.startswith(key+'\t')]
 Path(key.lower()+'.txt').write_text('\n'.join(rows)+'\n')
print(dict(C))
PY
fi
sha256sum ./*.txt ./*.json ./*.lean ./*.log > RAW-ONLY.sha256
[[ $ct == 0 ]] || exit 6
set +e
python3 "$C/../run_monitored.py" 20 lean -j1 -M1024 --run RawPrivateNormalizeNames2039V2.lean selected.txt > normalized.log 2>&1;norm=$?
set -e
printf 'normalization_exit=%s\n' "$norm" >> raw.status.txt
[[ $norm == 0 ]]||{ sha256sum ./*.txt ./*.json ./*.lean ./*.log > RAW-ONLY.sha256;exit 6; }
python3 - <<'PY2'
from pathlib import Path
from collections import defaultdict
d=defaultdict(list)
for l in Path('normalized.log').read_text().splitlines():
 if '\t' not in l:continue
 a,b=l.split('\t');d[b].append(a)
assert sum(map(len,d.values()))==len(Path('selected.txt').read_text().splitlines())
dups={k:v for k,v in d.items() if len(v)>1};print('Actual normalized duplicate groups',dups)
Path('normalized-duplicates.txt').write_text(repr(dups)+'\n')
PY2
sha256sum ./*.txt ./*.json ./*.lean ./*.log > RAW-ONLY.sha256
