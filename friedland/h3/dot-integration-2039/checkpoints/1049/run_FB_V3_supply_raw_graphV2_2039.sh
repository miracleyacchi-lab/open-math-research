#!/bin/bash
# Exact raw dependency graph only, no proof checking or project imports.
set -euo pipefail
R=$(cd "$(dirname "$0")/../.."&&pwd)
C=$R/h3-dot-integration-candidates/fb-v3-native-bank-new-scalar-source2039-v1
V=$R/h3-dot-base-recovery/base/v
[[ $# == 3 && ${H3_FB_V3_SUPPLY_GRAPH_PARENT_APPROVAL:-} == yes && ! -e "$3" ]] || exit 5
W=$(cd "$1"&&pwd); SHA=$2; OUT=$3
[[ "$W" == "$R/"* && $SHA =~ ^[0-9a-f]{64}$ ]] || exit 5
test "$(sha256sum "$W/RAW-ONLY.sha256"|cut -d' ' -f1)" = "$SHA"
(cd "$W";sha256sum -c RAW-ONLY.sha256 >/dev/null;grep -Fx 'census_exit=0' raw.status.txt;grep -Fx 'normalization_exit=0' raw.status.txt;grep -Fx '{}' normalized-duplicates.txt)
G="$R/h3-dot-base-recovery/restore-custody/RawDPStageGraphGenerated.lean"
test "$(sha256sum "$G"|cut -d' ' -f1)" = 8743f2ed0a3c0a016f07b248843b3cdeaa51ef330483acffac02a65f045fc336
export R W
python3 - <<'PYAX'
from pathlib import Path
import os,json,hashlib
R,W=map(Path,[os.environ[x] for x in ['R','W']]); H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
J=json.loads((W/'RAW-PROVIDERS-V5.json').read_text())
assert len(J['raw_providers'])==13 and J['raw_provider_bytes']<=120*1024**2
assert (W/'raw_providers.txt').read_text().splitlines()==[str(R/x['path']) for x in J['raw_providers']]
for x in J['raw_providers']:assert H(R/x['path'])==x['sha256']
missing=set((W/'missing.txt').read_text().splitlines());hits=set()
for filename in ['FB-helper-actual-project-declaration-index.txt','FB-helper-additional-project-declaration-index.txt','finite-direct-supplemental-declaration-index.txt']:
 for l in (R/'h3-dot-base-recovery/restore-custody'/filename).open():
  if l.startswith('DECL\t') and l.strip().split('\t')[1] in missing:hits.add(l.strip().split('\t')[1])
assert not hits and not any(s.startswith('RectangularH3.') for s in missing),sorted(hits)
print('Exact project index frontier zero; standard externals pending actual preflight',len(missing))
PYAX
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'Lock busy, no run';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);disk=$(df --output=avail -B1 "$R"|tail -1|tr -d ' ')
[[ $mem -ge 5500000 && $disk -ge 1717986919 ]] || exit 5
mkdir "$OUT";OUT=$(cd "$OUT"&&pwd)
cp "$G" "$W/selected.txt" "$W/raw_providers.txt" "$OUT/"
printf 'mem_kib=%s\ndisk_bytes=%s\ncap_mib=1800\nraw_accepted_seal=%s\n' "$mem" "$disk" "$SHA" > "$OUT/resource-gate.txt"
cd "$V";source env65.sh;export MIMALLOC_PURGE_DELAY=0
cd "$OUT";set +e
python3 "$C/../run_monitored.py" 45 lean -j1 -M1800 --run RawDPStageGraphGenerated.lean selected.txt raw_providers.txt > graph.log 2>&1;rc=$?
set -e
printf 'raw_graph_exit=%s\nproof_replayed=0\n' "$rc" > status.txt
sha256sum *.txt *.lean *.log > RAW-GRAPH.sha256
[[ $rc == 0 ]] || exit 6
grep -Fx "$(printf 'COUNT\t%s' "$(wc -l < selected.txt)")" graph.log
