#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for f in log/*.accepted; do sha256sum -c --quiet "$f"; done
python - <<'PY'
import json
from pathlib import Path
lines=['module\tstrict_seconds\tstrict_KiB\tkernel_seconds\tkernel_KiB\tguard_wait_seconds\tguard_hold_seconds']
for p in sorted(Path('log').glob('*.accepted')):
 m=p.stem
 def j(s):return json.loads(Path(f'log/{m}.{s}').read_text().splitlines()[-1])
 s,k=j('strict'),j('kernel')
 times=[float(l.split('\t')[1]) for l in Path(f'log/{m}.guard.tsv').read_text().splitlines()]
 lines.append(f'{m}\t{s["wallSeconds"]}\t{s["peakChildKiB"]}\t{k["wallSeconds"]}\t{k["peakChildKiB"]}\t{times[1]-times[0]:.3f}\t{times[2]-times[1]:.3f}')
Path('ACCEPTANCE.tsv').write_text('\n'.join(lines)+'\n')
PY
find Source obj log Diagnostic -type f -print0 |sort -z |xargs -0 sha256sum > SHA256SUMS
sha256sum STATUS.md CONSTRUCTION.md RESIDUAL-INTERSECTION.md SelectedObjects.tsv ACCEPTANCE.tsv replay.sh seal.sh >>SHA256SUMS
sha256sum -c --quiet SHA256SUMS
sha256sum SHA256SUMS
cat ACCEPTANCE.tsv
