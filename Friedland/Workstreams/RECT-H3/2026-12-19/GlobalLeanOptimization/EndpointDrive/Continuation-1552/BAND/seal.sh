#!/usr/bin/env bash
set -euo pipefail
S=$(cd "$(dirname "$0")" && pwd)
B=$(cd "$S/../.." && pwd)
cd "$S"
for f in log/*.accepted; do sha256sum -c --quiet "$f"; done
python3 - "$S" <<'PY'
from pathlib import Path
import json, re, sys
p=Path(sys.argv[1])
lines=['mark\tactual_label\tmodule\tstrict_s\tstrict_KiB\tindependent_s\tindependent_KiB']
for i in range(1,17):
 m=f'BandPhysicalMark{i}1552'
 if not (p/'log'/f'{m}.accepted').exists(): continue
 ss,kk=[json.loads((p/'log'/f'{m}.{phase}').read_text().splitlines()[-1]) for phase in ['strict','kernel']]
 assert ss['exit']==kk['exit']==0
 ids=[i,95+i if i<5 else i-5,m]
 for res in [ss,kk]:ids.extend([res['wallSeconds'],res['peakChildKiB']])
 lines.append('\t'.join(str(x) for x in ids))
(p/'ACCEPTED.tsv').write_text('\n'.join(lines)+'\n')
PY
find . -type f ! -name CHECKPOINT-SHA256 ! -name CHECKPOINT-CUTOFF -print0 | sort -z | xargs -0 sha256sum > CHECKPOINT-SHA256
tar --exclude CHECKPOINT-CUTOFF -czf "$B/h3-band-1552-seal.tar.gz" -C "$S/.." BAND
sha256sum "$B/h3-band-1552-seal.tar.gz" CHECKPOINT-SHA256
