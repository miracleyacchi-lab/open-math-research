#!/usr/bin/env bash
set -euo pipefail
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
generator="$(cd -- "$(dirname -- "$0")" && pwd)/generate-third.py"
receipt="$(realpath "$1")"
segments="$(realpath "$2")"
cd "$tmp"
python "$generator" "$receipt" "$segments" --receiver 14 --wave 185
python - "$receipt" "$segments" <<'PY'
from pathlib import Path
import re,json,sys
archive=json.loads(Path(sys.argv[1]).read_text())
pack=Path(sys.argv[2]).read_text()
digits=list(map(int,re.search(r'^\|\s*⟨14,_⟩\s*=>\s*#\[([0-9,]+)\]',pack,re.M)[1].split(',')))
d=json.loads(Path('Receipt.json').read_text())
used={x for seat in d['seats'] for x in seat['raw']}
assert len(used)==512
counts=archive['owner_counts']
labels=set(range(sum(counts[:13])))
assert used<=labels and labels-used=={473}
x=473
width=archive['c']-counts[13]-counts[14]
ax=(digits[x//16]//64**(x%16)%64)%width
assert ax==0
print('exterior_labels',len(labels),'used',len(used),'unused=473, packed seat 0')
print('R14 generator arithmetic regression only; Lean NOT RUN')
PY
