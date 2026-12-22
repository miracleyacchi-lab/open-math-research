"""Fail closed if any selected standard compiled dependency differs."""
from hashlib import file_digest
from pathlib import Path
import csv
import gzip
import os
import re
import sys

roots = [Path(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
roots += [Path(sys.argv[2])]
with gzip.open(sys.argv[1], mode="rt", newline="") as manifest:
    rows = list(csv.DictReader(manifest, delimiter='\t'))
if not rows:
    raise SystemExit('empty pinned dependency closure')
for row in rows:
    m, suffix = row['module'], row['object_suffix']
    if not re.fullmatch(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*', m):
        raise SystemExit(f'bad module {m!r}')
    if suffix not in ('.olean', '.olean.private', '.olean.server'):
        raise SystemExit(f'bad suffix {suffix!r}')
    ref = Path(m.replace('.', '/'))
    # Resolve the base object first, then use the same directory for its companion.
    base = next((root/(str(ref)+'.olean') for root in roots
                 if (root/(str(ref)+'.olean')).is_file()), None)
    if base is None:
        raise SystemExit(f'missing object {m}')
    p = base.with_name(ref.name + suffix)
    if not p.is_file() or p.stat().st_size != int(row['bytes']):
        raise SystemExit(f'missing object variant or size mismatch for {m}{suffix}')
    with p.open('rb') as f:
        h = file_digest(f,'sha256').hexdigest()
    if h != row['sha256']:
        raise SystemExit(f'object SHA mismatch for {m}{suffix}')
print(f'pinned dependency objects verified={len(rows)}')
