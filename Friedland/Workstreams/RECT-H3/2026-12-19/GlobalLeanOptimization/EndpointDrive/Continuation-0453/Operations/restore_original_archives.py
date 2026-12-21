#!/usr/bin/env python3
"""Restore exactly the named upstream tar bytes using fixed, ordered parts.
This tool does not choose an import surface or credit new proof acceptance."""
from argparse import ArgumentParser
from collections import defaultdict
import csv
import hashlib
from pathlib import Path
import re
from urllib.parse import quote
from urllib.request import urlopen

ROOT = 'https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'
p = ArgumentParser(description=__doc__)
p.add_argument('parts', type=Path)
p.add_argument('out', type=Path)
p.add_argument('--only', required=True, help='regex for the named archive')
a = p.parse_args()
gs = defaultdict(list)
with a.parts.open() as f:
    for r in csv.DictReader(f, delimiter='\t'):
        if re.search(a.only, r['archive']):
            gs[r['archive']].append(r)
if not gs:
    p.error('no matching pinned archives')
def sha(data):
    return hashlib.sha256(data).hexdigest()
for name, rows in gs.items():
    dest = a.out/Path(name)
    if Path(name).is_absolute() or '..' in Path(name).parts:
        p.error('unsafe path')
    digest, length = rows[0]['archive_sha256'], int(rows[0]['archive_bytes'])
    if dest.is_file():
        assert sha(dest.read_bytes()) == digest and dest.stat().st_size == length
        print('already exact',name,digest,flush=True)
        continue
    out = bytearray()
    rows.sort(key=lambda r: int(r['part_index']))
    for i,r in enumerate(rows):
        assert i == int(r['part_index']) and r['archive_sha256'] == digest
        assert re.fullmatch(r'[0-9a-f]{40}',r['commit'])
        assert r['part_path'].startswith('Friedland/')
        with urlopen(ROOT+r['commit']+'/'+quote(r['part_path']), timeout=40) as f:
            b = f.read(8 * 1024 * 1024 + 1)
        assert len(b) <= 8 * 1024 * 1024
        if hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest() != r['git_blob']:
            raise ValueError('wrong part Git blob: '+r['part_path'])
        out.extend(b)
    assert len(out) == length and sha(out) == digest, name
    dest.parent.mkdir(parents=True, exist_ok=True)
    with dest.open('xb') as f:
        f.write(out)
    print('restored',name,len(out),digest,flush=True)
