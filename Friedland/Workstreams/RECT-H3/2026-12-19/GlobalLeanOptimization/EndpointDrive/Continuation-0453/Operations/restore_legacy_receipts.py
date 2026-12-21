#!/usr/bin/env python3
"""Restore selected historic paired objects; never run Lean or replace bytes.
A TSV row pins one archive, source, olean and original receipt. Archives use
explicit immutable part URLs; no discovery by newest matching filename.
"""
import argparse
import csv
import hashlib
import io
import re
import tarfile
from collections import defaultdict
from pathlib import Path
from urllib.request import urlopen

def sha(data):
    return hashlib.sha256(data).hexdigest()

def put(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.is_symlink():
        raise ValueError(f'refusing symlink: {path}')
    if path.exists():
        if path.read_bytes() != data:
            raise ValueError(f'conflicting bytes: {path}')
    else:
        with path.open('xb') as f:
            f.write(data)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('pins', type=Path)
    p.add_argument('destination', type=Path)
    p.add_argument('--cache', type=Path, help='Read previously downloaded whole archives from here first')
    a = p.parse_args()
    groups = defaultdict(list)
    with a.pins.open() as f:
        for r in csv.DictReader(f, delimiter='\t'):
            if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', r['module']):
                raise ValueError(r)
            groups[r['archive_sha256'], r['archive_name'], r['parts']].append(r)
    for (digest, name, pn), rows in groups.items():
        assert re.fullmatch(r'[0-9a-f]{64}', digest) and Path(name).name == name
        candidates = list(a.cache.rglob(name)) if a.cache else []
        data = next((data for q in candidates if sha(data := q.read_bytes()) == digest), None)
        if data is None:
            parts = pn.split(';')
            assert all(re.fullmatch(r'https://raw\.githubusercontent\.com/miracleyacchi-lab/open-math-research/[0-9a-f]{40}/Friedland/[^\s?#]+', u) for u in parts)
            data_parts = []
            for u in parts:
                with urlopen(u, timeout=40) as r:
                    b = r.read(8 * 1024 * 1024 + 1)
                assert len(b) <= 8 * 1024 * 1024
                data_parts.append(b)
            data = b''.join(data_parts)
        assert sha(data) == digest, name
        with tarfile.open(fileobj=io.BytesIO(data), mode='r:gz') as t:
            def get(member):
                m = t.getmember(member)
                if not m.isfile() or m.size > 16 * 1024 * 1024:
                    raise ValueError(member)
                return t.extractfile(m).read()
            for r in rows:
                m = r['module']
                module_dir = a.destination/'receipts'/m
                receipt = get(r['receipt_member'])
                assert sha(receipt) == r['receipt_sha256']
                orig = get(r['accepted_member'])
                assert sha(orig) == r['accepted_sha256']
                assert orig.decode().split()[0] == r['source_sha256']
                expected = {}
                for line in receipt.decode().splitlines():
                    h, q = line.split(maxsplit=1)
                    n = Path(q).name
                    assert re.fullmatch(r'[0-9a-f]{64}', h) and n not in expected
                    expected[n] = h
                files = {}
                for key in ('source','object','strict','kernel'):
                    member = r[key+'_member']
                    n = Path(member).name
                    b = get(member)
                    assert sha(b) == expected[n], (m, key)
                    if key in ('source','object'):
                        assert sha(b) == r[key+'_sha256']
                    files[key] = (n, b)
                for key, (n, b) in files.items():
                    if key == 'object':
                        put(a.destination/'obj'/n, b)
                    put(module_dir/n, b)
                put(module_dir/'original.SHA256', receipt)
                put(module_dir/(m+'.accepted'), orig)
                print(m, digest, r['object_sha256'], sep='\t')
if __name__ == '__main__':
    main()
