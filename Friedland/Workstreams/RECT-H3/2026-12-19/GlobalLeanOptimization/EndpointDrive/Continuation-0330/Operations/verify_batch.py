#!/usr/bin/env python3
"""Verify all files in a fetched checkpoint against its archive and inner manifest."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import tarfile
from seal_batch import name

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('archive', type=Path)
    p.add_argument('expected_sha256')
    a = p.parse_args()
    with a.archive.open('rb') as f:
        if hashlib.file_digest(f, 'sha256').hexdigest() != a.expected_sha256:
            p.error('archive digest mismatch; do not extract')
    with tarfile.open(a.archive, 'r:gz') as tar:
        members = tar.getmembers()
        paths = [m.name for m in members]
        if len(paths) != len(set(paths)) or not all(m.isfile() for m in members):
            p.error('duplicate or non-regular member')
        for path in paths:
            name(path)
        def data(n):
            return tar.extractfile(n).read()
        m = json.loads(data('BATCH.json'))
        assert m['format'] == 'lean-batch-v1'
        assert 1 <= len(m['modules']) <= 5
        assert set(paths) == {'BATCH.json', *m['sha256']}
        assert m['environment_record'] in m['sha256']
        for n,h in m['sha256'].items():
            if hashlib.sha256(data(n)).hexdigest() != h:
                p.error(f'member digest mismatch: {n}')
        for row in m['modules']:
            lines = data(row['receipt']).decode().splitlines()
            actual = [line.split(maxsplit=1) for line in lines]
            expected = [[m['sha256'][row[k]], row[k]] for k in ('source','object','strict','kernel')]
            assert actual == expected, row['receipt']
        print(f"{len(m['modules'])} original receipts; {len(m['sha256'])} files match manifest; no Lean was run")

if __name__ == '__main__':
    main()
