#!/usr/bin/env python3
"""Seal 1–5 already accepted Lean modules. Never runs or blesses Lean."""
import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import tarfile

def digest(blob):
    return hashlib.sha256(blob).hexdigest()

def name(s):
    p = PurePosixPath(s)
    if p.is_absolute() or '..' in p.parts or not p.parts or str(p) != s:
        raise ValueError(f'not a canonical relative path: {s}')
    return p

def import_snapshot(root, rel):
    n = name(rel)
    p = root.joinpath(*n.parts)
    if p.resolve(strict=True) != p or not p.is_file():
        raise ValueError(f'not a direct regular file: {rel}')
    return p.read_bytes()

def add(tar, n, b):
    m = tarfile.TarInfo(n)
    m.size = len(b)
    m.mode = 0o644
    tar.addfile(m, io.BytesIO(b))

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root', required=True, type=Path)
    p.add_argument('--environment-record', required=True, help='Relative path; pinned toolchain/dependency SHA and verification limits')
    p.add_argument('--out', required=True, type=Path)
    p.add_argument('receipt', nargs='+', help='Relative .accepted files, each with exact source, object, strict, kernel SHA-256')
    arg = p.parse_args()
    if not 1 <= len(arg.receipt) <= 5 or len(set(arg.receipt)) != len(arg.receipt):
        p.error('choose 1–5 distinct receipts')
    root = arg.root.resolve(strict=True)
    env = import_snapshot(root, arg.environment_record)
    if not env.strip():
        p.error('environment record is empty')
    files = {arg.environment_record: env}
    rows = []
    for receipt in arg.receipt:
        if not receipt.endswith('.accepted'):
            p.error('receipt name must end in .accepted')
        raw = import_snapshot(root, receipt)
        lines = raw.decode('utf-8').splitlines()
        if len(lines) != 4:
            raise ValueError(f'{receipt}: must pin exactly four artifact entries')
        paths = []
        for line in lines:
            h, rel = line.split(maxsplit=1)
            if not re.fullmatch(r'[a-f0-9]{64}', h):
                raise ValueError(f'{receipt}: bad SHA-256')
            b = import_snapshot(root, rel)
            if digest(b) != h:
                raise ValueError(f'{receipt}: SHA-256 mismatch: {rel}')
            paths.append(rel)
            files[rel] = b
        if (len(set(paths)) != 4 or not paths[0].endswith('.lean')
            or not paths[1].endswith('.olean')):
            raise ValueError(f'{receipt}: bad artifact roles')
        files[receipt] = raw
        rows.append(dict(zip(['source','object','strict','kernel'], paths), receipt=receipt))
    if 'BATCH.json' in files:
        raise ValueError('reserved manifest name')
    manifest = {'format': 'lean-batch-v1', 'classification': 'copies of existing receipts, not a new check',
                'environment_record': arg.environment_record, 'modules': rows,
                'sha256': {k: digest(b) for k,b in sorted(files.items())}}
    arg.out.parent.mkdir(parents=True, exist_ok=True)
    with arg.out.open('xb') as out, gzip.GzipFile(fileobj=out, mode='wb', filename='', mtime=0) as zipped:
        with tarfile.open(mode='w', fileobj=zipped) as tar:
            add(tar, 'BATCH.json', (json.dumps(manifest, indent=2, ensure_ascii=False)+'\n').encode())
            for path, data in sorted(files.items()):
                add(tar, path, data)
    print(f'{digest(arg.out.read_bytes())}  {arg.out}')

if __name__ == '__main__':
    main()
