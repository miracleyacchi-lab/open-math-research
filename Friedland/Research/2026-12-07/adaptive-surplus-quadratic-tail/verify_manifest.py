#!/usr/bin/env python3
"""Verify delivered bodies and the exact inherited source copies."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent


def digest(data):
    return dict(bytes=len(data), sha256=hashlib.sha256(data).hexdigest(),
                git_blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest())


def main():
    manifest = json.loads((ROOT/'MANIFEST.json').read_text())
    entries = manifest['files']
    actual = {str(p.relative_to(ROOT)) for p in ROOT.rglob('*') if p.is_file()
              and '__pycache__' not in p.parts and p != ROOT/'MANIFEST.json'}
    assert actual == {row['path'] for row in entries}, (actual ^ {row['path'] for row in entries})
    for row in entries:
        got = digest((ROOT/row['path']).read_bytes())
        assert all(got[key] == row[key] for key in got), row['path']
    sources = json.loads((ROOT/'SOURCE_MANIFEST.json').read_text())
    for row in sources:
        got = digest((ROOT/row['path']).read_bytes())
        assert all(got[key] == row[key] for key in got), row['path']
    print('MANIFEST_PASS',len(entries),'bodies;',len(sources),'pinned sources')


if __name__ == '__main__':
    main()
