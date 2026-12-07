#!/usr/bin/env python3
"""Verify the archived evidence bytes and exact pinned source identities."""
from pathlib import Path
import hashlib
import json

ROOT=Path(__file__).resolve().parent

def digest(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

manifest=json.loads((ROOT/'MANIFEST.json').read_text())
for record in manifest['files']:
    p=ROOT/record['path']
    b=p.read_bytes()
    assert len(b)==record['bytes'],p
    assert hashlib.sha256(b).hexdigest()==record['sha256'],p
    assert digest(b)==record['git_blob'],p
sources=json.loads((ROOT/'SOURCE_MAP.json').read_text())
for record in sources:
    b=(ROOT/record['local']).read_bytes()
    assert digest(b)==record['git_blob'],record
print(f"PASS: {len(manifest['files'])} archived files and {len(sources)} pinned source copies; no rank computation performed.")
