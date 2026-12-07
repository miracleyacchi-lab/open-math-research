#!/usr/bin/env python3
"""Verify every archived body, exact dependency copy, and component manifest."""
from pathlib import Path
import hashlib,json

ROOT=Path(__file__).resolve().parent

def check(path,entry):
    raw=path.read_bytes()
    if 'bytes' in entry:
        assert len(raw)==entry['bytes'],str(path)
    if 'sha256' in entry:
        assert hashlib.sha256(raw).hexdigest()==entry['sha256'],str(path)
    if 'git_blob' in entry:
        blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
        assert blob==entry['git_blob'],str(path)

manifest=json.loads((ROOT/'MANIFEST.json').read_text())
entries=manifest['files']
expected={e['path'] for e in entries}
actual={p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p.name!='MANIFEST.json'}
# Component files named MANIFEST.json are archived too; only the root excludes itself.
actual |= {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('MANIFEST.json') if p.parent!=ROOT}
assert actual==expected,dict(missing=sorted(expected-actual),extra=sorted(actual-expected))
for e in entries:check(ROOT/e['path'],e)
sources=json.loads((ROOT/'SOURCE_MANIFEST.json').read_text())
for e in sources:check(ROOT/e['path'],e)
components=['geometry/MANIFEST.json','audit/FINAL_AUDIT_MANIFEST.json','audit/A1MOD4_MANIFEST.json']
counts={}
for component in components:
    path=ROOT/component
    content=json.loads(path.read_text())
    for e in content:check(path.parent/e['path'],e)
    counts[component]=len(content)
print(json.dumps(dict(status='PASS',archived_bodies=len(entries),source_copies=len(sources),component_manifests=counts,total_bytes=sum(e['bytes'] for e in entries)),indent=2))
