#!/usr/bin/env python3
"""Restore exact archived generated Lean text into a separate directory."""
import hashlib
import json
import pathlib
import shutil
import sys
import tarfile
import tempfile

root=pathlib.Path(__file__).resolve().parent
dst=pathlib.Path(sys.argv[1]).resolve()
if dst.exists():
    raise SystemExit("Choose a destination that does not exist.")
parts=json.loads((root/'Generated/PARTS.json').read_text())
entries=json.loads((root/'INVENTORY.json').read_text())
want={x['archive_member']:x for x in entries if x['disposition']=='packed-literal-source'}
def safe(p):
    q=pathlib.PurePosixPath(p)
    return not q.is_absolute() and '..' not in q.parts and len(q.parts)==2 and q.suffix=='.lean'
with tempfile.TemporaryDirectory(prefix='lean-archive-') as work:
    w=pathlib.Path(work)
    compressed=w/'lean-src.tar.xz'
    with compressed.open('xb') as out:
        for part in parts:
            name=part['file']
            if pathlib.PurePath(name).name != name:
                raise SystemExit('Unsafe part name')
            b=(root/'Generated'/name).read_bytes()
            if len(b)!=part['size'] or hashlib.sha256(b).hexdigest()!=part['sha256']:
                raise SystemExit('Archive block mismatch: '+name)
            out.write(b)
    actual=set()
    ext=w/'source'
    with tarfile.open(compressed,'r:xz') as tar:
        for item in tar:
            if not item.isfile() or item.name not in want or not safe(item.name) or item.name in actual:
                raise SystemExit('Unlisted or unsafe source: '+item.name)
            b=tar.extractfile(item).read()
            if hashlib.sha256(b).hexdigest()!=want[item.name]['sha256']:
                raise SystemExit('Lean source hash mismatch: '+item.name)
            path=ext/item.name
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_bytes(b)
            actual.add(item.name)
    if actual!=set(want):
        raise SystemExit('Missing sources')
    shutil.copytree(ext,dst)
print(f'{len(actual)} Lean source files restored exactly.')
