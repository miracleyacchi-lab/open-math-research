#!/usr/bin/env python3
from pathlib import Path
import hashlib
import json

root=Path(__file__).resolve().parent
data=json.loads((root/'MANIFEST.json').read_text())
assert data['scope']=='exact saved bodies; mathematical acceptance is separate'
for row in data['files']:
    b=(root/row['path']).read_bytes()
    assert len(b)==row['bytes'],row['path']
    assert hashlib.sha256(b).hexdigest()==row['sha256'],row['path']
    assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==row['git_blob'],row['path']
print('MANIFEST_PASS',len(data['files']),'saved bodies')
