#!/usr/bin/env python3
"""Verify every delivered manifest body, including fixed source copies."""
from pathlib import Path
import hashlib
import json

root=Path(__file__).resolve().parent
manifest=json.loads((root/'MANIFEST.json').read_text())
for item in manifest['files']:
    data=(root/item['path']).read_bytes()
    assert len(data)==item['bytes'],item['path']
    assert hashlib.sha256(data).hexdigest()==item['sha256'],item['path']
    blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
    assert blob==item['git_blob'],item['path']
print('MANIFEST_PASS',len(manifest['files']))
