#!/usr/bin/env python3
"""Verify the immutable research bundle and its pinned source copies."""
from pathlib import Path
from hashlib import sha256, sha1
import json

ROOT = Path(__file__).resolve().parent


def blob(data):
    return sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()


def main():
    manifest=json.loads((ROOT/'MANIFEST.json').read_text())
    for item in manifest['files']:
        data=(ROOT/item['path']).read_bytes()
        assert len(data)==item['bytes'], item['path']
        assert sha256(data).hexdigest()==item['sha256'], item['path']
        assert blob(data)==item['git_blob'], item['path']
    sources=json.loads((ROOT/'SOURCE_MANIFEST.json').read_text())
    for item in sources['files']:
        data=(ROOT/item['path']).read_bytes()
        assert sha256(data).hexdigest()==item['sha256'], item['path']
        assert blob(data)==item['git_blob'], item['path']
    proof_hash=sha256((ROOT/'PROOF.md').read_bytes()).hexdigest()
    for path in ['core/FINAL_COMBINED_REVIEW.md',
                 'arithmetic/FINAL_ARITHMETIC_AND_SCOPE_AUDIT.md',
                 'interpolation/FINAL_INDEPENDENT_REVIEW.md']:
        assert proof_hash in (ROOT/path).read_text(),path
    assert proof_hash==manifest['reviewed_proof_sha256']
    assert manifest['original_parent_status']=='OPEN'
    assert manifest['formal_lean_verified'] is False
    print('MANIFEST_PASS',len(manifest['files']),'bodies;',len(sources['files']),'source copies; 3 reviewed proof snapshots')


if __name__=='__main__':
    main()
