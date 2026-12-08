"""Verify the saved dependency/review locks and exact bytes, not truth."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

def read(name):
    return json.loads((ROOT/name).read_text())

def main():
    rows=read('MANIFEST.json')['files']
    expected={r['path'] for r in rows}|{'MANIFEST.json'}
    actual={p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*')
            if p.is_file() and '__pycache__' not in p.parts}
    assert actual==expected,(actual-expected,expected-actual)
    for r in rows:
        b=(ROOT/r['path']).read_bytes()
        assert len(b)==r['bytes'] and sha(b)==r['sha256'] and blob(b)==r['git_blob'],r['path']
    sources=read('SOURCE_MANIFEST.json')
    for r in sources:
        b=(ROOT/r['local']).read_bytes()
        assert sha(b)==r['sha256'] and blob(b)==r['git_blob'],r['local']
        assert r['repository'] and r['source_commit'] and r['repository_path']
    proof=(ROOT/'PROOF.md').read_bytes()
    components=read('PROOF_COMPONENTS.json')
    for r in components:
        start=('<!-- BEGIN ROUND4 COMPONENT: '+r['path']+' -->\n').encode()
        end=('<!-- END ROUND4 COMPONENT: '+r['path']+' -->\n').encode()
        assert proof.count(start)==proof.count(end)==1
        content=proof.split(start)[1].split(end)[0]
        assert content==(ROOT/r['path']).read_bytes() and sha(content)==r['sha256']
    locks=read('REVIEW_LOCKS.json')
    for r in locks:
        assert sha((ROOT/r['target']).read_bytes())==r['sha256'],r['target']
        for review in r['reviews']:
            assert r['sha256'] in (ROOT/review).read_text(),review
    ferrers=read('ferrers/LINEAR_SURPLUS_CHECKS.json')
    assert ferrers['status']=='PASS'
    tail=read('root/LINEAR_TAIL_CHECKS.json')
    assert tail['status']=='PASS' and tail['formal_lean_verified'] is False
    nu3=read('nu3/GEOMETRIC_PAIRED_CHECKS.json')
    for name,digest in nu3['proof_sha256'].items():
        assert sha((ROOT/'nu3'/name).read_bytes())==digest
    mixed=read('mixed/ATTAINABLE_JET_CHECKS.json')
    for name,digest in mixed['sources'].items():
        assert sha((ROOT/'mixed'/name).read_bytes())==digest
    for r in read('mixed/SOURCE_PROVENANCE.json')['frozen_inputs']:
        relative=r['path'].removeprefix('round3/')
        assert sha((ROOT/'baseline'/relative).read_bytes())==r['sha256']
    for r in read('mixed/SOURCE_PROVENANCE.json')['outputs']:
        relative=r['path'].removeprefix('round4/')
        assert sha((ROOT/relative).read_bytes())==r['sha256']
    subprocess.run([sys.executable,str(ROOT/'baseline/verify_bundle.py')],check=True)
    print(json.dumps(dict(status='PASS',manifest_files=len(rows),
                         files_including_manifest=len(rows)+1,
                         exact_source_copies=len(sources),
                         verbatim_components=len(components),
                         reviewed_targets=len(locks),baseline_files=187)))

if __name__=='__main__':
    main()
