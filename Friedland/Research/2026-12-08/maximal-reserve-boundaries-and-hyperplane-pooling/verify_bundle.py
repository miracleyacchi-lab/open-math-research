"""Verify supplied bytes and review targets; this is not a theorem checker."""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

def main():
    manifest = json.loads((HERE/'MANIFEST.json').read_text())
    for item in manifest['files']:
        data = (HERE/item['path']).read_bytes()
        assert len(data) == item['bytes'], item['path']
        assert sha256(data) == item['sha256'], item['path']
        assert git_blob(data) == item['git_blob'], item['path']
    sources = json.loads((HERE/'SOURCE_MANIFEST.json').read_text())
    for item in sources:
        data = (HERE/item['local']).read_bytes()
        assert git_blob(data) == item['git_blob'], item['local']
        assert sha256(data) == item['sha256'], item['local']
    for item in manifest['review_targets']:
        assert sha256((HERE/item['target']).read_bytes()) == item['sha256'], item['target']
        for review in item['reviews']:
            assert item['sha256'] in (HERE/review).read_text(), review
    combined = (HERE/'PROOF.md').read_bytes()
    for item in manifest['verbatim_components']:
        begin = f'<!-- BEGIN VERBATIM {item["path"]} -->\n'.encode()
        end = f'\n<!-- END VERBATIM {item["path"]} -->'.encode()
        assert combined.count(begin) == 1 and combined.count(end) == 1, item['path']
        data = combined.split(begin, 1)[1].split(end, 1)[0]
        assert data == (HERE/item['path']).read_bytes(), item['path']
        assert sha256(data) == item['sha256'], item['path']
    print(json.dumps({'status':'PASS','files':len(manifest['files']),
                      'source_copies':len(sources),'review_targets':len(manifest['review_targets']),
                      'verbatim_components':len(manifest['verbatim_components']),
                      'scope':'File integrity and evidence identity, not mathematical or Lean verification'},indent=2))

if __name__=='__main__':
    main()
