#!/usr/bin/env python3
"""Verify the fixed research bundle and its pinned Git inputs, without rerunning Lean."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
manifest = json.loads((HERE/'PROOF_MANIFEST.json').read_text())

def digest(data):
    return sha256(data).hexdigest()

checked_files = 0
for item in manifest['bundle_files']:
    p=HERE/item['path']
    assert p.is_file(), f"Missing bundle artifact: {p}"
    raw=p.read_bytes()
    assert digest(raw)==item['sha256'], f"Changed bundle artifact: {p}"
    assert len(raw)==item['bytes'], f"Changed artifact length: {p}"
    checked_files+=1

checked_inputs=0
for item in manifest['pinned_inputs']:
    # Deliberately read the recorded commit, not a moving root import or HEAD.
    raw=subprocess.check_output(['git','show',item['commit']+':'+item['path']],cwd=ROOT)
    assert digest(raw)==item['sha256'], f"Changed pinned input: {item['path']}"
    checked_inputs+=1

for item in manifest['executed_controls']:
    report=json.loads((HERE/item['report']).read_text())
    assert report['status']=='PASS', f"Nonpassing report: {item['report']}"
    for field, path in item.get('bound_hashes',{}).items():
        assert report[field]==digest((HERE/path).read_bytes()), f"Stale {field} in {item['report']}"

for item in manifest['independent_reviews']:
    text=(HERE/item['review']).read_text()
    expected=digest((HERE/item['paper']).read_bytes())
    assert expected in text, f"Review does not name final paper hash: {item['review']}"

result={
 'status':'PASS',
 'bundle_files_checked':checked_files,
 'pinned_inputs_checked':checked_inputs,
 'executed_control_reports_checked':len(manifest['executed_controls']),
 'independent_final_hash_reviews_checked':len(manifest['independent_reviews']),
 'proof_manifest_sha256':digest((HERE/'PROOF_MANIFEST.json').read_bytes()),
 'scope':'Artifact integrity, pinned provenance and recorded control/review consistency only; not a new Lean run or an automatic proof of geometry.',
}
(HERE/'BUNDLE_VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
