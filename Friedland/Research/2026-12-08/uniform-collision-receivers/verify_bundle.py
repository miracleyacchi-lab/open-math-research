#!/usr/bin/env python3
"""Check this bundle's recorded bytes, pinned sources, and audit interfaces.

This is an integrity check. It neither replays Lean nor replaces the
mathematical proofs or the modular-elimination certificate generators.
"""
from __future__ import annotations

import hashlib
import json
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = Path(subprocess.check_output(['git','rev-parse','--show-toplevel'],
                                    cwd=HERE,text=True).strip())


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check_ci(record_path: str, expected_fingerprint: str) -> dict:
    ci = json.loads((HERE / record_path).read_text())
    assert ci['status'] == 'PASS'
    assert ci['ci']['status'] == 'completed'
    assert ci['ci']['conclusion'] == 'success'
    assert ci['ci']['head_sha'] == ci['verified_commit']
    assert ci['verification_input_sha256'] == expected_fingerprint
    steps = {step['name']: step for step in ci['ci']['steps']}
    required = {
        'Check pinned versions and active module coverage',
        'Build, recheck kernel environment, and audit axioms',
        'Report verified commit',
    }
    assert required <= steps.keys(), ('missing CI gates', record_path)
    for name in required:
        assert steps[name]['conclusion'] == 'success'
    log_bytes = ci['ci']['full_decoded_log'].encode()
    assert sha(log_bytes) == ci['ci']['full_decoded_log_sha256']
    assert len(log_bytes) == ci['ci']['full_decoded_log_bytes']
    return ci


def main() -> None:
    manifest_path = HERE / 'PROOF_MANIFEST.json'
    manifest = json.loads(manifest_path.read_text())
    artifacts = {x['path']:x for x in manifest['artifacts']}
    for path, record in artifacts.items():
        data = (HERE / path).read_bytes()
        assert sha(data) == record['sha256'], ('artifact hash',path)
        assert len(data) == record['bytes'], ('artifact length',path)

    for record in manifest['pinned_sources']:
        spec = record['commit']+':'+record['path']
        data = subprocess.check_output(['git','show',spec],cwd=ROOT)
        blob = hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
        assert sha(data) == record['sha256'], ('pinned source hash',spec)
        assert blob == record['git_blob'], ('pinned source blob',spec)
        assert len(data) == record['bytes'], ('pinned source length',spec)

    reviewed_pairs = 0
    reviewed_paths = set()
    for record in manifest['reviews']:
        text = (HERE / record['path']).read_text()
        assert sha((HERE / record['path']).read_bytes()) == record['sha256']
        assert 'PASS' in text, ('missing review verdict',record['path'])
        for proof in record['proofs']:
            current = sha((HERE / proof['path']).read_bytes())
            assert current == proof['sha256'], ('reviewed proof hash',proof['path'])
            assert current in text, ('review does not cite final proof hash',record['path'],proof['path'])
            reviewed_pairs += 1
            reviewed_paths.add(proof['path'])
    assert set(manifest['primary_proofs']) <= reviewed_paths

    for path in manifest['pass_reports']:
        report = json.loads((HERE / path).read_text())
        assert report['status'] == 'PASS', ('report status',path)

    reports_and_inputs = [
        ('IMPROVED_TAIL_CHECKS.json','paper_sha256','IMPROVED_BOTH_PARITY_TAIL.md'),
        ('nu1/NU1_CAP_CHECKS.json','proof_sha256','nu1/FULL_NU1_FIVE_SEVENTHS_CAP.md'),
        ('nu1/NU1_CHAIN_CHECKS.json','proof_sha256','nu1/NU1_CHAIN_RECEIVERS.md'),
        ('literature/DONOR_CERTIFICATE_INDEPENDENT_CHECKS.json','input_sha256','matrix/TAGGED_CROSS_TEMPLATE_CHECKS.json'),
    ]
    for report_path,key,input_path in reports_and_inputs:
        report=json.loads((HERE/report_path).read_text())
        assert report[key]==sha((HERE/input_path).read_bytes()), ('control input',report_path)

    template_records=0
    for prime in (1009,1013):
        for kind,expected in [('TEMPLATES',90),('ORDINARY',16)]:
            path=f'literature/FIVE_SLICE_{kind}_{prime}.json'
            records=json.loads((HERE/path).read_text())['records']
            assert len(records)==expected
            for rec in records:
                assert rec['prime']==prime
                dimension=rec['conormal_dimension']
                ranks=rec['prefix_ranks']
                assert ranks==[min(5*j,dimension) for j in range(1,len(ranks)+1)]
                assert ranks[-1]==dimension
                if 'jet_gains' in rec:
                    assert rec['jet_gains']==[15]*rec['satellites']
            template_records+=len(records)

    ci = check_ci('controls/LEAN_VERIFICATION.json',
                  manifest['lean_verification']['input_sha256'])
    current_ci = check_ci(manifest['current_lean_verification']['record'],
                          manifest['current_lean_verification']['input_sha256'])
    assert ci['verified_commit'] == manifest['lean_verification']['commit']
    assert current_ci['verified_commit'] == manifest['current_lean_verification']['commit']
    reconciliation = json.loads((HERE / 'controls/HEAD_RECONCILIATION.json').read_text())
    assert reconciliation['ci_commit'] == current_ci['verified_commit']
    assert reconciliation['verification_input_sha256'] == current_ci['verification_input_sha256']
    assert len(reconciliation['records']) == reconciliation['input_files']
    digest = hashlib.sha256()
    for record in sorted(reconciliation['records'], key=lambda r: Path(r['path'])):
        for commit in (reconciliation['ci_commit'], reconciliation['reconciled_main_snapshot']):
            data = subprocess.check_output(['git', 'show', commit + ':' + record['path']], cwd=ROOT)
            assert sha(data) == record['sha256']
            assert len(data) == record['bytes']
        digest.update(record['path'].encode() + b'\0')
        digest.update(bytes.fromhex(record['sha256']))
    assert digest.hexdigest() == reconciliation['verification_input_sha256']
    for record in reconciliation['unchanged_verification_controls']:
        for commit in (ci['verified_commit'], reconciliation['reconciled_main_snapshot']):
            data = subprocess.check_output(['git', 'show', commit + ':' + record['path']], cwd=ROOT)
            assert sha(data) == record['sha256']
            assert len(data) == record['bytes']

    result={
        'status':'PASS',
        'scope':'Artifact/pinned-source integrity, final-hash review coverage, saved exact-control interfaces, and recorded exact-commit CI evidence; not a new mathematical or Lean replay.',
        'manifest_sha256':sha(manifest_path.read_bytes()),
        'artifact_count':len(artifacts),
        'pinned_source_count':len(manifest['pinned_sources']),
        'review_count':len(manifest['reviews']),
        'reviewed_proof_pairs':reviewed_pairs,
        'primary_proofs_reviewed':len(manifest['primary_proofs']),
        'pass_reports':len(manifest['pass_reports']),
        'five_slice_template_records':template_records,
        'verified_lean_commit':ci['verified_commit'],
        'verification_input_sha256':ci['verification_input_sha256'],
        'latest_verified_lean_commit':current_ci['verified_commit'],
        'latest_verification_input_sha256':current_ci['verification_input_sha256'],
        'reconciled_input_files':reconciliation['input_files'],
    }
    (HERE/'BUNDLE_VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
