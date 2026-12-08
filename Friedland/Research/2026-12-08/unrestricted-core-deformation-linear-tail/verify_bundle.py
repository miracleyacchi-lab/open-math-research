"""Verify the saved artifact/source/review snapshot, not mathematical truth."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def read(name):
    return json.loads((ROOT / name).read_text())


def main():
    manifest = read('MANIFEST.json')
    for row in manifest['files']:
        data = (ROOT / row['path']).read_bytes()
        assert len(data) == row['bytes'], row['path']
        assert digest(data) == row['sha256'], row['path']
        assert blob(data) == row['git_blob'], row['path']
    sources = read('SOURCE_MANIFEST.json')
    for row in sources:
        data = (ROOT / row['local']).read_bytes()
        assert digest(data) == row['sha256'], row['local']
        assert blob(data) == row['git_blob'], row['local']
        assert row['source_commit'] and row['repository_path'], row['local']
    proof = (ROOT / 'PROOF.md').read_text()
    components = read('PROOF_COMPONENTS.json')
    for row in components:
        begin = '<!-- BEGIN COMPONENT: ' + row['path'] + ' -->\n'
        end = '<!-- END COMPONENT: ' + row['path'] + ' -->\n'
        text = proof.split(begin)[1].split(end)[0]
        assert text.encode() == (ROOT / row['path']).read_bytes(), row['path']
        assert digest(text.encode()) == row['sha256'], row['path']
    locks = read('REVIEW_LOCKS.json')
    for row in locks:
        data = (ROOT / row['target']).read_bytes()
        assert digest(data) == row['sha256'], row['target']
        if row['copy']:
            assert data == (ROOT / row['copy']).read_bytes(), row['target']
        for review in row['reviews']:
            assert row['sha256'] in (ROOT / review).read_text(), review
    for path in ['root/FULL_GAMMA_LITERAL_CHECKS.json',
                 'geometry/ONE_OVERFLOW_BASE_CERTIFICATES.json',
                 'geometry/STANDALONE_PACKAGING_CHECKS.json',
                 'bands/DEFORMATION_TAIL_CHECKS.json',
                 'bands/MAXIMAL_SURPLUS_CHECKS.json', 'mixed/MIXED_AUDIT_CHECKS.json']:
        assert read(path)['status'] == 'PASS', path
    literals = read('root/FULL_GAMMA_LITERAL_CHECKS.json')
    assert literals['systems'] == 20 and len(literals['negative_controls']) == 2
    for row in literals['records']:
        assert row['homogeneous_rank'] == row['a']
        assert row['residual_rank'] == row['gamma']
    for row in literals['negative_controls']:
        assert row['residual_rank'] == row['gamma'] - 1
    for path, base in [('bands/MAXIMAL_SURPLUS_CHECKS.json', ROOT / 'bands')]:
        for target, expected in read(path)['frozen_source_sha256'].items():
            assert digest((base / target).read_bytes()) == expected
    print(json.dumps({'status': 'PASS', 'manifest_files': len(manifest['files']),
                      'source_copies': len(sources), 'review_targets': len(locks),
                      'verbatim_proof_components': len(components)}))


if __name__ == '__main__':
    main()
