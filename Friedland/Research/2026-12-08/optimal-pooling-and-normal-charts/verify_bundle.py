#!/usr/bin/env python3
"""Verify saved identities and control interfaces; not a geometry or Lean checker."""
from pathlib import Path
from hashlib import sha256, sha1
import json
import re
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]


def git(*args):
    return subprocess.check_output(['git', '-C', str(REPO), *args])


def identity(data):
    return {
        'sha256': sha256(data).hexdigest(),
        'git_blob': sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
        'bytes': len(data),
    }


def check_identity(data, expected, label):
    actual = identity(data)
    for field in ('sha256', 'git_blob', 'bytes'):
        if field in expected:
            assert actual[field] == expected[field], (label, field, actual[field], expected[field])


def read_json(relative):
    return json.loads((HERE / relative).read_text())


def main():
    manifest = read_json('MANIFEST.json')
    for item in manifest['artifacts']:
        check_identity((HERE / item['path']).read_bytes(), item, item['path'])
    for item in manifest['sources']:
        data = git('show', item['commit'] + ':' + item['path'])
        check_identity(data, item, item['path'])
        if item.get('snapshot'):
            assert data == (HERE / item['snapshot']).read_bytes(), item['snapshot']
    for pair in manifest['review_pairs']:
        proof_hash = sha256((HERE / pair['proof']).read_bytes()).hexdigest()
        assert proof_hash in (HERE / pair['review']).read_text(), pair

    # The local donor bundle was replayed without changing its deterministic bytes.
    for item in read_json('tagged/MANIFEST.json'):
        check_identity((HERE / 'tagged' / item['path']).read_bytes(), item, item['path'])
    for item in read_json('tagged/SOURCE_MANIFEST.json'):
        frozen = (HERE / 'tagged' / item['snapshot']).read_bytes()
        check_identity(frozen, item, item['snapshot'])
        # All formerly concurrent sources are now retained in the same repository.
        original = REPO / ('Friedland/' + item['source'].split('/Friedland/', 1)[1])
        assert original.read_bytes() == frozen, str(original)

    # Complete source-identity replay at the fixed history snapshot.
    history = read_json('history/HISTORY_INTEGRITY.json')
    assert not history['errors']
    baseline = history['base_commit']
    ledger = git('show', baseline + ':Friedland/LEDGER.md').decode()
    assert len(ledger.splitlines()) == history['ledger_lines']
    assert len(re.findall(r'^#+\s', ledger, re.M)) == history['ledger_headings']
    index = git('show', baseline + ':migration/20261203_archive/DEDUPLICATED_PATH_MAP.json')
    entries = [e for e in json.loads(index)['entries'] if e['original_path'].startswith('Friedland/')]
    assert len(entries) == history['archive_aliases']
    assert len({e['canonical_path'] for e in entries}) == history['archive_unique_contents']
    bodies = read_json('history/ARCHIVE_SOURCE_IDENTITIES.json')
    assert len(bodies) == history['archive_unique_contents']
    for path, record in bodies.items():
        check_identity((REPO / path).read_bytes(), record, path)
    for item in entries:
        check_identity((REPO / item['canonical_path']).read_bytes(), item, item['original_path'])
    catalog = git('show', baseline + ':Friedland/CHAT_ARCHIVE_20261203.md').decode()
    chat_rows = re.findall(r'\]\(([^)]+)\)\s*\|\s*`([0-9a-f]{40})`', catalog)
    assert len(chat_rows) == history['chat_files']
    for path, blob in chat_rows:
        assert identity((REPO / 'Friedland' / path).read_bytes())['git_blob'] == blob, path

    tagged = read_json('tagged/VERIFICATION.json')
    assert tagged['status'] == 'PASS'
    assert tagged['same_integral_recipe_for_both_primes'] is True
    assert tagged['script_sha256'] == sha256((HERE / 'tagged/verify.py').read_bytes()).hexdigest()
    assert {x['prime'] for x in tagged['checks']} == {1009, 1013}
    for check in tagged['checks']:
        assert check['pooled_response_determinant'] != 0
        odd = check['odd_extra_arm_control']
        assert [odd[k] for k in ('two_anchor_rank', 'residual_dimension',
                               'projection_to_each_anchor_rank', 'one_tag_augmented_rank',
                               'three_anchor_one_arm_two_tags_rank')] == [3, 1, 1, 4, 6]
    assert tagged['checks'][0]['dense_original_augmented_rank'] == 972
    cap = read_json('tagged/CAPACITY_CHECKS.json')
    assert cap['status'] == 'PASS'
    assert cap['parity_allocation_DP_comparisons'] == 3159
    assert cap['original_donor_capacity_DP_comparisons'] == 1613100
    normal = read_json('normal/verification_pooling.json')
    assert normal['status'] == 'PASS'
    assert len(normal['finite_field_controls']) == 96
    assert len(normal['rational_controls']) == 4
    observed = read_json('normal/verification_general_observed.json')
    assert observed['status'] == 'STOPPED_AT_SPECIALIZED_RANK_DROP'
    assert observed['failure']['observed_rank'] == 35
    assert observed['failure']['generic_bound'] == 36
    assert observed['rerun_with_new_random_coefficients'] is False
    cuts = read_json('cuts/verification.json')
    assert cuts['status'] == 'passed'
    assert cuts['arithmetic_formats'] == 33226
    assert cuts['integer_flow_formats'] == 175
    assert len(cuts['actual_factor_hom_kernel_controls']) == 8

    # Imported previous work has its own complete verifier and original manifest.
    previous = HERE.parent / 'uniform-collision-receivers'
    subprocess.run(['python3', str(previous / 'verify_bundle.py')], check=True,
                   stdout=subprocess.DEVNULL)
    old = json.loads((previous / 'BUNDLE_VERIFICATION.json').read_text())
    assert old['status'] == 'PASS'

    result = {
        'status': 'PASS',
        'scope': 'Saved artifact/source identity, final-hash review coverage, preserved failures, historical inventory, and exact-control interfaces. No new geometry or Lean replay.',
        'manifest_sha256': sha256((HERE / 'MANIFEST.json').read_bytes()).hexdigest(),
        'artifact_count': len(manifest['artifacts']),
        'pinned_sources': len(manifest['sources']),
        'reviewed_proof_pairs': len(manifest['review_pairs']),
        'archive_aliases': len(entries),
        'archive_unique_bodies': len(bodies),
        'chat_catalog_blobs': len(chat_rows),
        'normal_deterministic_modular_systems': len(normal['finite_field_controls']),
        'normal_rational_systems': len(normal['rational_controls']),
        'donor_capacity_DP_comparisons': cap['original_donor_capacity_DP_comparisons'],
        'inherited_bundle_status': old['status'],
        'conjecture_status': 'OPEN',
        'new_geometric_lean_verification': False,
    }
    (HERE / 'BUNDLE_VERIFICATION.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
