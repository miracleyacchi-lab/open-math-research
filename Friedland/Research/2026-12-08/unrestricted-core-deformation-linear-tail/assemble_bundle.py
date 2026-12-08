"""Assemble the audited continuation; never edits a component proof."""
from pathlib import Path
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parent
REPO = 'miracleyacchi-lab/open-math-research'
OLD_COMMIT = '28dfcf426120cfbab047ee6d9376119189f541b1'
OLD_PATH = 'Friedland/Research/2026-12-08/maximal-reserve-boundaries-and-hyperplane-pooling/'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def write_json(name, value):
    (ROOT / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')


def record(local, row):
    data = (ROOT / local).read_bytes()
    git = row.get('git_blob') or row.get('blob_sha') or row.get('content_git_blob')
    if git:
        assert blob(data) == git, (local, 'Git blob mismatch')
    if row.get('sha256'):
        assert sha(data) == row['sha256'], (local, 'SHA256 mismatch')
    return {'local': local, 'repository': row.get('repository', REPO),
            'source_commit': row.get('source_commit') or row.get('source_ref') or row.get('ref'),
            'repository_path': row.get('repository_path') or row.get('path'),
            'git_blob': blob(data), 'sha256': sha(data), 'bytes': len(data),
            'role': row.get('read_scope') or row.get('role') or 'Pinned source used in this continuation'}


def main():
    sources = [record(row['local'], row) for row in json.loads(
        (ROOT / 'INHERITED_SOURCE_MANIFEST.json').read_text())]
    for section in ['bands', 'mixed']:
        for row in json.loads((ROOT / section / 'SOURCE_PROVENANCE.json').read_text()):
            if not (row.get('repository_path') or row.get('path')):
                # Current-round review targets have hash locks but no prior
                # repository source. They belong in REVIEW_LOCKS, not here.
                continue
            sources.append(record(section + '/' + row['local'], row))
    geom = json.loads((ROOT / 'geometry/SOURCE_PROVENANCE.json').read_text())
    by_blob = {row['git_blob']: row for row in sources}
    for row in geom['bundled_sources']:
        git = row.get('git_blob') or row.get('content_git_blob')
        source = dict(by_blob.get(git, {}))
        source.update(row)
        if not source.get('source_commit'):
            source.update(repository=REPO, source_commit=OLD_COMMIT,
                          repository_path=OLD_PATH + 'boundary/verify_all_odd_small_bases.py')
        sources.append(record('geometry/' + row['local'], source))
    sources.sort(key=lambda r: r['local'])
    assert len({r['local'] for r in sources}) == len(sources)
    write_json('SOURCE_MANIFEST.json', sources)

    index = '# Exact source index\n\n'
    index += (f'{len(sources)} unchanged historical source copies, '
              f'{len({r["git_blob"] for r in sources})} distinct Git blobs. '
              'A retained source is not necessarily a newly re-proved theorem. '
              'Current-round review copies are separately tracked in REVIEW_LOCKS.json.\n\n')
    index += 'The public primary-source roles are in [LITERATURE_AND_SCOPE.md](LITERATURE_AND_SCOPE.md).\n\n'
    index += '| Local source | Original source | Git blob | Role |\n|---|---|---|---|\n'
    for row in sources:
        url = f'https://github.com/{row["repository"]}/blob/{row["source_commit"]}/{row["repository_path"]}'
        index += (f'| [{row["local"]}]({row["local"]}) | [pinned source]({url}) '
                  f'| `{row["git_blob"]}` | {row["role"].replace("|", "/")} |\n')
    index += ('\nLegacy relative paths in unchanged source texts refer to their original '
              'package layout. Resolve them by the exact original path/blob in the table '
              'or SOURCE_MANIFEST.json. Bundled runtime helpers have standalone path resolution.\n')
    (ROOT / 'SOURCE_INDEX.md').write_text(index)

    components = [
        'root/PARENT_QUANTIFIERS_AND_GRID.md',
        'root/OPENNESS_TRANSFER.md',
        'bands/UNRESTRICTED_DEFORMATION_AND_LINEAR_ERROR_TAIL.md',
        'geometry/HIGHER_OVERFLOW_FORMULA.md',
        'geometry/FULL_GAMMA_STAR_CORE.md',
        'geometry/ONE_OVERFLOW_AND_LOWER_SURPLUSES.md',
        'bands/MAXIMAL_SURPLUS_TAIL_COROLLARY.md',
        'mixed/ACTUAL_MIXED_RELATIVE_POSITION.md',
        'mixed/CHART_AUDIT.md',
    ]
    comp_records = []
    proof = ('# Friedland square parent: unrestricted deformation and a linear-error tail\n\n'
             '2026-12-08 JST. Complete integrated paper proof and separately scoped '
             'mixed-map continuation. The original assigned parent is not fully solved; '
             'no geometric Lean proof is claimed. See README.md for the exact new range.\n\n'
             'Every component below is included verbatim. Its internal relative paths '
             'are relative to the component location stated in the heading.\n\n')
    for number, path in enumerate(components, 1):
        data = (ROOT / path).read_bytes()
        text = data.decode()
        comp_records.append({'path': path, 'sha256': sha(data), 'git_blob': blob(data), 'bytes': len(data)})
        proof += (f'\n---\n\n## Component {number}: {path}\n\n'
                  f'SHA256 `{sha(data)}`.\n\n'
                  f'<!-- BEGIN COMPONENT: {path} -->\n' + text +
                  f'<!-- END COMPONENT: {path} -->\n')
    (ROOT / 'PROOF.md').write_text(proof)
    write_json('PROOF_COMPONENTS.json', comp_records)

    targets = [
        ('root/OPENNESS_TRANSFER.md', 'mixed/sources/REVIEWED_ROOT_OPENNESS_TRANSFER.md',
         ['mixed/ROOT_OPENNESS_WRITTEN_REVIEW.md', 'geometry/INDEPENDENT_ROOT_REVIEW.md']),
        ('geometry/FULL_GAMMA_STAR_CORE.md', 'mixed/sources/REVIEWED_FULL_GAMMA_STAR_CORE.md',
         ['mixed/FULL_GAMMA_GEOMETRY_REVIEW.md', 'root/INDEPENDENT_GEOMETRY_REVIEW.md']),
        ('geometry/HIGHER_OVERFLOW_FORMULA.md', 'mixed/sources/REVIEWED_HIGHER_OVERFLOW_FORMULA.md',
         ['mixed/FULL_GAMMA_GEOMETRY_REVIEW.md', 'root/INDEPENDENT_GEOMETRY_REVIEW.md']),
        ('root/PARENT_QUANTIFIERS_AND_GRID.md', 'mixed/sources/REVIEWED_PARENT_QUANTIFIERS_AND_GRID.md',
         ['mixed/PARENT_QUANTIFIER_REVIEW.md']),
        ('geometry/ONE_OVERFLOW_AND_LOWER_SURPLUSES.md', None, ['root/INDEPENDENT_GEOMETRY_REVIEW.md']),
        ('bands/UNRESTRICTED_DEFORMATION_AND_LINEAR_ERROR_TAIL.md', None, ['root/INDEPENDENT_TAIL_REVIEW.md']),
        ('bands/MAXIMAL_SURPLUS_TAIL_COROLLARY.md', None, ['root/INDEPENDENT_TAIL_REVIEW.md']),
        ('root/verify_full_gamma_literal.py', None, ['geometry/INDEPENDENT_ROOT_REVIEW.md']),
        ('root/FULL_GAMMA_LITERAL_CHECKS.json', None, ['geometry/INDEPENDENT_ROOT_REVIEW.md']),
    ]
    locks = []
    for target, copy, reviews in targets:
        data = (ROOT / target).read_bytes()
        if copy:
            assert data == (ROOT / copy).read_bytes()
        for review in reviews:
            assert sha(data) in (ROOT / review).read_text(), (target, review)
        locks.append({'target': target, 'sha256': sha(data), 'copy': copy, 'reviews': reviews})
    write_json('REVIEW_LOCKS.json', locks)

    files = []
    for file in sorted(ROOT.rglob('*')):
        if not file.is_file() or '__pycache__' in file.parts or file.suffix == '.pyc':
            continue
        path = file.relative_to(ROOT).as_posix()
        if path == 'MANIFEST.json':
            continue
        data = file.read_bytes()
        files.append({'path': path, 'bytes': len(data), 'sha256': sha(data), 'git_blob': blob(data)})
    write_json('MANIFEST.json', {'date': '2026-12-08 JST', 'files': files,
                                'source_copies': len(sources),
                                'distinct_source_blobs': len({r['git_blob'] for r in sources}),
                                'proof_components': len(components), 'review_targets': len(locks)})
    all_paths = [r['path'] for r in files] + ['MANIFEST.json']
    archive = ROOT.parent / 'friedland_unrestricted_deformation_20261208.zip'
    with zipfile.ZipFile(archive, 'w', compression=zipfile.ZIP_DEFLATED) as z:
        for path in all_paths:
            z.write(ROOT / path, path)
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        assert set(z.namelist()) == set(all_paths)
    known = {r['git_blob'] for r in sources}
    tree = []
    for path in all_paths:
        data = (ROOT / path).read_bytes()
        row = {'path': path, 'mode': '100644', 'type': 'blob'}
        if blob(data) in known:
            row['sha'] = blob(data)
        else:
            row['content'] = data.decode('utf-8')
        tree.append(row)
    payload = {'tree_elements': tree, 'artifact_files': len(tree),
               'artifact_prefix': 'Friedland/Research/2026-12-08/unrestricted-core-deformation-linear-tail',
               'expected_blobs': {p: blob((ROOT / p).read_bytes()) for p in all_paths}}
    (ROOT.parent / 'publish_next_round_payload.json').write_text(json.dumps(payload, ensure_ascii=False))
    print(json.dumps({'files': len(tree), 'source_copies': len(sources),
                      'distinct_source_blobs': len(known), 'proof_components': len(components),
                      'review_targets': len(locks), 'archive_bytes': archive.stat().st_size,
                      'proof_sha256': sha((ROOT / 'PROOF.md').read_bytes())}))


if __name__ == '__main__':
    main()
