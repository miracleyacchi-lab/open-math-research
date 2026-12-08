"""Assemble the reviewed research bundle without changing component proofs."""
from pathlib import Path
import hashlib
import json
import zipfile

HERE = Path(__file__).resolve().parent
REPOSITORY = 'miracleyacchi-lab/open-math-research'
REMOTE_DIR = 'Friedland/Research/2026-12-08/maximal-reserve-boundaries-and-hyperplane-pooling'
COMPONENTS = [
    ('A', 'Global boundary and exact width intervals', 'root/NEAR_QUADRATIC_BOUNDARY_AND_BANDS.md'),
    ('B', 'Actual all-odd maximal-reserve detectors', 'boundary/ALL_ODD_BOUNDARY_DETECTORS.md'),
    ('C', 'Borel stacking with extra residual rows', 'boundary/BOREL_WITH_EXTRA_RESIDUAL_ROWS.md'),
    ('D', 'Alternative proof of an already established hyperplane endpoint', 'joint/HYPERPLANE_NORMAL_POOLING.md'),
    ('E', 'Saturation of a single actual normal batch', 'audit/NORMAL_BATCH_SATURATION.md'),
    ('F', 'Obstruction to one fixed-pair dominance method', 'joint/FIXED_PAIR_DOMINANCE_OBSTRUCTION.md'),
    ('G', 'Concurrent source comparison and stronger prior endpoint theorem', 'joint/DENSE_NORMAL_UPDATE.md'),
]

def digest(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def read_json(path):
    return json.loads((HERE / path).read_text())

def write_json(path, value):
    (HERE / path).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')

def check_reviews():
    for item in read_json('REVIEW_LOCKS.json'):
        actual = digest((HERE / item['target']).read_bytes())
        assert actual == item['sha256'], (item['target'], actual)
        for review in item['reviews']:
            assert item['sha256'] in (HERE / review).read_text(), review

def sources():
    records = []
    for item in read_json('root/SOURCE_PROVENANCE.json'):
        records.append(dict(local='sources/' + item['local'], repository=item['repository'],
                            source_commit=item['ref'], repository_path=item['path'],
                            git_blob=item['blob_sha'], provenance='root/SOURCE_PROVENANCE.json'))
    for meta in ['boundary/SOURCE_PROVENANCE.json', 'boundary/ADDITIONAL_SOURCE_PROVENANCE.json']:
        for item in read_json(meta):
            records.append(dict(local='boundary/sources/' + item['file'], repository=item['repository'],
                                source_commit=item['commit'], repository_path=item['source_path'],
                                git_blob=item['git_blob'], expected_sha256=item['sha256'],
                                provenance=meta, role=item.get('role', 'Pinned boundary dependency')))
    for meta in ['joint/SOURCE_MANIFEST.json', 'joint/DENSE_NORMAL_SOURCE_MANIFEST.json']:
        for item in read_json(meta):
            records.append(dict(local='joint/' + item['path'], repository=REPOSITORY,
                                source_commit=item['source_commit'], repository_path=item['repository_path'],
                                git_blob=item['git_blob'], expected_sha256=item['sha256'], provenance=meta))
    aliases = {
        'audit/F062_NORMAL_BATCH_SOURCE.md': 'joint/sources/F062_NORMAL_BATCH.md',
        'audit/JOINT_COLUMN_ROUNDING_SOURCE.md': 'joint/sources/JOINT_COLUMN_ROUNDING_PROOF.md',
    }
    for local, original in aliases.items():
        item = dict(next(x for x in records if x['local'] == original))
        item.update(local=local, alias_of=original)
        records.append(item)
    for item in records:
        data = (HERE / item['local']).read_bytes()
        assert git_blob(data) == item['git_blob'], item['local']
        actual = digest(data)
        assert item.get('expected_sha256', actual) == actual, item['local']
        item.pop('expected_sha256', None)
        item.update(sha256=actual, bytes=len(data))
    return sorted(records, key=lambda x: x['local'])

def combined_proof():
    intro = r'''# Friedland square-parent continuation: maximal-reserve boundaries

2026-12-08 JST. Mathematical proofs, exact finite certificates, independent
reviews and source comparison. **The complete assigned parent remains OPEN.**
There is no new geometric Lean verification, official submission or acceptance.

## Exact target and evidence

The assigned context is
`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`.
Its unchanged Lean definition is in
[sources/ASSIGNED_PARENT_CONTEXT.lean](sources/ASSIGNED_PARENT_CONTEXT.lean).
In its stated critical square range, put

\[
N=am^2,\qquad R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\]

We seek fixed actual factors, ultimately with coordinates in
\(\{0,\ldots,2N\}\), such that the original linear tangent map

\[
(u,v,w)\longmapsto\sum_{i=1}^{R_a(m)}
(u_i\otimes y_i\otimes z_i+x_i\otimes v_i\otimes z_i+
x_i\otimes y_i\otimes w_i)
\]

is onto. Factors are chosen before the arbitrary target tensor. This implies
the conjectured complex generic rank by dominance and the parameter lower
bound. It does not assert rank at most R_a(m) for every tensor, nor injectivity
of this tangent map in its parameter coordinates. All duality is algebraic,
without complex conjugation.

## Main square result

For every odd \(a\ge9\), put

\[
s=(a-1)/2,\quad j=s\bmod4,\quad\rho=s-1,\quad
k=(3s+j)/4,\quad\gamma=4k-a=\rho+j.
\]

The new actual detector theorem guarantees rho independent residual conditions
per width-two head, including the two overflow patterns. Its safe Borel stacking
consequence and the actual star-core computation give the critical span at

\[
\boxed{m_0=a^2+1-j.}
\]

Part A gives exact same-parity bands, and consecutive intervals when j is 0 or 1.
Part B proves the geometry for all a>=33 by projective incidence and handles
the twelve smaller odd dimensions with 398 exact finite minor certificates.
Part C proves the required stacking statement for codomain gamma>=rho. Only
rho independent rows are claimed when gamma>rho. The original full tangent
minor then gives the bounded-factor quantifier in the assigned statement.

Existing project results for all m>=a at even a>=4 and at a=7,9,11,13 are
preserved. The a=9 tail corollary here is a weaker alternate proof, not added
coverage. Prior coefficient-one tails and all other valid recorded
constructions remain available; this theorem does not cover all m>=a for
arbitrary odd a>=15. No historical or literature priority is asserted.

## Corrected status of the auxiliary endpoint

**Part D must be read with Part G.** The prior 2026-12-03 normal-restriction
Theorem 3 already proves the hyperplane endpoint for every c>=t and every E,
without the free-plane gates used by Part D. Both the endpoint coverage and
the actual hyperplane-image identification already occur in that source.
Part D is an independently reconstructed restricted proof and implementation
check, not additional solved formats. Its perfect rectangular corollary is
also not added coverage. Part G records the exact variable translation and
the concurrent dense-normal chart audit. The frozen Part D and its review
remain unchanged so their original review hashes are auditable.

Part E proves a one-common-evaluation normal-batch statement, while explicitly
showing why its subset ranks do not imply the analogous multiple-probe claim.
Part F is an obstruction to a proposed full-Grassmann-dominance method with
long pairs fixed; it does not prove nontransversality or a tensor defect.

## Reading and dependency paths

The seven components below are embedded verbatim. Their headings and equation
numbers are local to each component. Legacy paths inside a frozen component
retain their original layout and should be resolved through
[boundary/PATH_RESOLUTION.md](boundary/PATH_RESOLUTION.md) and
[SOURCE_INDEX.md](SOURCE_INDEX.md). In particular, the old interpolation/core
sources are now unchanged copies under `boundary/sources/`, and the global
arithmetic's `sources/PREVIOUS_PROOF.md` is `sources/PREVIOUS_PROOF.md` from
the bundle root. The full one-width proof is also preserved as
`sources/PRIOR_WIDTH_ONE_AND_SCHUR.md`.

Source commits, original paths, Git blobs, SHA256 values and exact source-copy
identities are in `SOURCE_MANIFEST.json`. Independent reviews are linked by
`REVIEW_LOCKS.json`. The source audit is
[audit/PRIMARY_SOURCE_AND_CURRENT_PROOF_AUDIT.md](audit/PRIMARY_SOURCE_AND_CURRENT_PROOF_AUDIT.md).
The execution record and its limits are in [ROOT_VERIFICATION.md](ROOT_VERIFICATION.md)
and [REPRODUCE.md](REPRODUCE.md). Indexing the complete starting ledger does not
mean that every archived proof or every paper in the literature was independently
verified. The current proof's dependencies and comparisons are specifically named.

## Components

'''
    chunks = [intro.encode()]
    items = []
    for letter, title, path in COMPONENTS:
        data = (HERE / path).read_bytes()
        items.append(dict(part=letter, title=title, path=path, sha256=digest(data)))
        chunks.append(f'- **Part {letter}:** [{title}]({path})\n'.encode())
    for item in items:
        path = item['path']
        chunks.append((f'\n\n---\n\n## Part {item["part"]}: {item["title"]}\n\n'
                       f'Original component: `{path}`. SHA256: `{item["sha256"]}`.\n\n'
                       f'<!-- BEGIN VERBATIM {path} -->\n').encode())
        chunks.append((HERE / path).read_bytes())
        chunks.append(f'\n<!-- END VERBATIM {path} -->\n'.encode())
    (HERE / 'PROOF.md').write_bytes(b''.join(chunks))
    return items

def source_index(records):
    lines = [
        '# Exact source-copy index\n\n',
        'Every row is an unchanged UTF-8 source copy, verified against its original Git blob.\n',
        'Full hashes and source commits are machine-readable in [SOURCE_MANIFEST.json](SOURCE_MANIFEST.json).\n',
        'Copies are proof/context/audit inputs, not a claim that all historical computations were rerun.\n',
        'The copied dense-normal verifier is historical code read for an indexing audit; it is not one of this bundle\'s runnable suites.\n\n',
        '| Local copy | Pinned repository source | Git blob |\n|---|---|---|\n',
    ]
    for item in records:
        url = f'https://github.com/{item["repository"]}/blob/{item["source_commit"]}/{item["repository_path"]}'
        lines.append(f'| [{item["local"]}]({item["local"]}) | [{item["repository_path"]}]({url}) | `{item["git_blob"]}` |\n')
    (HERE / 'SOURCE_INDEX.md').write_text(''.join(lines))

def ledger_entry():
    proof_hash = digest((HERE / 'PROOF.md').read_bytes())
    text = f'''<!-- maximal-reserve-boundaries-hyperplane-pooling-20261208 -->
## 2026-12-08 — All-odd maximal-reserve boundary detectors and exact near-quadratic bands

M (mathematical proofs), C (executed exact finite certificates/controls), O
(entire assigned square parent and geometric Lean formalization remain OPEN).
Target `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`.
Start main b595734ad19fa1f9a2a4811d6fc5111cd3d101fe; starting ledger
2e0efa6a7cbb2d24634c51a147186da40df13e4e. Full starting ledger indexed
(314 headings, 1025 distinct research links), not archive-wide independent
reproof. Later dense-normal entry and stronger old normal-restriction theorem
were read and compared. Preserve all concurrent entries and unrelated work.

- [Combined proof](Research/2026-12-08/maximal-reserve-boundaries-and-hyperplane-pooling/PROOF.md),
  SHA256 `{proof_hash}`; [Japanese report](Research/2026-12-08/maximal-reserve-boundaries-and-hyperplane-pooling/README.md).
  For EVERY odd a>=9, s=(a-1)/2, rho=s-1, j=s mod4,
  k=(3s+j)/4, gamma=4k-a=rho+j. All rho-cell lower ideals have actual
  rho-rank detectors on the same fixed-support mixed family. At roots of
  T^a+T-1, exact first-two-overflow corrections give independent response
  space even when its leading coefficient vanishes. One/two-first-index
  ideals use the SAME X, annihilating 1 or both 1,T^(s-2). Projective
  incidence ranks 4/2-or-3/1 have dimension bounds a+rho-1/rho+8/7;
  rho+8<2k and 7<k hold for all a>=33. Twelve smaller odd dimensions
  are certified by 398 exact rationally liftable modular minors.
- Generalized projective Borel stacking only guarantees rho rows when
  gamma>=rho: every residual S admits rank min(rho,dim S), leaving at most
  [K-rho*q]+. Actual star-core dimension a+2rho*k gives K=rho*q0,
  q0=a(s+1)-2k. Consequently m0=a^2+1-j, r0=aq0+k has original full
  tangent span. Exact slack sigma0=a(k-1)+j*q0 lies in [0,D0),
  D0=2a^2+a-2j, so r0=ceil(am0^2/(a+2m0-2)). Boundary residues a mod8
  1/3/5/7 give m0=a^2+1/a^2/a^2-1/a^2-2. Same-parity bands are
  m0+2ell with (gamma-4)ell<Delta0, Delta0=((13-4j)a^2+19a+4j^2-22j)/8.
  For j=0,1, inherited width-one border gives consecutive interval ending
  m0+2floor((Delta0'-1)/(gamma-2))+1,
  Delta0'=((5-4j)a^2+13a+4j^2-18j+14)/8. No opposite-parity claim from
  this bridge at j=2,3. Original N-square Jacobian minor degree<=2N gives
  fixed Fin(2N+1) factors before arbitrary target. Generic rank, not maximal rank.
- Finite boundary bases: 398/398 at GF1000003, no retries; main researcher
  reran and independent reviewer replayed seed/rows/determinant/matrix hashes.
  Original radial/mixed checks: 12 systems plus 8 complementary pure-C/adjacent
  systems via unchanged engine blob924759da2370f5cb7aa7b0f077fff1b12762ffb9,
  all rerun by main researcher. 505 boundary arithmetic dimensions and 1000
  fixed-pair obstruction widths executed. Infinite conclusions are from
  proofs, not finite extrapolation. Review targets and exact copies locked
  in REVIEW_LOCKS.json, SOURCE_MANIFEST.json, MANIFEST.json.
- Auxiliary single-normal batching now gives min(h|I|,d) including first
  overfull batches, except (a,d,h)=(3,3,1) with min(|I|,2); odd truncated
  Cauchy corank-one perturbation proved symbolically. Author executed 220
  systems/758 batch ranks/20 derivative controls. Optimal one-probe subset
  ranks do NOT imply optimal multi-probe rank: explicit rank5 versus6 example.
- Hyperplane pooling manuscript is an alternative restricted proof only.
  Full historical comparison found normal-restriction Theorem3,
  blob23e1d2b01cc3d0f77e35ac6c940292ed0c7a555d, ALREADY proves all
  d>=2,b>=3,t=(d-1)(b-2)+1,c>=t,E>=0, with corank
  [t(d-1)+(2d+b-3)(c-t)-dE]+, no dominance gate. The image x_i^perp
  identification is also prior. No endpoint or rectangular-family added
  coverage. Present implementation: 46 actual systems/650 reduced prefixes,
  10 literal systems/100 prefixes, 500 arithmetic controls; one retry retained.
  Those suites were authored here but not rerun by main researcher. Concurrent
  dense-normal proof and corrected derivative indexing read; this bundle's
  verifiers do not use the affected RHS reshape. No claim of rerunning its suite.
- Fixed-common-long-pair full-Grassmann dominance requires
  delta(L-delta)<=(t+1)(d-1). In 4+3+2 split at a9 and every even m>=70,
  delta4=46,delta3=0,delta2=m+22 violate this method's capacity. This is
  not nontransversality or a tensor defect. Need actual relative positions or
  jointly variable common long pairs.
- Preserve prior all-width project coverage at even a>=4 and a=7,9,11,13;
  a9,m>=82 here is weaker alternate proof, not added coverage. Main remaining
  coverage issue is uncovered widths for unbounded odd a>=15, after union with
  old tails and other constructions. Geometric Lean and formal acceptance
  are not claimed. Primary sources checked: Friedland0805.3777; AOPmath/0607191;
  Milne Cor17.3; Blomenhofer-Casarotti2312.12335v2; BFZ1912.06854v4;
  Jagiełła-Jelisiejew2604.24879v3 (2026-09-19). No exhaustive bibliography,
  priority assertion, old-repository writes, formal submission or automation changes.

'''
    (HERE / 'LEDGER_ENTRY.md').write_text(text)

def main():
    check_reviews()
    records = sources()
    write_json('SOURCE_MANIFEST.json', records)
    source_index(records)
    parts = combined_proof()
    ledger_entry()
    write_json('RESEARCH_STATUS.json', {
        'date': '2026-12-08 JST', 'repository': REPOSITORY, 'artifact_directory': REMOTE_DIR,
        'target': 'Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2',
        'entire_parent': 'OPEN', 'geometric_lean': 'NOT VERIFIED', 'formal_submission': 'NONE',
        'literature_priority': 'NOT CLAIMED', 'exhaustive_archive_reproof': False,
        'square_boundary': {'field': 'complex numbers', 'a': 'every odd a>=9',
                            'm0': 'a^2+1-((a-1)/2 mod 4)', 'critical_rank': 'ceil(a*m^2/(a+2*m-2))'},
        'auxiliary_endpoint': 'Alternative proof; stronger all-free-width endpoint already proved in prior normal-restriction Theorem 3',
        'starting_main': 'b595734ad19fa1f9a2a4811d6fc5111cd3d101fe',
        'later_source_read_main': '004b32a37e1d3d1fd5bd98fedc8a6775518f9289',
        'source_copy_count': len(records), 'distinct_source_blobs': len({x['git_blob'] for x in records}),
        'parts': parts,
    })
    entries = []
    for path in sorted(HERE.rglob('*')):
        if not path.is_file() or '__pycache__' in path.parts or path.suffix in {'.pyc', '.zip'}:
            continue
        local = path.relative_to(HERE).as_posix()
        if local == 'MANIFEST.json':
            continue
        data = path.read_bytes()
        entries.append(dict(path=local, bytes=len(data), sha256=digest(data), git_blob=git_blob(data)))
    manifest = {'schema': 1, 'date': '2026-12-08 JST', 'repository': REPOSITORY,
                'artifact_directory': REMOTE_DIR, 'self_exclusion': 'MANIFEST.json and the generated ZIP',
                'files': entries, 'review_targets': read_json('REVIEW_LOCKS.json'), 'verbatim_components': parts}
    write_json('MANIFEST.json', manifest)
    archive = HERE.parent / 'friedland_maximal_reserve_20261208.zip'
    paths = [x['path'] for x in entries] + ['MANIFEST.json']
    with zipfile.ZipFile(archive, 'w', zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for path in paths:
            info = zipfile.ZipInfo('friedland_maximal_reserve_20261208/' + path, date_time=(2026,12,8,0,0,0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, (HERE / path).read_bytes())
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        assert len(z.namelist()) == len(paths)
        for path in paths:
            assert z.read('friedland_maximal_reserve_20261208/' + path) == (HERE / path).read_bytes()
    print(json.dumps({'status':'PASS', 'manifest_files':len(entries), 'source_copies':len(records),
                      'distinct_source_blobs':len({x['git_blob'] for x in records}),
                      'archive':str(archive), 'archive_bytes':archive.stat().st_size,
                      'archive_sha256':digest(archive.read_bytes()),
                      'proof_sha256':digest((HERE/'PROOF.md').read_bytes())}, indent=2))

if __name__ == '__main__':
    main()
