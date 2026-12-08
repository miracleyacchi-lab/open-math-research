"""Deterministically assemble this repo-backed research checkpoint.

Run only after all source notes and independent reviews are finalized.
This script does not contact or mutate a remote repository.
"""
from pathlib import Path
import hashlib
import json
import re
import zipfile

ROOT=Path(__file__).resolve().parent
PARENT=ROOT.parent
REPO='miracleyacchi-lab/open-math-research'
BASE_COMMIT='37a1803391706dada981cf7b6ee0deb4d89bf0f6'
BASE_TREE='bedb33ee446f58043fe55a732b453bbb0a35745c'
BASE_PATH='Friedland/Research/2026-12-08/square-root-surplus-and-current-work-comparison'
ARTIFACT_PATH='Friedland/Research/2026-12-08/linear-surplus-and-attainable-kernel-jets'
DATE='2026-12-08 JST'

def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def write(name,value): (ROOT/name).write_text(json.dumps(value,indent=2,ensure_ascii=False)+'\n')
def record(p):
    b=p.read_bytes()
    return dict(path=p.relative_to(ROOT).as_posix(),bytes=len(b),sha256=sha(b),git_blob=blob(b))

components=['ferrers/LINEAR_SURPLUS_UNIVERSAL_DETECTORS.md',
            'root/LINEAR_CRITICAL_TAIL.md',
            'nu3/NONZERO_TAIL_PAIRED_REDUCTION.md',
            'nu3/GEOMETRIC_PAIRED_SCALAR_RECEIVERS.md',
            'mixed/ATTAINABLE_KERNEL_JETS.md',
            'root/JET_MULTIGRADED_COMPOSITION.md',
            'baseline/PROOF.md']
prefix='''# Friedland square continuation: complete proof text\n\n2026-12-08 JST. The six new mathematical components below are included\nverbatim, followed by the complete previous proof. Their source files and\nhashes are in PROOF_COMPONENTS.json. Historical component links retain\ntheir original logical paths; SOURCE_MANIFEST.json and the full baseline\nsnapshot resolve the retained dependencies. The current original target\nremains open. These new geometric arguments are not Lean verified.\n\nThe new uniform conclusion is the full nu=1 surplus cap gamma<=3a/5\nfor odd a>=97, giving one-parity critical tail M=5a^2/6+O(a), with the\nstated additional opposite-parity intervals. Paired nu=3 receivers and\nattainable-kernel/receiver-jet criteria are separate structural results.\nThey do not silently close the remaining universal-input or multi-active\nreceiver problems. See README.md and OPEN_TASKS.md for the exact scope.\n\n'''
out=prefix.encode()
component_rows=[]
for name in components:
    b=(ROOT/name).read_bytes()
    assert b.endswith(b'\n')
    out+=('<!-- BEGIN ROUND4 COMPONENT: '+name+' -->\n').encode()+b
    out+=('<!-- END ROUND4 COMPONENT: '+name+' -->\n\n').encode()
    component_rows.append(dict(path=name,sha256=sha(b),bytes=len(b)))
(ROOT/'PROOF.md').write_bytes(out)
write('PROOF_COMPONENTS.json',component_rows)

source_rows=[]
baseline_manifest=json.loads((ROOT/'baseline/MANIFEST.json').read_text())
baseline_names=[r['path'] for r in baseline_manifest['files']]+['MANIFEST.json']
assert len(baseline_names)==187
for name in baseline_names:
    b=(ROOT/'baseline'/name).read_bytes()
    source_rows.append(dict(local='baseline/'+name,repository=REPO,
                            source_commit=BASE_COMMIT,repository_path=BASE_PATH+'/'+name,
                            git_blob=blob(b),sha256=sha(b),kind='exact prior snapshot'))
copy_map={
    'SQRT_SURPLUS_UNIVERSAL_DETECTORS.md':'geometry/SQRT_SURPLUS_UNIVERSAL_DETECTORS.md',
    'HIGHER_OVERFLOW_FORMULA.md':'baseline/geometry/HIGHER_OVERFLOW_FORMULA.md',
    'OPENNESS_TRANSFER.md':'baseline/root/OPENNESS_TRANSFER.md',
    'verify_higher_overflow.py':'baseline/geometry/verify_higher_overflow.py',
    'verify_full_gamma_literal.py':'baseline/root/verify_full_gamma_literal.py'}
for name,old in copy_map.items():
    b=(ROOT/'ferrers/sources'/name).read_bytes()
    assert b==(ROOT/'baseline'/old).read_bytes()
    source_rows.append(dict(local='ferrers/sources/'+name,repository=REPO,
                            source_commit=BASE_COMMIT,repository_path=BASE_PATH+'/'+old,
                            git_blob=blob(b),sha256=sha(b),kind='exact portable dependency'))
for local,remote,expected in [
    ('MULTIGRADED_MIXED_DETECTOR.md','PROOF.md','f50cd17382a204b1aab50804b64ed766a1884501'),
    ('MULTIGRADED_STRICTNESS.md','STRICTNESS.md','c02afa0f872ffc020708da4fc8926eaa55f15114')]:
    b=(ROOT/'concurrent/sources'/local).read_bytes()
    assert blob(b)==expected
    source_rows.append(dict(local='concurrent/sources/'+local,repository=REPO,
                            source_commit='78ea7ae01dfc4690a393895c56b19356291109b0',
                            repository_path='Friedland/Research/2026-12-08/multigraded-mixed-detector/'+remote,
                            git_blob=blob(b),sha256=sha(b),kind='exact concurrent comparison source'))
write('SOURCE_MANIFEST.json',source_rows)
write('DEPENDENCY_PATHS.json',{
    'logical_prefixes':{'round3/':'baseline/','next_round/':'baseline/baseline/'},
    'original_assigned_blob':'bc73a94c5ea4f7cc354ad490763be63b21276e26',
    'assigned_local':'baseline/baseline/sources/ASSIGNED_PARENT_CONTEXT.lean',
    'external_license':'baseline/external/LICENSE.open-math-agents.txt',
    'external_notice':'baseline/external/NOTICE.open-math-agents.txt',
    'note':'Original historical citations remain attached to the exact frozen source copies; use the nested SOURCE_MANIFEST files for earlier origins.'})

review_map={
    components[0]:['reviews/LINEAR_DETECTOR_REVIEW.md'],
    components[1]:['reviews/LINEAR_TAIL_REVIEW.md'],
    components[2]:['mixed/NU3_REVIEW.md'],
    components[3]:['mixed/NU3_REVIEW.md'],
    components[4]:['reviews/MIXED_JETS_REVIEW.md'],
    components[5]:['reviews/JET_MULTIGRADED_REVIEW.md']}
locks=[]
for target,reviews in review_map.items():
    digest=sha((ROOT/target).read_bytes())
    for review in reviews: assert digest in (ROOT/review).read_text(),(target,review)
    locks.append(dict(target=target,sha256=digest,reviews=reviews))
write('REVIEW_LOCKS.json',locks)
write('VERIFICATION_SUMMARY.json',{
    'date':DATE,'proof_status':'Mathematical proof with exact finite controls and independent reviews; not new Lean verification',
    'formal_lean_verified':False,'lean_or_lake_available':False,
    'baseline_exact_files':187,'exact_source_copies':len(source_rows),
    'verbatim_components':len(components),'reviewed_new_targets':len(locks),
    'ferrers_report':'ferrers/LINEAR_SURPLUS_CHECKS.json',
    'tail_report':'root/LINEAR_TAIL_CHECKS.json',
    'nu3_report':'nu3/GEOMETRIC_PAIRED_CHECKS.json',
    'mixed_report':'mixed/ATTAINABLE_JET_CHECKS.json',
    'root_replayed':['ferrers/check_linear_surplus.py','root/check_linear_tail.py',
                     'nu3/verify_geometric_receivers.py','mixed/verify_attainable_jets.py'],
    'official_submission':False,'parent_status':'open',
    'publication_repository':REPO,'publication_branch':'main','publication_path':ARTIFACT_PATH})

entry=(ROOT/'LEDGER_ENTRY.md').read_text()
entry=re.sub(r'(included verbatim in `PROOF.md`, SHA-256 `)[^`]+(`)',
             lambda m:m.group(1)+sha(out)+m.group(2),entry)
(ROOT/'LEDGER_ENTRY.md').write_text(entry)
files=sorted(p for p in ROOT.rglob('*') if p.is_file()
             and '__pycache__' not in p.parts and p!=ROOT/'MANIFEST.json')
write('MANIFEST.json',dict(date=DATE,files=[record(p) for p in files]))
all_files=sorted(files+[ROOT/'MANIFEST.json'])
zip_path=PARENT/'friedland_linear_surplus_20261208.zip'
with zipfile.ZipFile(zip_path,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as archive:
    for p in all_files:
        info=zipfile.ZipInfo('friedland_linear_surplus_20261208/'+p.relative_to(ROOT).as_posix(),
                             date_time=(2026,12,8,0,0,0))
        info.compress_type=zipfile.ZIP_DEFLATED
        info.external_attr=0o100644<<16
        archive.writestr(info,p.read_bytes())
payload=[dict(path='baseline',mode='040000',type='tree',sha=BASE_TREE)]
for p in all_files:
    rel=p.relative_to(ROOT).as_posix()
    if rel.startswith('baseline/'):
        continue
    payload.append(dict(path=rel,mode='100644',type='blob',content=p.read_bytes().decode('utf-8')))
payload_path=PARENT/'round4_tree_payload.json'
payload_path.write_text(json.dumps(payload,ensure_ascii=False))
metadata=dict(files=len(all_files),new_tree_entries=len(payload),
              proof_sha256=sha(out),proof_git_blob=blob(out),
              archive_bytes=zip_path.stat().st_size,archive_sha256=sha(zip_path.read_bytes()),
              archive_path=str(zip_path),artifact_path=ARTIFACT_PATH,
              payload_bytes=payload_path.stat().st_size,payload_path=str(payload_path))
(PARENT/'round4_build_metadata.json').write_text(json.dumps(metadata,indent=2)+'\n')
print(json.dumps(metadata,indent=2))
