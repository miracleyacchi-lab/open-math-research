"""Generate a source-only 387 alternative, changing module imports, not constants.
Default is fail-closed. --draft explicitly permits absent import targets; drafts are
never verification tickets. Validation of the selected *transitive* graph is separate.
"""
import argparse,json,hashlib,re,csv
from pathlib import Path
r=Path.cwd(); p=argparse.ArgumentParser()
p.add_argument('--plan',type=Path,required=True)
p.add_argument('--out',type=Path,required=True)
p.add_argument('--draft',action='store_true')
a=p.parse_args(); plan=json.loads(a.plan.read_text()); a.out.mkdir(parents=True,exist_ok=True)
base=Path('h3-publish-0453/ThirdClosure')
# Original public bodies and original list order remain byte-preserved.
roots={
'ThirdFiniteAllocationGridResidualNext':('ThirdFiniteAllocationGridResidualRelink1300',base/'ThirdFiniteAllocationGridResidualNext.lean','3d10c4a27e94d9f44654a9dcba1c8ff7d98715bdf81d1ae7894b61cc9f092923'),
'ThirdFiniteAllocationGridLatestRestoredNext':('ThirdFiniteAllocationGridLatestRestoredRelink1300',base/'ThirdFiniteAllocationGridLatestRestoredNext.lean','d5be0f1a59c11771296b658834125bbede123b57c4e43afa85f8c207b177b90c'),
'ThirdHistoricalNegative387Next':('ThirdHistoricalNegative387ClassifierRelink1300',base/'ThirdHistoricalNegative387Next.lean','2c167a5deb5abf3a6fd0d6c85a787d24f755b4f72f3eaf033cc5af3ed422cb13'),
'ThirdHistoricalNegative387RestoredClosed':('ThirdHistoricalNegative387ClosedRelink1300',base/'ThirdHistoricalNegative387RestoredClosed.lean','1f361ff73281829229b9c2da6a6ba69a5638d39ad4b8cadc9f89f70a5eba59af'),
'ThirdOfficialAfterRestored387Ends':('ThirdOfficialAfterRestored387EndsRelink1300',Path('h3-relink-1237/stage/ThirdOfficial387CutRelink1237.lean'),'6cfa6017fb673b6da6ffd80daea41d19ce31cc1f0b7078b31527b93548a92d5b')
}
module=lambda m: re.fullmatch(r'[A-Za-z0-9_]+',m)
digest=lambda f: hashlib.file_digest(f.open('rb'),'sha256').hexdigest()
deps={}
def importTarget(name):
    if name in roots:
        return roots[name][0]
    if name.startswith(('Init.','Mathlib.','Lean.')):
        return name
    row=plan.get(name,{})
    n=row.get('module',name)
    if not module(n): raise ValueError(n)
    pick=Path(row['object_path']) if row.get('object_path') else None
    sha=row.get('sha256','')
    state='blocked'
    if pick and pick.is_file():
        if pick.name!=n+'.olean' or not re.fullmatch(r'[0-9a-f]{64}',sha) or digest(pick)!=sha:
            raise ValueError(f'{name} object hash/path mismatch')
        state='byte-checked object; transitive selection still required'
        if row.get('receipt_path'):
            f=Path(row['receipt_path'])
            lines=[line.split() for line in f.read_text().splitlines()]
            required=[n+'.'+s for s in ('lean','olean','strict.log','kernel.log')]
            if len(lines)!=4 or any(len(x)!=2 for x in lines) or [x[1] for x in lines]!=required or lines[1][0]!=sha:
                raise ValueError(f'{name}: unexpected acceptance receipt')
            if any(digest(f.parent/file)!=h for h,file in lines):raise ValueError(f'{name}: receipt mismatch')
            state='receipt and 4 files checked; transitive selection still required'
    if not (pick and pick.is_file()) and not a.draft:
        raise ValueError(f'{name} has no verified selected object')
    deps[name]=(n,str(pick) if pick else '',sha,state)
    return n
generated=[]
for source,(target,path,sha) in roots.items():
    if digest(path)!=sha: raise ValueError(f'{source} original source pin mismatch')
    original=path.read_text()
    subs={}
    def repl(m):
        old=m[1]; new=importTarget(old); subs[old]=new
        return 'import '+new
    out=re.sub(r'^import (\S+)$',repl,original,flags=re.M)
    reverse={k:v for v,k in subs.items()}
    if re.sub(r'^import (\S+)$',lambda m:'import '+reverse[m[1]],out,flags=re.M)!=original:
        raise ValueError(f'{source} change outside selected imports')
    outpath=a.out/(target+'.lean'); outpath.write_text(out)
    ns=re.search(r'^namespace (\S+)$',out,re.M)[1]
    names=re.findall(r'^theorem (\w+)\b',out,re.M)
    (a.out/(target+'.audit-decls')).write_text(''.join(ns+'.'+n+'\n' for n in names))
    generated.append((source,target,sha,digest(outpath),','.join(subs.values())))
for filename,header,data in (
    ('387-INPUTS.tsv',('original_module','selected_module','object_path','sha256','state'),[(n,*v) for n,v in deps.items()]),
    ('387-PENDING.tsv',('original_module','candidate_module','original_source_sha256','candidate_source_sha256','candidate_imports'),generated)
):
    with (a.out/filename).open('w') as f:
        wr=csv.writer(f,delimiter='\t',lineterminator='\n');wr.writerow(header);wr.writerows(data)
print('source-only',len(generated),'explicitly blocked',sum(v[3]=='blocked' for v in deps.values()))
