#!/usr/bin/env python3
"""Read-only original-header/byte preflight; optionally submit one root job.

The selected manifest must come from audited readModuleData headers for
the real P37 object and its original imports, not a source-only walk.  No
Lean is invoked here.  No substitute Scope root can be selected.
"""
import argparse, csv, hashlib, json, os, re, sys
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('selected',type=Path,help='P37-SELECTED.tsv (original binary header walk)')
p.add_argument('original',type=Path,help='single exact materialized research .olean directory')
p.add_argument('standard_path',type=Path,help='file containing pinned colon-separated standard package directories')
p.add_argument('--submit',action='store_true',help='submit only after complete exact byte and graph check')
p.add_argument('--dispatcher',type=Path,default=Path('h3-dispatch-1419'))
a=p.parse_args()
root=Path(__file__).resolve().parent
base=root.parent
pinroot='7089968be3c051e523bacae9b8e50d726ee1a954fd5fe07739e58875fe99eb73'
mroot='OfficialD2AfterG290203'
new='Centered157OriginalP37Live1419'
hashes=lambda q:hashlib.sha256(q.read_bytes()).hexdigest()
def check_receipt(stage,name):
    stage=stage.resolve()
    receipt=(stage/f'{name}.accepted').read_text().splitlines()
    wanted=[f'{name}.{x}' for x in ('lean','olean','strict.log','kernel.log')]
    assert len(receipt)==4
    for row,fn in zip(receipt,wanted):
        sha,source=row.split()
        assert source==fn and hashes(stage/source)==sha, (stage,name,fn)
with a.selected.open() as f:
    selected=list(csv.DictReader(f,delimiter='\t'))
rows={r['module']:r for r in selected}
assert len(rows)==len(selected)
assert rows[mroot]['kind']=='research' and rows[mroot]['olean_sha256']==pinroot
wantnames=('module','kind','olean_sha256','immediate_imports')
for c in wantnames: assert c in rows[mroot],c
stddirs=[Path(d).resolve() for d in a.standard_path.read_text().strip().split(':')]
if not stddirs or any(d==Path.cwd().resolve() for d in stddirs): p.error('specify explicit standard directories')
original=a.original.resolve()
native=[root,base/'h3-scope-1352',base/'h3-scope-1328']
check_receipt(native[0],'Centered157ExactCap1419')
check_receipt(native[1],'Centered157OrderedGuard1352')
check_receipt(native[2],'Centered157NativeGates1328')
allpaths=[*native,original,*stddirs]
assert all(d.is_relative_to(base) for d in allpaths), allpaths
if 'Relink' in original.name or 'relink' in original.name: p.error('original selector cannot be a relink directory')
def relname(name):
    assert re.fullmatch(r'[\w]+(?:\.[\w]+)*',name),name
    return Path(*name.split('.')).with_suffix('.olean')
pending=[mroot];done=set();issues=[]
while pending:
    n=pending.pop()
    if n in done: continue
    done.add(n)
    if n not in rows:
        issues.append(('UNRESOLVED_ORIGINAL_HEADER',n,'-'));continue
    row=rows[n];kind=row['kind']; h=row['olean_sha256'];rel=relname(n)
    if 'Relink' in n or 'P38ScopeInterface' in n:
        issues.append(('ALTERNATE_NAMESPACE',n,kind));continue
    assert kind in ('research','package-boundary'),row
    if kind=='research':
        pending.extend(x for x in row['immediate_imports'].split(',') if x)
    first=next((q/rel for q in allpaths if (q/rel).is_file()),None)
    if first is None:
        issues.append(('SELECTED_OBJECT_MISSING',n,h));continue
    if kind=='research' and first!=original/rel:
        issues.append(('RESEARCH_SHADOW',n,str(first)));continue
    actual=hashes(first)
    if actual!=h:
        issues.append(('HASH_MISMATCH',n,actual));continue
if issues:
    print('issue\tmodule\tdetail')
    for r in sorted(issues): print(*r,sep='\t')
    print(f'BLOCKED: {len(issues)} issues; {len(done)} original imports visited; nothing submitted',
          file=sys.stderr)
    raise SystemExit(3)
print(f'PASS: closed byte-exact original P37 graph; {len(done)} original imports visited')
if a.submit:
    ticket=a.dispatcher.resolve()/'inbox'/f'root-{new}-original.json'
    assert ticket.is_relative_to(base) and ticket.parent.is_dir() and not ticket.exists()
    tmp=ticket.with_suffix('.tmp')
    select=list(dict.fromkeys(str(d) for d in allpaths))
    payload=dict(stage=str(root),module=new,lane='root',priority=-120,
                 lean_path=':'.join(select),deps=['Centered157ExactCap1419'],
                 source_sha256=hashes(root/f'{new}.lean'))
    tmp.write_text(json.dumps(payload)+'\n')
    os.replace(tmp,ticket)
    print(f'Submitted {ticket.name}')
