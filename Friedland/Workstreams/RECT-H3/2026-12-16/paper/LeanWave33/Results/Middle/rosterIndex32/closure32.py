"""Transitive project-only provenance by resolved Lean import names.
Read-only; the order and digests are not kernel-acceptance claims.
Pass the terminal name with LEAN_PATH set to its build search order.
USE: python3 closure32.py Early31Current [new-output-directory]
"""
from pathlib import Path
from hashlib import sha256
import re,os,sys
dirs=list(dict.fromkeys(Path(p) for p in os.environ['LEAN_PATH'].split(':') if p))
external={'Lean','Std','Mathlib','Aesop','Batteries','Qq','Init'}
def header(src):
    depth=0
    with src.open() as f:
        for line in f:
            st=line.strip()
            while st:
                if depth:
                    left,right=st.find('/-'),st.find('-/')
                    if right<0 and left<0:break
                    if left>=0 and (left<right or right<0):depth+=1;st=st[left+2:].strip();continue
                    depth-=1;st=st[right+2:].strip();continue
                if st.startswith('--'):break
                if st.startswith('/-'):depth+=1;st=st[2:].strip();continue
                if st in ('module','prelude'):break
                m=re.match(r'^(?:public |private )?(?:meta )?import\s+(?:all\s+)?([\w.]+)',st)
                if m:
                    name=m[1]
                    if name.split('.')[0] not in external:yield name
                    break
                return
def digest(p):
    h=sha256()
    with p.open('rb') as f:
        for chunk in iter(lambda:f.read(1<<18),b''):h.update(chunk)
    return h.hexdigest()
def resolve(mod,ext):
    rel=mod.replace('.','/')+'.'+ext
    return next((d/rel for d in dirs if (d/rel).is_file()),None)
evidence={};active=set();faults=[];fallback=set()
def walk(mod):
    if mod in evidence:return
    if mod in active:raise RuntimeError('cycle '+mod)
    active.add(mod)
    obj=resolve(mod,'olean')
    if obj is None:faults.append((mod,'olean'))
    src=obj.with_suffix('.lean') if obj else None
    if src is None or not src.is_file():
        src=resolve(mod,'lean')
        fallback.add(mod)
    if src is None: faults.append((mod,'lean'))
    imports=list(header(src)) if src else []
    for dep in imports:walk(dep)
    evidence[mod]=(src,obj,imports)
    active.remove(mod)
walk(sys.argv[1])
print('terminal',sys.argv[1],'modules',len(evidence),'edges',sum(len(q) for _,_,q in evidence.values()),'fallback',len(fallback))
print('source bytes',sum(p.stat().st_size for p,_,_ in evidence.values() if p),'object bytes',sum(p.stat().st_size for _,p,_ in evidence.values() if p))
print('unresolved',faults)
if len(sys.argv)<3:sys.exit(0 if not faults else 1)
assert not faults
d=Path(sys.argv[2]);d.mkdir(exist_ok=False)
(d/'PROJECT_ORDER').write_text(''.join(m+'\n' for m in evidence))
(d/'PROJECT_IMPORTS.tsv').write_text(''.join('\t'.join([m]+deps)+'\n'for m,(_,_,deps) in evidence.items()))
(d/'SEPARATE_SOURCES').write_text(''.join(m+'\n'for m in sorted(fallback)))
for i,label in enumerate(('SOURCE','OBJECT')):
    output=[]
    for j,(m,x) in enumerate(evidence.items()):
        p=x[i]
        output.append(f'{digest(p)}  {m.replace(".","/")}.{p.suffix[1:]}\n')
        if len(output)==350 or j+1==len(evidence):
            (d/f'PROJECT_{label}_SHA256.{j//350:02}').write_text(''.join(output))
            output=[]
print('done')
