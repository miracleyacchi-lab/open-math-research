#!/usr/bin/env python3
"""Build a clean single research tree only after exact import-header inventory succeeds."""
from pathlib import Path
from collections import defaultdict, deque
from functools import cache
import hashlib, os, shutil, sys

R=Path.cwd(); D=Path(__file__).resolve().parent; tool=R/'h3-toolchain-0330'
if len(sys.argv) not in (2,3): raise SystemExit('usage: prepare-p38.py INVENTORY [--p37-only]')
p37_only=len(sys.argv)==3 and sys.argv[2]=='--p37-only'
if len(sys.argv)==3 and not p37_only: raise SystemExit('only --p37-only is accepted')
frontier_name='P37-EXACT-FRONTIER.tsv' if p37_only else 'P38-EXACT-FRONTIER.tsv'
std=[tool/'mathlib4/.lake/build/lib/lean',*[Path(s) for s in (tool/'LEAN_PATH').read_text().strip().split(':')]]
@cache
def sha(file):
    with open(file,'rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
headers=defaultdict(list)
for line in Path(sys.argv[1]).read_text().splitlines():
    p,is_module,children=line.split('\t',2); p=Path(p).resolve()
    if p.is_file() and is_module != 'ERROR': headers[p.stem].append((p,is_module,children))
pins={'Coverage': '1934c9ab8dcd0b4fa7c88afd2a62e5d1e4cef8ecc0598c2abd399ef13410445c',
      'OfficialD2AfterG290203':'7089968be3c051e523bacae9b8e50d726ee1a954fd5fe07739e58875fe99eb73',
      'Case3aD7FixedRank1031':'a7c984aa460bbd8cd9a534e75cf2c8240f869dbd7ecf58fc9c8b1d0811bf06e3',
      'HigherActualZeroScalarRecordLight1828':'f6830f3854c1a0d956a2270575c65d31dda40b6a38fc1cef6d4c8231d7b06a48'}
if (D/'OVERRIDES.tsv').exists():
    for l in (D/'OVERRIDES.tsv').read_text().splitlines():
        n,h,r=l.split('\t',2)
        if n in pins and pins[n]!=h: raise ValueError(f'override conflicts with hard pin: {n}')
        pins[n]=h
q=deque([('OfficialD2AfterG290203','P37')])
if not p37_only: q.append(('GF5ShardF42772Grid','P38'))
found={}; miss=defaultdict(set); ext={}; alternatives={}
while q:
    n,from_=q.popleft()
    if n in found or n in ext: continue
    if n in miss: miss[n].add(from_); continue
    rel=n.replace('.','/')+'.olean'
    if (p:=next((s/rel for s in std if (s/rel).is_file()),None)):
        ext[n]=p;continue
    choices=headers[Path(rel).stem]
    if n in pins: choices=[x for x in choices if sha(x[0])==pins[n]]
    choices={sha(x[0]):x for x in choices}
    if len(choices)!=1:
        miss[n].add(from_);alternatives[n]=choices;continue
    h,(path,mode,children)=next(iter(choices.items()))
    if mode=='ERROR': miss[n].add(from_);continue
    found[n]=(rel,h,path)
    for child in filter(None,children.split(',')): q.append((child,n))
(D/frontier_name).write_text(
    f'# {len(found)} research / {len(ext)} immediate std / {len(miss)} missing or ambiguous\n'+
    ''.join(f'{n}\t{",".join(sorted(f))}\t{",".join(sorted(alternatives.get(n,[])))}\n' for n,f in sorted(miss.items())))
print((D/frontier_name).read_text(),end='')
if miss: raise SystemExit(3)
if p37_only: raise SystemExit(0)
out=D/'closure-selected'
if out.exists(): raise SystemExit('Refusing to overwrite a previously selected closure.')
out.mkdir()
manifest=[]
for n,(rel,h,p) in sorted(found.items()):
    dest=out/rel;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,dest)
    if sha(dest)!=h:raise ValueError(f'concurrent modification on {p}')
    manifest.append(f'{n}\t{h}\t{p}\t{dest}\n')
(D/'P38-OBJECTS.tsv').write_text(''.join(manifest))
(D/'P38-LEAN-PATH').write_text(':'.join(map(str,[out,*std]))+'\n')
