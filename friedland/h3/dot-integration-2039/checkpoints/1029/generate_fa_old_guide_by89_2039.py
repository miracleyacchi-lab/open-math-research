#!/usr/bin/env python3
"""Source-only original Bank29.by89 guide extension. No predicate/rank search."""
from pathlib import Path
from hashlib import sha256
import json,runpy,argparse
S=Path(__file__).resolve().parent
H=lambda b:sha256(b).hexdigest()
base=S/'generate_fa_old_guide_widths2039.py'
assert H(base.read_bytes())=='2e25bf432f6b89f2c4a8bc4b1da687daf5c86d2cdebaff5ab9286b3eb2339624'
p=runpy.run_path(str(base),run_name='fa_old_guide_original')
old=p['classify'];A=p['A']
def classify(a,b,r):
 k=a,b,r
 if k in A and A[k]['status']=='paid985_by89':
  x=A[k];E=a*b-r;L=a+b-2;c=min((a-1)*(b-1)-1,r*L//E)
  assert int(x['E'])==E and int(x['L'])==L and int(x['cHigh'])==c
  j=int(x['witness_or_tri']);assert 2<=j and j+1<a
  return 'by89',f'.by89 {j}',None
 t,g,v=old(a,b,r)
 return t,None if g is None else f'.old ({g})',v
p['produce'].__globals__['classify']=classify
WIDTHS=[(13,41),(13,43),(13,45),(13,50),(13,52),(13,54),(14,44),(14,46),(14,47),(14,49),(14,50),(14,54),(14,58),(15,47),(15,51),(15,52),(16,51),(16,52),(16,53),(16,54),(16,56),(16,58),(16,60),(16,64),(17,55),(17,56),(17,57),(17,58),(17,62),(17,64),(18,61),(18,64)]
assert sum(min(931,a*b-3*b-1)-a*b//2 for a,b in WIDTHS)==7934
def once(s,a,b):
 assert s.count(a)==1,(a,s.count(a))
 return s.replace(a,b,1)
def generate(mode):
 ws=WIDTHS[:1] if mode=='pilot' else WIDTHS[1:]
 out={};summary=[]
 for a,b in ws:
  d,m=p['produce'](a,b)
  assert m['counts']['by89']>=1
  f=f'FAOldGuideW{a}_{b}V1_2039.lean';s=d[f]
  for oldname,newname in [('import FAOldGuideV1_2039','import FAOldGuideBy89V1_2039'),
       ('Option FAOldGuide2039','Option FAOldGuideExt2039'),
       ('FAOldGuideLookup2039','FAOldGuideExtLookup2039'),
       ('faOldGuideHit2039','faOldGuideExtHit2039'),
       ('faOldGuideBand2039','faOldGuideExtBand2039')]:
   s=once(s,oldname,newname)
  d[f]=s;out.update(d);summary.append(m)
 manifest=dict(status='SOURCE ONLY; literal original by89 supplied guide, no Lean proof yet',
    oldGeneratorSHA=H(base.read_bytes()),metadataPins=p['PINS'],widths=summary,
    outputs={n:H(s.encode()) for n,s in out.items()})
 out['OLD-GUIDE-BY89-MANIFEST-'+mode+'.json']=json.dumps(manifest,indent=2)+'\n'
 return out
if __name__=='__main__':
 q=argparse.ArgumentParser();q.add_argument('--mode',choices=['pilot','remaining'],required=True);q.add_argument('--out',type=Path,required=True);arg=q.parse_args()
 out=generate(arg.mode);assert arg.out.is_dir()
 for n in out:assert not (arg.out/n).exists(),n
 for n,s in out.items():
  with (arg.out/n).open('x',encoding='utf-8') as f:f.write(s)
  print(n,len(s.encode()),H(s.encode()))
