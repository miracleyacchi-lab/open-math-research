#!/usr/bin/env python3
"""Source-only batch unchanged 14 previously planned width modules. No Lean/rank."""
from pathlib import Path
from hashlib import sha256
import runpy,argparse,json
S=Path(__file__).resolve().parent
H=lambda b:sha256(b).hexdigest()
base=S/'generate_fa_old_guide_widths2039.py'
assert H(base.read_bytes())=='2e25bf432f6b89f2c4a8bc4b1da687daf5c86d2cdebaff5ab9286b3eb2339624'
p=runpy.run_path(str(base),run_name='fa_old_guide_frozen_source')
old=p['generate']('remaining')
assert H(old['OLD-GUIDE-DATA-MANIFEST-remaining.json'].encode())=='2059642c84bb9af82969633e187f71c882f83792c4d2c4609fd9387770cceb09'
groups=[
 ('A',[(14,43),(15,45),(17,54),(18,53)]),
 ('B',[(18,57),(18,58),(18,59)]),
 ('C',[(18,60),(19,55),(20,59)]),
 ('D',[(20,61),(20,63),(21,61),(24,49)])]
def generate():
 out={};manifestGroups=[]
 for index,ws in groups:
  module=f'FAOldGuideBatch{index}V1_2039'
  bodies=[];typeAudit=[];auditProof=[];labels=0;oldSourcePins={}
  for a,b in ws:
   na=f'FAOldGuideW{a}_{b}V1_2039.lean'
   orig=old[na]
   first='import FAOldGuideV1_2039\n'
   assert orig.startswith(first) and orig.count(first)==1
   bodies.append(orig[len(first):])
   oldSourcePins[na]=H(orig.encode())
   fqn=f'RectangularH3.DotFiniteNarrow2039.FAOldGuideW{a}_{b}2039'
   typeAudit += [f'example : Box193 (AtWidth2039 PostDPFA2039 {a} {b}) := {fqn}.width2039',
                 f'noncomputable example : WidthBoxProof2039 PostDPFA2039 := {fqn}.widthRecord2039']
   for n in ['bandCheck_true2039','bandProof2039','width2039','widthRecord2039']:
    typeAudit.append(f'#check @{fqn}.{n}')
    auditProof.append(f'#print axioms {fqn}.{n}')
   labels+=min(931,a*b-3*b-1)-(a*b//2+1)+1
  out[module+'.lean']='import FAOldGuideV1_2039\n'+'\n'.join(bodies)
  out[module+'Type.lean']=f'import {module}\n'+'''open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980 RectangularH3.DotFiniteCoverage2039
open RectangularH3.DotFiniteNarrow2039
'''+ '\n'.join(typeAudit+auditProof)+'\n'
  manifestGroups.append(dict(module=module,widths=ws,rankLabels=labels,originalUnchangedSourcePins=oldSourcePins))
 assert sum(g['rankLabels'] for g in manifestGroups)==4340
 manifest=dict(status='SOURCE ONLY, exact unchanged per-width proof bodies, independent actual verification pending',
     oldGeneratorSHA=H(base.read_bytes()),oldRemainingManifestSHA=H(old['OLD-GUIDE-DATA-MANIFEST-remaining.json'].encode()),
     groups=manifestGroups,outputs={n:H(s.encode()) for n,s in out.items()})
 out['OLD-GUIDE-BATCH-MANIFEST-v1.json']=json.dumps(manifest,indent=2)+'\n'
 return out
if __name__=='__main__':
 p0=argparse.ArgumentParser();p0.add_argument('--out',type=Path,required=True);a0=p0.parse_args()
 out=generate();assert a0.out.is_dir()
 for n in out:assert not (a0.out/n).exists(),n
 for n,s in out.items():
  with (a0.out/n).open('x',encoding='utf-8') as f:f.write(s)
  print(n,len(s.encode()),H(s.encode()))
