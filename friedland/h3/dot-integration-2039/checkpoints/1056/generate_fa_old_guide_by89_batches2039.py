#!/usr/bin/env python3
"""Source-only grouped Bank89 extension widths, proactively split every check <=80."""
from pathlib import Path
import runpy,hashlib,json,argparse
S=Path(__file__).resolve().parent
H=lambda b:hashlib.sha256(b).hexdigest()
base=S/'generate_fa_old_guide_by89_2039.py'
assert H(base.read_bytes())=='5da4125534eb35c3c0bca0f79bc01367238a6b16a7bbd500c7981558d0cbbc13'
p=runpy.run_path(str(base),run_name='fa_oldguide_by89_frozen')
old=p['generate']('remaining')
assert H(old['OLD-GUIDE-BY89-MANIFEST-remaining.json'].encode())=='8bbb3c833c4c55ea1502b1155444839eab3842cb40c1458f9e5d47d36bcbfeb3'
groups=[
 ('A',[(13,43),(13,45),(13,50),(13,52)]),
 ('B',[(13,54),(14,44),(14,46),(14,47),(14,49)]),
 ('C',[(14,50),(14,54),(14,58),(15,47)]),
 ('D',[(15,51),(15,52),(16,51),(16,52)]),
 ('E',[(16,53),(16,54),(16,56)]),
 ('F',[(16,58),(16,60),(16,64)]),
 ('G',[(17,55),(17,56),(17,57)]),
 ('H',[(17,58),(17,62),(17,64)]),
 ('I',[(18,61),(18,64)])]
assert [w for _,ws in groups for w in ws]==p['WIDTHS'][1:]
def generate():
 out={};manifestGroups=[]
 for index,ws in groups:
  module=f'FAOldGuideBy89Batch{index}V1_2039'
  imp='import FAOldGuideBy89V1_2039\n';bodies=[];types=[];prints=[];labels=0;windowInfo=[]
  for a,b in ws:
   s=old[f'FAOldGuideW{a}_{b}V1_2039.lean'];start='theorem bandCheck_true2039 :'
   assert s.startswith(imp) and s.count(start)==1
   prefix=s[len(imp):s.index(start)]
   lo=a*b//2+1;hi=min(931,a*b-3*b-1);chunks=[(l,min(hi,l+79)) for l in range(lo,hi+1,80)]
   assert [r for l,h in chunks for r in range(l,h+1)]==list(range(lo,hi+1))
   labels+=hi-lo+1;fqn=f'RectangularH3.DotFiniteNarrow2039.FAOldGuideW{a}_{b}2039'
   suffix=''
   for i,(l,h) in enumerate(chunks):
    suffix+=f"""theorem bandCheck{i}_true2039 :
    rankBandCheck2039 oldArithmeticNumeric2039 (faOldGuideExtHit2039 guide2039)
      faOldGuideNoPaid2039 dp2039 {a} {b} {l} {h}=true := by decide +kernel

noncomputable def bandProof{i}_2039 : RankBandProof2039 PostDPFA2039 {a} {b} :=
  faOldGuideExtBand2039 guide2039 dp2039 {a} {b} {l} {h} bandCheck{i}_true2039

"""
   suffix+='noncomputable def bands2039 : List (RankBandProof2039 PostDPFA2039 '+f'{a} {b}) :=\n  ['+','.join(f'bandProof{i}_2039' for i in range(len(chunks)))+']\n\n'
   suffix+=f"""theorem width2039 : Box193 (AtWidth2039 PostDPFA2039 {a} {b}) :=
  box193A_of_rankBandMetadata2039 {a} {b} bands2039 (by decide +kernel)

noncomputable def widthRecord2039 : WidthBoxProof2039 PostDPFA2039 :=
  ⟨{a},{b},width2039⟩

"""
   names=[n for i in range(len(chunks)) for n in (f'bandCheck{i}_true2039',f'bandProof{i}_2039')]+['bands2039','width2039','widthRecord2039']
   suffix+='\n'.join(f'#print axioms {n}' for n in names)+'\n'+f'end {fqn}\n';bodies.append(prefix+suffix)
   types.extend([f'example : Box193 (AtWidth2039 PostDPFA2039 {a} {b}) := {fqn}.width2039',f'noncomputable example : WidthBoxProof2039 PostDPFA2039 := {fqn}.widthRecord2039'])
   for n in names:types.append(f'#check @{fqn}.{n}');prints.append(f'#print axioms {fqn}.{n}')
   windowInfo.append(dict(a=a,b=b,lo=lo,hi=hi,chunks=chunks,unchangedSourceSHA=H(s.encode()),unchangedPrefixSHA=H(prefix.encode())))
  out[module+'.lean']=imp+'\n'.join(bodies)
  out[module+'Type.lean']=f'import {module}\n'+'''open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980 RectangularH3.DotFiniteCoverage2039
open RectangularH3.DotFiniteNarrow2039
'''+ '\n'.join(types+prints)+'\n'
  manifestGroups.append(dict(module=module,rankLabels=labels,windows=windowInfo))
 assert sum(x['rankLabels'] for x in manifestGroups)==7791
 manifest=dict(status='SOURCE ONLY; grouped <=80 literal checks; by89 guide and DP unchanged',
   oldManifestSHA=H(old['OLD-GUIDE-BY89-MANIFEST-remaining.json'].encode()),groups=manifestGroups,outputs={n:H(s.encode()) for n,s in out.items()})
 out['OLD-GUIDE-BY89-BATCH-MANIFEST-v1.json']=json.dumps(manifest,indent=2)+'\n'
 return out
if __name__=='__main__':
 q=argparse.ArgumentParser();q.add_argument('--out',type=Path,required=True);arg=q.parse_args()
 out=generate();assert arg.out.is_dir()
 for n in out:assert not (arg.out/n).exists(),n
 for n,s in out.items():
  with (arg.out/n).open('x',encoding='utf-8') as f:f.write(s)
  print(n,len(s.encode()),H(s.encode()))
