#!/usr/bin/env python3
"""Changed bounded checks after actual V1 BatchB kernel memory failure. SOURCE ONLY."""
from pathlib import Path
import runpy,hashlib,json,argparse
S=Path(__file__).resolve().parent
H=lambda b:hashlib.sha256(b).hexdigest()
base=S/'generate_fa_old_guide_batches2039.py'
assert H(base.read_bytes())=='a3d21d48e2160f0776fb6302fca5afee0a5a3d7e77c711503c1c148ba791d0e2'
p=runpy.run_path(str(base),run_name='fa_old_guide_batches_v1_frozen')
old=p['generate']()
assert H(old['OLD-GUIDE-BATCH-MANIFEST-v1.json'].encode())=='c8e83214f7b4a164da0ab607b4df88efe53036dfefcf11915a632fa836ed799b'
failed=S/'FAOldGuideBatchBV1_2039.strict.log'
assert failed.exists() and (S/'FAOldGuideBatchBV1_2039.strict.exit').read_text().strip()=='exit=1'
assert failed.read_text().count('(kernel) excessive memory consumption detected')==3
assert not (S/'FAOldGuideBatchBV1_2039.checksums').exists()
groups=p['groups'][1:];oldWidth=p['old']
def generate():
 out={};manifestGroups=[]
 for index,ws in groups:
  module=f'FAOldGuideBatch{index}V2_2039'
  bodies=[];types=[];prints=[];labels=0;windowInfo=[]
  for a,b in ws:
   oldname=f'FAOldGuideW{a}_{b}V1_2039.lean';s=oldWidth[oldname]
   imp='import FAOldGuideV1_2039\n';start='theorem bandCheck_true2039 :'
   assert s.startswith(imp) and s.count(start)==1
   prefix=s[len(imp):s.index(start)]
   # EXACT unchanged width lookup arrays, DP digits, guide types from V1.
   lo=a*b//2+1;hi=min(931,a*b-3*b-1);chunks=[(l,min(hi,l+79)) for l in range(lo,hi+1,80)]
   assert [r for l,h in chunks for r in range(l,h+1)]==list(range(lo,hi+1))
   labels+=hi-lo+1
   fqn=f'RectangularH3.DotFiniteNarrow2039.FAOldGuideW{a}_{b}2039'
   suffix=''
   for i,(l,h) in enumerate(chunks):
    suffix+=f"""theorem bandCheck{i}_true2039 :
    rankBandCheck2039 oldArithmeticNumeric2039 (faOldGuideHit2039 guide2039)
      faOldGuideNoPaid2039 dp2039 {a} {b} {l} {h}=true := by decide +kernel

noncomputable def bandProof{i}_2039 : RankBandProof2039 PostDPFA2039 {a} {b} :=
  faOldGuideBand2039 guide2039 dp2039 {a} {b} {l} {h} bandCheck{i}_true2039

"""
   suffix+='noncomputable def bands2039 : List (RankBandProof2039 PostDPFA2039 '+f'{a} {b}) :=\n  ['+','.join(f'bandProof{i}_2039' for i in range(len(chunks)))+']\n\n'
   suffix+=f"""theorem width2039 : Box193 (AtWidth2039 PostDPFA2039 {a} {b}) :=
  box193A_of_rankBandMetadata2039 {a} {b} bands2039 (by decide +kernel)

noncomputable def widthRecord2039 : WidthBoxProof2039 PostDPFA2039 :=
  ⟨{a},{b},width2039⟩

"""
   names=[n for i in range(len(chunks)) for n in (f'bandCheck{i}_true2039',f'bandProof{i}_2039')]+['bands2039','width2039','widthRecord2039']
   suffix+='\n'.join(f'#print axioms {n}' for n in names)+'\n'+f'end {fqn}\n'
   bodies.append(prefix+suffix)
   types.extend([f'example : Box193 (AtWidth2039 PostDPFA2039 {a} {b}) := {fqn}.width2039',
          f'noncomputable example : WidthBoxProof2039 PostDPFA2039 := {fqn}.widthRecord2039'])
   for n in names:
    types.append(f'#check @{fqn}.{n}')
    prints.append(f'#print axioms {fqn}.{n}')
   windowInfo.append(dict(a=a,b=b,lo=lo,hi=hi,chunks=chunks,unchangedV1SourceSHA=H(s.encode()),unchangedLookupPrefixSHA=H(prefix.encode())))
  out[module+'.lean']=imp+'\n'.join(bodies)
  out[module+'Type.lean']=f'import {module}\n'+'''open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980 RectangularH3.DotFiniteCoverage2039
open RectangularH3.DotFiniteNarrow2039
'''+ '\n'.join(types+prints)+'\n'
  manifestGroups.append(dict(module=module,rankLabels=labels,windows=windowInfo))
 assert sum(x['rankLabels'] for x in manifestGroups)==3354
 manifest=dict(status='SOURCE ONLY, V1 BatchB excessive kernel memory, split literal checks <=80; original guide and DP unchanged',
   priorBatchManifestSHA=H(old['OLD-GUIDE-BATCH-MANIFEST-v1.json'].encode()),
   failedStrictLogSHA=H(failed.read_bytes()),groups=manifestGroups,outputs={n:H(s.encode()) for n,s in out.items()})
 out['OLD-GUIDE-BATCH-MANIFEST-v2.json']=json.dumps(manifest,indent=2)+'\n'
 return out
if __name__=='__main__':
 q=argparse.ArgumentParser();q.add_argument('--out',type=Path,required=True);a=q.parse_args()
 out=generate();assert a.out.is_dir()
 for n in out:assert not (a.out/n).exists(),n
 for n,s in out.items():
  with (a.out/n).open('x',encoding='utf-8') as f:f.write(s)
  print(n,len(s.encode()),H(s.encode()))
