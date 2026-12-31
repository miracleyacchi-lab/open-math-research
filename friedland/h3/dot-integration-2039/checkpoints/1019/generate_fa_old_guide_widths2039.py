#!/usr/bin/env python3
"""Source-only assembly from pinned frozen metadata. No rank/predicate search; no Lean."""
from pathlib import Path
from hashlib import sha256
import argparse,csv,json,re
from collections import Counter
R=Path('/workspace/scratch/2ad3bf610b58')
W=R/'h3-dot-fa-window'
PINS={
'FA-census-arithmetic-v2.tsv':'c3cbd2cced5560c1524f07713cf827ee2908850075422cf3fda175ab4d4ecf1b',
'FA-hard-checked.tsv':'f43475dc27754bb56a0d0040b92f09e7dd9930b9aed1696340578d9077c13d5f',
'FA-flow-charge-checked.tsv':'6e1f4f013d42e378900d7cb22a216619774e67f4b6efc0780c6fe00ea63d5dae',
'FA-DP29-positive.tsv':'4a05ef984ca9641262f1d39165f9f9470bac78225a6e74d66d91f0f16229e2ea',
'FA-DP29-exact-cycle-500-10081-positive.tsv':'1eeb55cce595ebc5a748a5f131aa6c4da9a3930e8a598e891c801863592642ff',
'FA-Hall38-vs-Flow38.tsv':'43f684901078a5aea22c521b7555646b5c9682ad1ffc262d0f2d6023c83204c2',
'FA-arithmetic-survivors.json':'ae6e3374ce251445d475a8668e8e017b33870c1ef86a0ea6eef3d06d90549fcf'}
H=lambda p:sha256(p.read_bytes()).hexdigest()
for n,h in PINS.items(): assert H(W/n)==h,(n,H(W/n),h)
def rows(n): return list(csv.DictReader((W/n).open(),delimiter='\t'))
def key(x):return tuple(map(int,[x['a'],x['b'],x['r']]))
def table(n):
 D={}
 for x in rows(n):
  k=key(x);assert k not in D,k;D[k]=x
 return D
A=table('FA-census-arithmetic-v2.tsv'); Hd=table('FA-hard-checked.tsv')
C=table('FA-flow-charge-checked.tsv')
D=table('FA-DP29-positive.tsv')
for k,v in table('FA-DP29-exact-cycle-500-10081-positive.tsv').items():
 assert k not in D;D[k]=v
T=table('FA-Hall38-vs-Flow38.tsv')
S={tuple(x[i] for i in [0,1,3]) for x in json.loads((W/'FA-arithmetic-survivors.json').read_text())}
WIDTHS=[(13,39),(14,43),(15,45),(17,54),(18,53),(18,57),(18,58),(18,59),(18,60),(19,55),(20,59),(20,61),(20,63),(21,61),(24,49)]
def classify(a,b,r):
 k=a,b,r;E=a*b-r;L=a+b-2
 c=min((a-1)*(b-1)-1,r*L//E);lo=max(b+1,(r-1)*L//(E+1)+1)
 if k in A:
  x=A[k];assert int(x['cHigh'])==c and int(x['E'])==E and int(x['L'])==L
  status=x['status'];v=x['witness_or_tri']
  if status in ('literal_rate_fails','literal_tail_fails'):return status,None,None
  if status=='done1161_acceptsV':
   j,t=map(int,re.fullmatch(r'j=(\d+),t=(\d+)',v).groups())
   return 'bank',f'.bank {j} {t}',None
  if status=='paid1127_at1126':
   return 'ridge',f'.ridge {int(v)}',None
  if status=='paid985_bill':
   j,x,y=map(int,re.fullmatch(r'j=(\d+),x=(\d+),y=(\d+),(?:feas|fan)',v).groups())
   assert x<=E<=y
   return 'fc985',f'.fc985 {j} {x} {y}',None
  raise ValueError((k,status,v))
 if k in D:
  assert int(D[k]['cHigh'])==c and int(D[k]['E'])==E
  j,w=map(int,[D[k]['k'],D[k]['w']]);assert j in (2,3,4)
  return 'DP',None,(j,w)
 if k in Hd and Hd[k]['status']!='hard_true_numeric':
  assert int(Hd[k]['cHigh'])==c
  return 'Hard','.hard',None
 if k in C and C[k]['status']=='Flow66':
  assert int(C[k]['cHigh'])==c
  return 'Flow','.flow',None
 if k in T and T[k]['status']=='literal_formula_candidate':
  assert int(T[k]['cHigh'])==c
  return 'TwoLite','.twoLite',None
 assert k not in S and (lo>c or c<L+5),(k,'unsupported/missing')
 return 'endpoint-fail',None,None
def produce(a,b):
 lo=a*b//2+1;hi=min(931,a*b-3*b-1)
 module=f'FAOldGuideW{a}_{b}V1_2039';namespace=f'FAOldGuideW{a}_{b}2039'
 jobs=[classify(a,b,r) for r in range(lo,hi+1)]
 counts=Counter(t for t,_,_ in jobs)
 entries=['none' if p is None else f'some ({p})' for _,p,_ in jobs]
 dp=[(r,v) for r,(_,_,v) in zip(range(lo,hi+1),jobs) if v is not None]
 data=',\n  '.join(','.join(entries[i:i+8]) for i in range(0,len(entries),8))
 branches='\n'.join(f'    | {r} => some ({j},{w})' for r,(j,w) in dp)
 source=f"""import FAOldGuideV1_2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.{namespace}
open RectangularH3.DotFiniteCoverage2039
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def guideRows2039 : Array (Option FAOldGuide2039) := #[
  {data}]

def guide2039 : FAOldGuideLookup2039 := fun x =>
  if x.a={a} ∧ x.b={b} ∧ {lo}≤x.r then
    (guideRows2039[x.r-{lo}]?).getD none
  else none

def dp2039 : ExecutableDPWitness2039 := fun x =>
  if x.a={a} ∧ x.b={b} then
    match x.r with
{branches}
    | _ => none
  else none

theorem bandCheck_true2039 :
    rankBandCheck2039 oldArithmeticNumeric2039 (faOldGuideHit2039 guide2039)
      faOldGuideNoPaid2039 dp2039 {a} {b} {lo} {hi}=true := by decide +kernel

noncomputable def bandProof2039 : RankBandProof2039 PostDPFA2039 {a} {b} :=
  faOldGuideBand2039 guide2039 dp2039 {a} {b} {lo} {hi} bandCheck_true2039

theorem width2039 : Box193 (AtWidth2039 PostDPFA2039 {a} {b}) :=
  box193A_of_rankBandMetadata2039 {a} {b} [bandProof2039] (by decide +kernel)

noncomputable def widthRecord2039 : WidthBoxProof2039 PostDPFA2039 :=
  ⟨{a},{b},width2039⟩

#print axioms bandCheck_true2039
#print axioms bandProof2039
#print axioms width2039
#print axioms widthRecord2039
end RectangularH3.DotFiniteNarrow2039.{namespace}
"""
 ty=f"""import {module}
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980 RectangularH3.DotFiniteCoverage2039
open RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteNarrow2039.{namespace}
example : Box193 (AtWidth2039 PostDPFA2039 {a} {b}) := width2039
noncomputable example : WidthBoxProof2039 PostDPFA2039 := widthRecord2039
#check @bandCheck_true2039
#check @bandProof2039
#check @width2039
#check @widthRecord2039
#print axioms bandCheck_true2039
#print axioms bandProof2039
#print axioms width2039
#print axioms widthRecord2039
"""
 return {module+'.lean':source,module+'Type.lean':ty},dict(a=a,b=b,lo=lo,hi=hi,labels=hi-lo+1,counts=dict(counts))
def generate(which):
 if which=='pilot':selection=WIDTHS[:1]
 elif which=='remaining':selection=WIDTHS[1:]
 else: raise ValueError(which)
 out={};summ=[]
 for a,b in selection:
  m,s=produce(a,b);assert not set(m)&set(out);out.update(m);summ.append(s)
 pins={n:sha256(s.encode()).hexdigest() for n,s in out.items()}
 manifest=json.dumps(dict(status='SOURCE ONLY, frozen planning witnesses; no actual Lean acceptance',metadataPins=PINS,widths=summ,outputs=pins),indent=2)+'\n'
 out['OLD-GUIDE-DATA-MANIFEST-'+which+'.json']=manifest
 return out
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--mode',choices=['pilot','remaining'],required=True)
 p.add_argument('--out',type=Path,required=True);a=p.parse_args()
 out=generate(a.mode)
 assert a.out.is_dir()
 for n in out:assert not (a.out/n).exists(),n
 for n,s in out.items():
  with (a.out/n).open('x',encoding='utf-8') as f:f.write(s)
  print(n,len(s.encode()),sha256(s.encode()).hexdigest())
