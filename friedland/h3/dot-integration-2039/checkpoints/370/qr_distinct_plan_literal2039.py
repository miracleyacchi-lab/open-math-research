"""Generate concise literal structural plan Lean source from frozen metadata.
No matrix rank/inverse generation. DO NOT compile until generic soundness passes.
"""
import json,argparse
from pathlib import Path
D=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('--bank-index',type=int,required=True)
parser.add_argument('--output',type=Path,required=True)
args=parser.parse_args()
z=next(x for x in json.loads((D/"QRDistinctGroupPlan2039.json").read_text()) if x["index"]==args.bank_index)
a,k,n,H,s,m,G,t,same=z["p"];assert not same
Us=[(i,j) for i in range(k,a) for j in range(s,n)]
assign={u:None for u in Us};groups=[]
for j,gs in enumerate(z['columns']):
 for g in gs:
  idx=len(groups)
  if g['markedCol']:
   support=set(g['bottom']);rows=support|{0}
  else:
   support=set(g['topUnique'])|({g['topShared']} if g['topShared'] is not None else set())
   rows=support|set(g['bottom'])
   for i in g['bottom']:
    assert assign[i,j] is None;assign[i,j]=idx
  good={(i,v) for i in rows for v in range(m)}
  if t and 1 in g['topUnique']:good|={(i,0) for i in range(a)}
  groups.append((j,sum(1<<i for i in support),sum(1<<(i*m+v) for i,v in good)))
ng=len(groups);assert len(Us)+ng==a*n-H-s
def vec(xs):return '!['+','.join(map(str,xs))+']'
cols=vec(g[0] for g in groups);sup=vec(g[1] for g in groups);good=vec(g[2] for g in groups)
asn=vec('none' if assign[u] is None else 'some '+str(assign[u]) for u in Us)
ns=f'QRDistinctPlan{args.bank_index}2039'
src=f"""import QRDistinctPlanSound2039
import Mathlib.Data.Fin.VecNotation

/- Exact fixed structural coordinate allocation from old QR bank key {args.bank_index}.
No rank computation; proof invokes the original physical plan soundness. -/
namespace RectangularH3.FAOriginalQR2039.{ns}
open RectangularH3.FBOriginalV24
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def pair : QRPairSpec2039 where
  a:={a}
  k:={k}
  src:=⟨{n},{H},{s}⟩
  dst:=⟨{m},{G},{t}⟩
  same:=false
  hk:=by decide +kernel
  gate:=by decide +kernel

def supportMask : Fin {ng}→ℕ:={sup}
def goodMask : Fin {ng}→ℕ:={good}

def plan : QRGroupPlanData2039 pair where
  ng:={ng}
  leaderCol:={cols}
  support g:=Finset.univ.filter (fun i=>Nat.testBit (supportMask g) i.val=true)
  assign:={asn}
  good g:=Finset.univ.filter (fun d=>Nat.testBit (goodMask g) (d.1.val*{m}+d.2.val)=true)

theorem ok : QRGroupPlanOK2039 pair plan := by decide +kernel

theorem witness : QRLocalWitness2039 pair:=qrDistinctPlanSound2039 pair plan ok

#print axioms ok
#print axioms witness
end RectangularH3.FAOriginalQR2039.{ns}
"""
args.output.write_text(src)
print(args.bank_index,z['p'],ng,len(Us),len(src))
