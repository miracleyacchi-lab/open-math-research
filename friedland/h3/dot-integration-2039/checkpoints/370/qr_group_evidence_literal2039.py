"""Generate literal structural-only Lean plan evidence. No rank calculation.
One theorem uses the generic actual physical soundness. Do not compile
until all preceding generic source modules have passed strict/kernel/type.
"""
import json,argparse
from pathlib import Path
D=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('--bank-index',type=int,required=True)
parser.add_argument('--output',type=Path,required=True)
args=parser.parse_args()
z=next(x for x in json.loads((D/'QRGroupPlanEvidence2039.json').read_text()) if x["bankIndex"]==args.bank_index)
a,k,n,H,s,m,G,t,same=z["p"];assert not same
ng=z["groupCount"];g=z["groups"]
assert len(g)==ng and len(z['assign'])==(a-k)*(n-s)
def vec(xs):return '!['+','.join(map(str,xs))+']'
def optionU(v):return 'none' if v is None else f'some {v}'
def optionP(v):
 if v is None:return 'none'
 side,i,j=v
 return f'some (.{"inl" if side==0 else "inr"} ({i},{j}))'
def nested(rows,enc):return vec(vec(enc(x) for x in row) for row in rows)
cols=vec(w["col"] for w in g)
sup=vec(w["supportMask"] for w in g)
good=vec(w["goodMask"] for w in g)
asn=vec(optionU(u) for u in z["assign"])
evA=nested((w["assigned"] for w in g),optionU)
evP=nested((w["privateRow"] for w in g),optionP)
evL=nested((w["lastRow"] for w in g),lambda x:"true" if x else "false")
evT=vec(optionP(w["targetPrivate"]) for w in g)
ns=f'QRDistinctEvidence{args.bank_index}2039'
src=f"""import QRDistinctPlanEvidenceV2_2039
import Mathlib.Data.Fin.VecNotation

/- Actual old QR bank key {args.bank_index} structural coordinate allocation only.
   Each source group has explicit assigned/private/last/target-private
   labels. Ten exact kernel checks, no dense rank computation. -/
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

def ev : QRGroupPlanEvidence2039 pair plan where
  assigned:={evA}
  privateRow:={evP}
  lastRow:={evL}
  targetPrivate:={evT}

theorem ok : QRGroupEvidenceOK2039 pair plan ev := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem witness : QRLocalWitness2039 pair:=
  qrGroupEvidenceSound2039 pair plan ev ok

#print axioms ok
#print axioms witness
end RectangularH3.FAOriginalQR2039.{ns}
"""
args.output.write_text(src)
print(args.bank_index,z["p"],ng,len(z["assign"]),len(src))
