"""One source-only regular literal QR layout count/class certificate.
No actual ranks, no proof rerun. Exact class-key subset from frozen prior bank.
"""
import argparse,json
from pathlib import Path
D=Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument('--ledger-index',type=int,required=True)
ap.add_argument('--output',type=Path,required=True)
args=ap.parse_args()
z=next(x for x in json.loads((D/'QRClassDispatchRoster2039.json').read_text()) if x['ledger_index']==args.ledger_index)
assert z["mode"]=="regular"
a,b,c,r,t,k=(z[f] for f in ('a','b','c','r','t','k'))
_,x,y=z['count'];[[n,H,ss],[l,h,s0],[u,v,s1]]=z['shape'];assert ss==1 and s0==s1==0
bank=[]
def raw(s,t,flag):return '⟨'+str(a)+','+str(k)+',⟨'+','.join(map(str,z["shape"][s]))+'⟩,⟨'+','.join(map(str,z["shape"][t]))+'⟩,'+('true' if flag else 'false')+'⟩'
for g,idx in z["same"]:bank.append(raw(g,g,True))
for g,j,idx in z["distinct"]:bank.append(raw(g,j,False))
ns=f'QRRegularDispatch{args.ledger_index}2039'
code=f"""import QRRegularLayoutData2039

/- Literal regular QR layout {a}x{b}x{c};r{r}, exact original
   class shape keys only. No rank theorem except conditional local offer. -/
namespace RectangularH3.FAOriginalQR2039.{ns}

def shapes : QRRegularShapes2039 := ⟨{n},{H},{l},{h},{u},{v}⟩
theorem countOK : QRRegularCountsOK2039 shapes {a} {b} {r} {k} {x} {y} := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

def layout : QRLayout2039 {a} {b} {r} {k} ({x}+{y}) :=
  qrRegularLayout2039 shapes countOK

def bank : List QRRawPairKey2039 := [{','.join(bank)}]

theorem sameCover : ∀g:Fin 3,0<qrTableCount2039 {k} {x} {y} g→
    (⟨{a},{k},qrRegularClassShape2039 shapes g,qrRegularClassShape2039 shapes g,true⟩:QRRawPairKey2039)∈bank := by
  decide +kernel

theorem distinctCover : ∀g j:Fin 3,0<qrTableCount2039 {k} {x} {y} g→0<qrTableCount2039 {k} {x} {y} j→
    (g≠j∨2≤qrTableCount2039 {k} {x} {y} g)→
    (⟨{a},{k},qrRegularClassShape2039 shapes g,qrRegularClassShape2039 shapes j,false⟩:QRRawPairKey2039)∈bank := by
  decide +kernel

theorem allCover : ∀i j,qrLayoutPairKey2039 layout i j∈bank :=
  qrRegularLayoutCoverage2039 shapes countOK bank sameCover distinctCover

#print axioms countOK
#print axioms sameCover
#print axioms distinctCover
#print axioms allCover
end RectangularH3.FAOriginalQR2039.{ns}
"""
args.output.write_text(code)
print(z['ledger_index'],a,b,c,r,len(bank),len(code))
