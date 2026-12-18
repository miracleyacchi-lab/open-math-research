import argparse,hashlib,json
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('receipt',type=Path)
p.add_argument('--receiver',type=int,choices=range(16),required=True)
p.add_argument('--plain',action='store_true',help='Use an unpacked lookup array, as in the first R1 build.')
a=p.parse_args()
buf=a.receipt.read_bytes()
sig=hashlib.sha256(buf).hexdigest()
assert sig=='28eff2d8a381e4a993a6ba113bfe2dd3d12e1d1cfbed30defff0d09971ad54fd'
d=json.loads(buf)
assert [d[k] for k in ('a','b','c','rank')]==[16,71,131,689]
M=d['owner_counts']
assert M==[43]*15+[44]
g=a.receiver
prev=(g-1)%16
k=d['b']-M[g]
q=M[g]+M[prev]
w=d['c']-q
R=d['rank']
rows=[]
assign=[0]*R
seen={}
for i,s in enumerate(d['receivers'][g]['slots']):
    row=list(s['completion'])
    for t in s['tickets']:
        comb=t['combination']
        row.extend([t['eval']]*(1+len(t['pure'])+(comb['dimension'] if comb else 0)))
    assert len(row)==k
    for x in row:
        assert 0<=x<R
        assert all(not(43*j<=x<43*j+M[j]) for j in (g,prev))
        assert seen.get(x,i)==i
        seen[x]=i
        assign[x]=i
    rows.append(row)
assert len(rows)==w
src='''import PairedIntervalThird187
import PairedOrdinaryThird0186
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Paired187.Ordinary
open Matrix MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Paired186
open RectangularH3.SmallWide.Paired186.Ordinary
noncomputable section

def labels@G@ (i : Fin @W@) : List ℕ :=
  match i.val with
'''
src+=''.join('  | '+str(i)+' => ['+','.join(map(str,row))+']\n' for i,row in enumerate(rows))+'  | _ => []\n\n'
if a.plain:
    src+='def rawSlot@G@ (x : ℕ) : ℕ := (#['+','.join(map(str,assign))+'] : Array ℕ)[x]!\n\n'
else:
    assert w<=64
    packed=[sum(x*64**q for q,x in enumerate(assign[j:j+16])) for j in range(0,R,16)]
    assert [packed[j//16]//64**(j%16)%64 for j in range(R)]==assign
    src+='def rawSlot@G@ (x : ℕ) : ℕ := (#['+','.join(map(str,packed))+'] : Array ℕ)[x/16]! / 64^(x%16) % 64\n\n'
src+='''def data@G@ : ThirdReceipt 131 mass next (@G@ : Fin 16) :=
  ⟨labels@G@,rawSlot@G@⟩

set_option maxHeartbeats 2000000 in
theorem checks@G@ (i : Fin @W@) : data@G@.check start 689 @K@ i := by
  fin_cases i <;> unfold ThirdReceipt.check <;> decide +kernel

def mark@G@ (i : Fin @W@) (j : Fin @K@) : Fin 689 :=
  data@G@.mark checks@G@ i j

theorem mark@G@_readback (i : Fin @W@) (j : Fin @K@) :
    (mark@G@ i j).val=(labels@G@ i)[j.val]! :=
  data@G@.mark_readback checks@G@ i j

theorem ordinary@G@_third (T : Fin @Q@ ⊕ Fin @W@ ≃ Fin 131) :
    ∃ q : RawVar 689 131 → ℂ,
      (pivotBlock T ((markRows (b:=131) (thirdHead roster next noFixed @G@)).map (eval q))).det=1 ∧
      ∀ i j, vecMul (fun l => q (mark@G@ i j,l))
        ((polyHead T (markRows (thirdHead roster next noFixed @G@))).map (eval q))=axis i :=
  data@G@.specialize checks@G@ roster (by intro u j; rfl) noFixed T (by decide)

#print axioms mark@G@_readback
#print axioms ordinary@G@_third
end
end RectangularH3.SmallWide.Paired187.Ordinary
'''
for token,value in [('G',g),('K',k),('W',w),('Q',q)]:
    src=src.replace(f'@{token}@',str(value))
Path(f'PairedOrdinaryThird{g}187.lean').write_text(src)
Path(f'ThirdReceipt{g}187.json').write_text(json.dumps(dict(
    input_sha256=sig,receiver=g,width=w,cols=k,pivot=q,marks=rows),separators=(',',':'))+'\n')
print(f'receiver={g} pivot={q} width={w} columns_per_seat={k} total={w*k} used={len(seen)} sha256={sig}')
