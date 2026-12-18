import json
from pathlib import Path
d=json.loads(Path('/tmp/h3-split-r2-nested-third170/Receipt.json').read_text())
my=[]
for s in d['seats']:
 t=next(i for i,r in enumerate(s['tickets']) if r['combination'] is not None)
 donor=s['tickets'][t]['owner']
 B=[[] for _ in range(4)]
 for i,r in enumerate(s['rows']):
  k=r['kind']
  if k=='completion': block=2
  elif r['ticket']==t:block=int(k=='combination')
  else:block=3 if s['tickets'][r['ticket']]['owner']==(donor+1)%15 else 2
  B[block].append(i)
 B[0].append(B[0].pop(0))
 assert sorted(sum(B,[]))==list(range(27))
 my.append(B)
def arr(xs):return '#['+','.join(map(str,xs))+']'
src='''import SplitR2Reindex172

namespace RectangularH3.SmallWide.Split169

'''
for i,n in enumerate(['DonorUnit','DonorSurvivor','External','Reserved']):
 src+=f'def r2{n}Bank (s : Fin 12) : Array (Fin 27) :=\n  ({arr([arr(b[i]) for b in my])} : Array (Array (Fin 27)))[s.val]!\n\n'
src+='''
abbrev R2NestedBank (s : Fin 12) :=
  (Fin (r2DonorUnitBank s).size ⊕ Fin (r2DonorSurvivorBank s).size) ⊕
    (Fin (r2ExternalBank s).size ⊕ Fin (r2ReservedBank s).size)

def r2BankToReceipt (s : Fin 12) : R2NestedBank s → Fin 27 :=
  Sum.elim (Sum.elim (fun i => (r2DonorUnitBank s)[i.val])
                    (fun i => (r2DonorSurvivorBank s)[i.val]))
           (Sum.elim (fun i => (r2ExternalBank s)[i.val])
                    (fun i => (r2ReservedBank s)[i.val]))

set_option maxHeartbeats 3000000 in
theorem r2BankBijective (s : Fin 12) : Function.Bijective (r2BankToReceipt s) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  fin_cases s <;> decide +kernel

noncomputable def r2NestedBankEquiv (s : Fin 12) : R2NestedBank s ≃ Fin 27 :=
  Equiv.ofBijective (r2BankToReceipt s) (r2BankBijective s)

/-- A banked rank chart may use this exact order (rather than a new chart).
The direction of the equivalence is bank to physical receipt. -/
def r2BankThird (s : Fin 12) (j : R2NestedBank s) : Fin 593 :=
  r2NestedThird s (r2BankToReceipt s j)

def r2BankMiddle (s : Fin 12) (j : R2NestedBank s) : Option ℕ :=
  r2ReceiptMiddleLiteral s (r2BankToReceipt s j)

#print axioms r2BankBijective
#print axioms r2NestedBankEquiv
end RectangularH3.SmallWide.Split169
'''
Path('SplitR2Banks172.lean').write_text(src)
