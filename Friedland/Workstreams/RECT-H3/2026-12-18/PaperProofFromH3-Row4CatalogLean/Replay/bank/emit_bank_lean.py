#!/usr/bin/env python3
"""Emit kernel-checkable bank tables for a single receiver, from emit_catalog.py."""
import argparse,json
from pathlib import Path

P=argparse.ArgumentParser(description=__doc__)
P.add_argument('json',type=Path)
z=P.parse_args()
D=json.loads(z.json.read_text())
assert len(D['receivers'])==1
Z=D['receivers'][0]; A,B,C,R=(D[k] for k in ('a','b','c','rank'))
G=Z['receiver']; T=D['owner_counts'][G]; K=B-T; N=len(Z['bank_specs']); S=len(Z['columns'])
ns=f'Pilot{A}_{B}_{C}_R{G}'
def li(xs): return '['+','.join(map(str,xs))+']'
def arr(xs): return '#'+li(xs)
def some(x): return f'some {x}' if x is not None else 'none'
def cases(name,size,ty,entries,default):
    return f"def {name} (i : Fin {size}) : {ty} :=\n  match i.val with\n"+''.join(
        f'  | {j} => {q}\n' for j,q in enumerate(entries))+f'  | _ => {default}\n'
print(f"""import PairedCatalogBankArithmetic189
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split186.{ns}
""")
bs=Z['bank_specs']
print(cases('spec',N,'BankSpec',[
    '⟨'+','.join([*map(str,x['starts']),str(x['w']),*(li(x[k]) for k in ('u','v','o','i'))])+'⟩'
    for x in bs],'⟨0,0,0,0,[],[],[],[]⟩'))
print(cases('receipt',N,'List ℕ',[li(x['order']) for x in bs],'[]'))
print(cases('rawRow',S,'List (Option ℕ)',[li(map(some,(c['m'] for c in row))) for row in Z['columns']],'[]'))
for name,key in [('donorMass','m'),('successorMass','s'),('owner','donor'),('offset','tailIndex'),('seat','slot')]:
    print(f"def {name} (i : Fin {N}) : ℕ := ({arr(x[key] for x in bs)} : Array ℕ)[i.val]!")
print(f"""
def rawTag (i : Fin {N}) (j : ℕ) : Option ℕ := ((rawRow ⟨seat i % {S},by decide +revert⟩)[j]!).elim none some
""".replace(f'by decide +revert',f'Nat.mod_lt _ (by decide : 0 < {S})').replace('.elim none some',''))
print(f"""
set_option maxHeartbeats 1500000 in
theorem bankOK (i : Fin {N}) : BankOK {R} {B} (donorMass i) (successorMass i) {T}
    (donorMass i-({B}-successorMass i)) (spec i) := by
  fin_cases i <;> constructor <;> decide +kernel

theorem receiptSize (i : Fin {N}) : (receipt i).length={K} := by
  fin_cases i <;> decide +kernel

theorem receiptNodup (i : Fin {N}) : (receipt i).Nodup := by
  fin_cases i <;> decide +kernel

theorem receiptBound (i : Fin {N}) : (receipt i).all (fun j => j<{K})=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem tagCheck (i : Fin {N}) :
    ∀ u : BankIndex (spec i), rawTag i (receipt i)[bankCanonicalIndex u]! = bankCanonicalTag u := by
  fin_cases i <;> decide +kernel

#print axioms bankOK
#print axioms tagCheck
end RectangularH3.SmallWide.Split186.{ns}
""")
