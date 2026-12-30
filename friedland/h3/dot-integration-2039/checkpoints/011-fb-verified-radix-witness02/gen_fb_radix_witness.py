#!/usr/bin/env python3
"""Generate source-only Lean exact packed inverse proofs for frozen local M0.
No new matrix/rank choice. Use 0..18 index into the original fixed pair ledger.
This proves modular inverse of literal M0 only; later physical-entry bridge
must verify M0 is the selected matrix of actual velocities.
"""
from pathlib import Path
import hashlib,numpy as np,sys
R=Path(__file__).resolve().parent
P=1009;B=1<<30;A_BASE=1<<10
inp=R/'v24_last3_fixed_inverse.npz'
assert hashlib.sha256(inp.read_bytes()).hexdigest()=="ad9d7a7d05f9bcc7f1000550c9180b23724ec00be5ec95d22085779ce61966e7"
z=int(sys.argv[1]);data=np.load(inp)
a=data[f'{z:02d}_M0'].astype(np.int64);c=data[f'{z:02d}_Minv'].astype(np.int64)
n=a.shape[0];assert a.shape==c.shape==(n,n) and n>0
D=a@c
assert np.array_equal(D%P,np.eye(n,dtype=np.int64))
assert n*(A_BASE-1)**2<B and np.max(D)<B
def pack(r,w):return sum(int(x)<<(w*i) for i,x in enumerate(r))
def array(name,vals):return 'def '+name+' : Array Nat := #[\n  '+',\n  '.join(hex(x)for x in vals)+'\n]\n'
mod=f'FBRadixWitness{z:02d}'
s=f'''import FBRadixProduct
open Matrix
open scoped BigOperators
namespace RectangularH3.FBOriginalV24.{mod}
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
'''
s+=array('rawA',[pack(row,10)for row in a])
s+=array('packedC',[pack(row,30)for row in c])
s+=array('packedD',[pack(row,30)for row in D])
s+=f'''
def A (i j : Fin {n}) : Nat := radixDigit {A_BASE} (rawA[i.val]!) j
def PC (i : Fin {n}) : Nat := packedC[i.val]!
def PD (i : Fin {n}) : Nat := packedD[i.val]!
theorem capA (i j : Fin {n}) : A i j ≤ 1023 := by
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < {A_BASE}))
theorem capC : ∀ i j : Fin {n}, radixDigit {B} (PC i) j ≤ 1023 := by decide +kernel
theorem capPC : ∀ i : Fin {n}, PC i < {B}^{n} := by decide +kernel
theorem capPD : ∀ i : Fin {n}, PD i < {B}^{n} := by decide +kernel
theorem residueD : ∀ i j : Fin {n}, radixDigit {B} (PD i) j % 1009 = (if i=j then 1 else 0) := by decide +kernel
theorem checkedProduct : ∀ i : Fin {n}, (∑ k, A i k * PC k) = PD i := by decide +kernel
theorem inverse : natZMatrix 1009 A *
    natZMatrix 1009 (fun i j : Fin {n} => radixDigit {B} (PC i) j) = 1 :=
  radix_inverse_digits (p:=1009) {B} 1023 1023 A PC PD
    (by decide +kernel) (by decide +kernel) capA capC capPC capPD residueD checkedProduct
#print axioms capC
#print axioms capPC
#print axioms capPD
#print axioms residueD
#print axioms checkedProduct
#print axioms inverse
end RectangularH3.FBOriginalV24.{mod}
'''
out=R/(mod+'.lean');out.write_text(s)
print(z,n,out.name,len(s),hashlib.sha256(s.encode()).hexdigest())
