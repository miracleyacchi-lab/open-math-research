#!/usr/bin/env python3
"""Generate fixed exact source/receiver pivot inverses from pair02 ledger.
Same original literal points; no new rank/pivot search."""
from pathlib import Path
import json,numpy as np,hashlib
R=Path(__file__).resolve().parent
p=R/'v24_last3_fixed_inverse.npz'
assert hashlib.sha256(p.read_bytes()).hexdigest()=="ad9d7a7d05f9bcc7f1000550c9180b23724ec00be5ec95d22085779ce61966e7"
q=json.loads((R/'v24_last3_original.json').read_text())['results'][2]
data=np.load(p);pref='02_'
x=data[pref+'xs'].astype(np.int64);y=data[pref+'ys'].astype(np.int64)
rx=data[pref+'xr'].astype(np.int64);ry=data[pref+'yr'].astype(np.int64)
A=(x[:,:,None]*y[:,None,:]).reshape(71,100)%1009
B=(rx[:,:,None]*ry[:,None,:]).reshape(20,25)%1009
As=np.vstack([A,np.eye(1,100,0,dtype=np.int64)])
A0=A[:,[4*i+j for i in range(6,25)for j in range(1,4)]]
pA=q['free_pivot_rows'];pB=q['receiver_radial_pivots'];pS=q['sender_radial_pivots']
assert len(pA)==57 and len(pB)==20 and len(pS)==72
pairs=[('FBPivotA02',A0[pA,:],data[pref+'invA0'].astype(np.int64)),
       ('FBPivotB02',B[:,pB].T,data[pref+'invB'].T.astype(np.int64)),
       ('FBPivotRadial02',As[:,pS],data[pref+'invAs'].astype(np.int64))]
for name,a,c in pairs:
 n=a.shape[0];assert a.shape==c.shape==(n,n)
 D=a@c
 assert np.array_equal(D%1009,np.eye(n,dtype=np.int64))
 def pack(r,w):return sum(int(x)<<(w*i)for i,x in enumerate(r))
 def arr(nm,vs):return 'def '+nm+' : Array Nat := #[\n  '+',\n  '.join(hex(x)for x in vs)+'\n]\n'
 s=f'''import FBRadixProduct
open Matrix
open scoped BigOperators
namespace RectangularH3.FBOriginalV24.{name}
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
'''
 s+=arr('rawA',[pack(row,10)for row in a])
 s+=arr('packedC',[pack(row,30)for row in c])
 s+=arr('packedD',[pack(row,30)for row in D])
 s+=f'''
def A (i j : Fin {n}) : Nat := radixDigit 1024 (rawA[i.val]!) j
def PC (i : Fin {n}) : Nat := packedC[i.val]!
def PD (i : Fin {n}) : Nat := packedD[i.val]!
theorem capA (i j : Fin {n}) : A i j ≤ 1023 := by
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1024))
theorem capC : ∀ i j : Fin {n}, radixDigit 1073741824 (PC i) j ≤ 1023 := by decide +kernel
theorem capPC : ∀ i : Fin {n}, PC i < 1073741824^{n} := by decide +kernel
theorem capPD : ∀ i : Fin {n}, PD i < 1073741824^{n} := by decide +kernel
theorem residueD : ∀ i j : Fin {n}, radixDigit 1073741824 (PD i) j % 1009 = (if i=j then 1 else 0) := by decide +kernel
theorem checkedProduct : ∀ i : Fin {n}, (∑ k, A i k * PC k) = PD i := by decide +kernel
theorem inverse : natZMatrix 1009 A *
    natZMatrix 1009 (fun i j : Fin {n} => radixDigit 1073741824 (PC i) j) = 1 :=
  radix_inverse_digits (p:=1009) 1073741824 1023 1023 A PC PD
    (by decide +kernel) (by decide +kernel) capA capC capPC capPD residueD checkedProduct
#print axioms inverse
end RectangularH3.FBOriginalV24.{name}
'''
 (R/(name+'.lean')).write_text(s);print(name,n,len(s),hashlib.sha256(s.encode()).hexdigest())
