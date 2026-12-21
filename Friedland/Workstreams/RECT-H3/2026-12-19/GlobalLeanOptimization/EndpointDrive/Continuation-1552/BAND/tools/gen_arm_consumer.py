"""Pin and normalize one actual BAND arm on the canonical new receipt."""
from pathlib import Path
import hashlib
import numpy as np
import sys
p=Path(__file__).resolve().parent.parent
fn=p.parent.parent/'h3-publish-1445/CoordinateCandidate/BAND-coordinate-seed1.npz'
assert hashlib.sha256(fn.read_bytes()).hexdigest()=='818247ae39623db5ccd19bcae0eea89db02f68d39104bcd451c330580cdc58cd'
z=np.load(fn,allow_pickle=False)
mark=int(sys.argv[1]); seg=int(sys.argv[2]); assert 0<=mark<17 and 0<=seg<4
A=z['arms'][mark].astype(np.int64);H=z['local_H'][mark].astype(np.int64)
R=A.copy();U=np.eye(24,dtype=np.int64);js=[]
for c in range(34):
    k=len(js)
    if k==24:break
    t=np.flatnonzero(R[k:,c])
    if not t.size:continue
    t=k+t[0]
    R[[k,t]]=R[[t,k]]; U[[k,t]]=U[[t,k]]
    vi=pow(int(R[k,c]),-1,1009)
    R[k]=R[k]*vi%1009;U[k]=U[k]*vi%1009
    z=R[:,c].copy();z[k]=0
    R=(R-np.outer(z,R[k]))%1009;U=(U-np.outer(z,U[k]))%1009
    js.append(c)
assert len(js)==24
fs=np.array([c for c in range(34) if c not in js])
pp=np.array(js+list(fs)); assert np.array_equal(H[fs],np.eye(10))
assert np.array_equal(R[:,js],np.eye(24)) and np.array_equal(R[:,fs],-H[js]%1009)
M=U@A;assert np.array_equal(M%1009,R)
def arr(v):return '#['+','.join(str(int(x)) for x in v)+']'
def words(a,w):return '#['+','.join(hex(sum(int(q)<<(w*i) for i,q in enumerate(row))) for row in a)+']'
base=f'''import BandArmPhysicalRead1522
namespace RectangularH3.BandCoordinate1522.M{mark}Norm
open RectangularH3.BandCoordinate1458 RectangularH3.BandCoordinate1522
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
'''
base+=f'''def ad : Array Nat := {words(A,26)}
def rd : Array Nat := {words(R,10)}
def ud : Array Nat := {words(U,10)}
def aw (i : Fin 24) : Nat := ad[i.val]!
def am (i : Fin 24) (k : Fin 34) : Nat := (aw i >>> (26*k.val)) % 67108864
def res (i : Fin 24) (k : Fin 34) : Nat := (rd[i.val]! >>> (10*k.val)) % 1024
def u (i j : Fin 24) : Nat := (ud[i.val]! >>> (10*j.val)) % 1024
theorem aw_read : ∀ i : Fin 24, pack beta (List.ofFn (am i)) = aw i := by decide +kernel
theorem am_bound : ∀ (i : Fin 24) (k : Fin 34), am i k ≤ 1023 := by decide +kernel
theorem res_bound : ∀ i k, res i k < 1009 := by decide +kernel
private def p : Array Nat := {arr(pp)}
private def ip : Array Nat := {arr(np.argsort(pp))}
def idx (i : Fin 34) : Fin 34 := ⟨p[i.val]! % 34, Nat.mod_lt _ (by decide)⟩
def invIdx (i : Fin 34) : Fin 34 := ⟨ip[i.val]! % 34, Nat.mod_lt _ (by decide)⟩
private theorem l : ∀ i, invIdx (idx i) = i := by decide +kernel
private theorem r : ∀ i, idx (invIdx i) = i := by decide +kernel
def ce : Fin 24 ⊕ Fin 10 ≃ Fin 34 := finSumFinEquiv.trans (Equiv.mk idx invIdx l r)
end RectangularH3.BandCoordinate1522.M{mark}Norm
'''
(p/f'BandArmNormData{mark}1522.lean').write_text(base)
lo=seg*6;hi=lo+6
base=f'''import BandArmNormData{mark}1522
import BandArmMark{mark}Rows{lo}to{hi}1522
namespace RectangularH3.BandCoordinate1522.M{mark}Norm.T{lo}
open RectangularH3.BandCoordinate1522 RectangularH3.BandCoordinate1522.M{mark}Norm
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def row (i : Fin 6) : Fin 24 := ⟨{lo}+i.val, by omega⟩
private def qd : Array Nat := {words(M[lo:hi]//1009,16)}
def q (i : Fin 6) (k : Fin 34) := (qd[i.val]! >>> (16*k.val)) % 65536
private theorem checks : ∀ (i : Fin 6), (∑ j : Fin 24, u (row i) j * aw j) =
    pack beta (List.ofFn (res (row i))) + 1009 * pack beta (List.ofFn (q i)) := by
  decide +kernel
theorem norm (i : Fin 6) (k : Fin 34) :
    (∑ j : Fin 24, (u (row i) j : ZMod 1009) * (am j k : ZMod 1009)) = (res (row i) k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    (fun i => u (row i)) am (fun i => res (row i)) q aw aw_read
    (by
      intro i k
      calc
        _ ≤ ∑ _j : Fin 24, 1023*1023 := by
          apply Finset.sum_le_sum
          intro j _
          exact Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) (am_bound j k)
        _ < beta := by decide +kernel)
    (fun i => res_bound (row i))
    (by
      intro i k
      have hq : q i k < 65536 := Nat.mod_lt _ (by decide)
      have hr := res_bound (row i) k
      change _ < 67108864
      omega)
    checks i k
theorem arm_part : ∀ (i : Fin 6) (k : Fin 34),
    M{mark}R{lo}.res (i : Fin 6) k = am (row i) k := by decide +kernel
#print axioms norm
#print axioms arm_part
end RectangularH3.BandCoordinate1522.M{mark}Norm.T{lo}
'''
(p/f'BandArmNorm{mark}T{lo}1522.lean').write_text(base)
