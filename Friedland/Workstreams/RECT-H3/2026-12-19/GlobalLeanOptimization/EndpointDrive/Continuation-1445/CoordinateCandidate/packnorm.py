from pathlib import Path
import numpy as np
from trial import rref
p=Path(__file__).resolve().parent
a=np.load(p/'BAND-coordinate-seed1.npz',allow_pickle=False)
X,Y,W,J=(a[k].astype(np.int64) for k in ('mark_x','mark_y','W','pair_pivots'))
A=X[:,W[:,0]]*Y[:,W[:,1]];_,E=rref(np.hstack([A[:,J],np.eye(17,dtype=np.int64)]),cols=17)
# rref's left part is identity; last 17 columns are the actual eliminator.
D,_=rref(np.hstack([A[:,J],np.eye(17,dtype=np.int64)]),cols=17)
Q=D[:,17:]@A//1009
assert (Q < 2**25).all()
def emit(arr,w):
    return '#['+','.join(hex(sum(int(q)<<(w*i) for i,q in enumerate(row))) for row in arr)+']'
t='''import BandCoordinateData1458
import PackedMatMul1312
namespace RectangularH3.BandCoordinate1458
open RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
abbrev beta := 68719476736
'''
t+=f'def ww : Array Nat := {emit(A,36)}\ndef qq : Array Nat := {emit(Q,25)}\n'
t+='''def word (i : Fin 17) := ww[i.val]!
def q (i : Fin 17) (j : Fin 51) := (qq[i.val]! >>> (25*j.val)) % 33554432
def res (i : Fin 17) (j : Fin 51) := rhs i j % 1009
theorem words_read : ∀ i : Fin 17, pack beta (List.ofFn (physicalNat i)) = word i := by
  decide +kernel
private theorem eqs : ∀ i : Fin 17, (∑ k : Fin 17, u i k * word k) =
    pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (q i)) := by
  decide +kernel
private theorem x_le : ∀ (i : Fin 17) (j : Fin 13), x i j ≤ 1023 := by decide +kernel
private theorem y_le : ∀ (i : Fin 17) (j : Fin 13), y i j ≤ 1023 := by decide +kernel
private theorem u_le : ∀ (i j : Fin 17), u i j ≤ 1023 := by decide +kernel
theorem normalization_packed1458 (i : Fin 17) (w : Fin 51) :
    (∑ k : Fin 17, (u i k : ZMod 1009) * physical k w) = (rhs i w : ZMod 1009) := by
  have e := zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    u physicalNat res q word words_read
    (by
      intro i k
      calc
        _ ≤ ∑ _j : Fin 17, 1023 * (1023 * 1023) := by
          apply Finset.sum_le_sum
          intro j _
          apply Nat.mul_le_mul (u_le i j)
          exact Nat.mul_le_mul (y_le j (cell k).1) (x_le j (cell k).2)
        _ < beta := by decide +kernel)
    (fun i j => Nat.mod_lt _ (by decide))
    (by
      intro i j
      have hq : q i j < 33554432 := Nat.mod_lt _ (by decide)
      have hr : res i j < 1009 := Nat.mod_lt _ (by decide)
      change _ < 68719476736
      omega)
    eqs i w
  simpa [physicalNat,physical,Nat.cast_mul,res,ZMod.natCast_mod] using e
#print axioms normalization_packed1458
end RectangularH3.BandCoordinate1458
'''
(p/'BandCoordinateNormPacked1458.lean').write_text(t)
