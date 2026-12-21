"""Render only missing actual Q times frozen common core row."""
import json,numpy as np
from pathlib import Path
o=Path(__file__).resolve().parent
prev=o.parents[1]/'h3-publish-1920/PaperD8'
d=json.loads((o/'Linked15GF1009.json').read_text());q=np.array(d['quotient'])
H=np.load(o.parents[1]/'h3-publish-1445/CoordinateCandidate/D8-coordinate-seed1.npz')['local_H']
C=np.hstack(H[d['core']]); A=q[0]@C
assert np.all(A%1009==0)
s='''import D8LinkedActual1920
import Linked15SharedRow0_1920
import G29PackedProductRow

namespace RectangularH3.D8Arm1552
open Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
private def beta2018 : Nat := 67108864

def linkedQ2018 : Matrix (Fin 9) (Fin 57) LField1920 :=
  fun i j => (linkedQNat1920 i j : ZMod 1009)

private def flat2018 : Fin 6 × Fin 8 ≃ Fin 48 := finProdFinEquiv
private def rep2018 (i : Fin 57) (j : Fin 48) : Nat :=
  let k := flat2018.symm j
  hnat (linkedCorePos1920 k.1) i k.2
private def quotientTable2018 : Array Nat := #['''+','.join(map(str,A//1009))+''']
private def quotient2018 (k : Fin 48) : Nat := quotientTable2018[k.val]! % 65536

private theorem check_pack2018 :
    (∑ i : Fin 57, linkedQNat1920 0 i * pack beta2018 (List.ofFn (rep2018 i))) =
    1009 * pack beta2018 (List.ofFn quotient2018) := by decide +kernel

theorem linked_first_core_row_zero2018 (j : Fin 6 × Fin 8) :
    (linkedQ2018 * linkedCore1920) 0 j = 0 := by
  have hb (k : Fin 48) : (∑ i : Fin 57, linkedQNat1920 0 i * rep2018 i k) < beta2018 := by
    calc
      _ ≤ ∑ _i : Fin 57, 1008 * 1008 := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.mul_le_mul
          (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
          (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
      _ < beta2018 := by decide +kernel
  have hh := zmod_product_row_of_exact_pack (p := 1009) (n := 48) (B := beta2018)
    (by decide) (linkedQNat1920 0) rep2018 (fun _ => 0) quotient2018 hb
    (fun _ => by decide)
    (fun k => by
      have hk : quotient2018 k < 65536 := Nat.mod_lt _ (by decide)
      change 0 + 1009 * quotient2018 k < 67108864
      omega)
    (by
      rw [check_pack2018]
      have hz : pack beta2018 (List.ofFn (fun _ : Fin 48 => (0 : Nat))) = 0 := by decide +kernel
      rw [hz,zero_add]) (flat2018 j)
  rw [Matrix.mul_apply]
  simpa only [linkedQ2018, rep2018, flat2018.symm_apply_apply, linkedCore1920,
    sharedH, Nat.cast_zero] using hh

#print axioms linked_first_core_row_zero2018
end RectangularH3.D8Arm1552
'''
(o/'D8LinkedCoreRow02018.lean').write_text(s)
