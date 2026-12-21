from pathlib import Path
import json,numpy as np,sys
o=Path(__file__).resolve().parent
d=json.loads((o/'Linked15GF1009.json').read_text())
H=np.load(o.parents[1]/'h3-publish-1445/CoordinateCandidate/D8-coordinate-seed1.npz')['local_H']
C=np.hstack(H[d['core']])
U=np.pad(np.array(d['core_inverse']),((0,0),(0,9)))
assert np.array_equal(U@C%1009,np.eye(48,dtype=np.int64))
def lit(a): return '#['+','.join(lit(v) if isinstance(v,np.ndarray) else str(v) for v in a)+']'
base='''import D8LinkedActual1920
import G29PackedProductRow

namespace RectangularH3.D8Arm1552
open Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

def coreBeta2123 : Nat := 67108864
def coreF2123 : Fin 6 × Fin 8 ≃ Fin 48 := finProdFinEquiv
def coreRep2123 (i : Fin 57) (j : Fin 48) : Nat :=
  let a := coreF2123.symm j
  hnat (linkedCorePos1920 a.1) i a.2
private def coreInvTab : Array (Array Nat) := '''+lit(U)+'''
def coreInvRep2123 (i : Fin 48) (j : Fin 57) : Nat :=
  (coreInvTab[i.val]!)[j.val]! % 1009
def coreFlat2123 : Matrix (Fin 57) (Fin 48) LField1920 := fun i j =>
  linkedCore1920 i (coreF2123.symm j)
def coreInv2123 : Matrix (Fin 48) (Fin 57) LField1920 := fun i j =>
  (coreInvRep2123 i j : ZMod 1009)
def coreTgt2123 (i j : Fin 48) : Nat := if i=j then 1 else 0

theorem core_entry_of_pack2123 (i k : Fin 48) (q : Fin 48 → Nat)
    (hq : ∀ k, q k < 65536)
    (he : (∑ j : Fin 57, coreInvRep2123 i j * pack coreBeta2123 (List.ofFn (coreRep2123 j)))
        = pack coreBeta2123 (List.ofFn (coreTgt2123 i)) + 1009 * pack coreBeta2123 (List.ofFn q)) :
    (coreInv2123 * coreFlat2123) i k = (1 : Matrix (Fin 48) (Fin 48) LField1920) i k := by
  have hb (k : Fin 48) : (∑ i' : Fin 57, coreInvRep2123 i i' * coreRep2123 i' k) < coreBeta2123 := by
    calc
      _ ≤ ∑ _i : Fin 57, 1008 * 1008 := by
        apply Finset.sum_le_sum
        intro j _
        exact Nat.mul_le_mul
          (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
          (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
      _ < coreBeta2123 := by decide +kernel
  have ht (k : Fin 48) : coreTgt2123 i k < 1009 := by unfold coreTgt2123; split <;> decide
  have hh := zmod_product_row_of_exact_pack (p := 1009) (n := 48) (B := coreBeta2123)
    (by decide) (coreInvRep2123 i) coreRep2123 (coreTgt2123 i) q hb ht
    (fun k => by have H := ht k; have H' := hq k; change _ < 67108864; omega) he k
  change (coreInv2123 * coreFlat2123) i k = _
  rw [Matrix.mul_apply,Matrix.one_apply]
  simpa only [coreInv2123,coreFlat2123,linkedCore1920,sharedH,coreRep2123,
    coreTgt2123,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using hh

#print axioms core_entry_of_pack2123
end RectangularH3.D8Arm1552
'''
(o/'D8LinkedCoreInvBase2123.lean').write_text(base)
for lo in range(0,48,8):
 hi=lo+8
 q=(U[lo:hi]@C)//1009
 s='''import D8LinkedCoreInvBase2123

namespace RectangularH3.D8Arm1552
open Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
private def blobs : Array (Array Nat) := '''+lit(q)+f'''
private def q2123 (i : Fin 8) (k : Fin 48) : Nat := (blobs[i.val]!)[k.val]! % 65536
private def row2123 (i : Fin 8) : Fin 48 := ⟨{lo}+i.val, by have := i.isLt; omega⟩
private theorem hp (i : Fin 8) :
    (∑ j : Fin 57, coreInvRep2123 (row2123 i) j * pack coreBeta2123 (List.ofFn (coreRep2123 j))) =
      pack coreBeta2123 (List.ofFn (coreTgt2123 (row2123 i))) + 1009 * pack coreBeta2123 (List.ofFn (q2123 i)) := by
  fin_cases i <;> decide +kernel

theorem linkedCoreInv{lo}To{hi}2123 (i : Fin 8) (k : Fin 48) :
    (coreInv2123 * coreFlat2123) ⟨{lo}+i.val, by have := i.isLt; omega⟩ k =
      (1 : Matrix (Fin 48) (Fin 48) LField1920) ⟨{lo}+i.val, by have := i.isLt; omega⟩ k :=
  core_entry_of_pack2123 (row2123 i) k (q2123 i) (fun _ => Nat.mod_lt _ (by decide)) (hp i)

#print axioms linkedCoreInv{lo}To{hi}2123
end RectangularH3.D8Arm1552
'''
 (o/f'D8LinkedCoreInv{lo}To{hi}2123.lean').write_text(s)
