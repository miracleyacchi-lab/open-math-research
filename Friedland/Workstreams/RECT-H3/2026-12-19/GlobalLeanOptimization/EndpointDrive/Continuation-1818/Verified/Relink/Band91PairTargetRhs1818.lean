import Band91PairNormQuotients1818
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix

def pairPivotDigit1818 (i : Fin 134) (f : Fin 35) : Nat :=
  pairNat1818 ⟨i.val/13, by have := i.isLt; omega⟩
    ⟨i.val%13, Nat.mod_lt _ (by decide)⟩ f

def targetPairNat1818 (i : Fin 134) (v : Fin 169) : Nat :=
  (pairNormIndex1818.symm v).elim (fun j => if i = j then 1 else 0)
    (fun f => (1009 - pairPivotDigit1818 i f) % 1009)

theorem pairTarget_bnd1818 (i : Fin 134) (v : Fin 169) : targetPairNat1818 i v < 1009 := by
  unfold targetPairNat1818
  cases pairNormIndex1818.symm v with
  | inl j =>
    simp only [Sum.elim_inl]
    split <;> decide
  | inr j => exact Nat.mod_lt _ (by decide)

theorem pair_target_pivot1818 (i j : Fin 134) :
    (targetPairNat1818 i (pairNormIndex1818 (.inl j)) : ZMod 1009) =
      (1 : Matrix (Fin 134) (Fin 134) (ZMod 1009)) i j := by
  unfold targetPairNat1818
  rw [pairNormIndex1818.symm_apply_apply]
  simp only [Sum.elim_inl, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Matrix.one_apply]

theorem pair_target_free1818 (i : Fin 134) (f : Fin 35) :
    (targetPairNat1818 i (pairNormIndex1818 (.inr f)) : ZMod 1009) =
      -pairNMatrix1818 (pairNormIndex1818 (.inl i)) f := by
  unfold targetPairNat1818
  rw [pairNormIndex1818.symm_apply_apply]
  simp only [Sum.elim_inr, ZMod.natCast_mod]
  have h : pairPivotDigit1818 i f ≤ 1009 :=
    Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 1009))
  rw [Nat.cast_sub h]
  norm_num
  rfl

#print axioms pairTarget_bnd1818
#print axioms pair_target_pivot1818
#print axioms pair_target_free1818
end RectangularH3.LowDeficit.BAND
