import BandCoordinatePairFree1458
import BandCoordinatePairFormula1458
namespace RectangularH3.BandCoordinate1458
open Matrix
abbrev L1522 : Matrix (Fin 17) (Fin 17) (ZMod 1009) := fun i j => (u i j : ZMod 1009)
theorem freeTyped1522 :
    reducedN.submatrix (fun f => columnEquiv (.inr f)) id = 1 := by
  ext f g
  change (nn (columnEquiv (.inr f)) g : ZMod 1009) = _
  rw [fin_id, Matrix.one_apply]
  split <;> rfl
private theorem castModNeg1522 (n : Nat) (hn : n < 1009) :
    (((1009 - n) % 1009 : Nat) : ZMod 1009) = -(n : ZMod 1009) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hn.le, show ((1009 : Nat) : ZMod 1009) = 0 by decide, zero_sub]
theorem resPivot1522 (i j : Fin 17) :
    (rhs i (columnEquiv (.inl j)) : ZMod 1009) =
      (1 : Matrix (Fin 17) (Fin 17) (ZMod 1009)) i j := by
  rw [normPivot, Matrix.one_apply]
  split <;> rfl
theorem resFree1522 (i : Fin 17) (f : Fin 34) :
    (rhs i (columnEquiv (.inr f)) : ZMod 1009) =
      -reducedN (columnEquiv (.inl i)) f := by
  rw [normFree]
  exact castModNeg1522 (nn (columnEquiv (.inl i)) f) (Nat.mod_lt _ (by decide))
#print axioms freeTyped1522
#print axioms resPivot1522
#print axioms resFree1522
end RectangularH3.BandCoordinate1458
