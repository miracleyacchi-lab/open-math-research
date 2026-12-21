import BandMixedFoldedEntry1522
import BandFolded0To1Mark2To121552Entry

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix
open scoped BigOperators
noncomputable section

private theorem sameLeft0 (i : Dt × Qt) : R0T2.leftRow 0 i = leftRow i := by
  simp only [R0T2.leftRow, leftRow, Fin.val_zero, Nat.mul_zero, Nat.zero_add]; rfl

theorem band_left_inverse_row_zero_full1552 (t : Ot) (k : Gt) :
    (∑ i : Dt × Qt, (leftRow i : ZMod 1009) * donorReduced1522 L H pi eta i (t,k)) =
      if t=0 ∧ k=0 then 1 else 0 := by
  by_cases ht : t.val < 2
  · have he : ((⟨t.val, ht⟩ : Fin 2).castLE (by decide : 2 ≤ 12)) = t := Fin.ext rfl
    simpa only [he] using band_first_left_inverse_two_marks1522 ⟨t.val, ht⟩ k
  · let b : Fin 10 := ⟨t.val - 2, by omega⟩
    have hs := band_inverse_row0_marks2to12_1552 0 b k
    dsimp only at hs
    have he : (⟨2+b.val, by omega⟩ : Ot) = t := by apply Fin.ext; dsimp [b]; omega
    have hz : ¬ 10*(2+b.val)+k.val = 0+(0 : Fin 1).val := by omega
    simp only [hz, if_false, sameLeft0, he] at hs
    have ht0 : t ≠ 0 := by intro h; subst t; exact ht (by decide)
    simpa only [ht0, false_and, if_false] using hs

#print axioms band_left_inverse_row_zero_full1552
end
end RectangularH3.BandCoordinate.Mixed1522
