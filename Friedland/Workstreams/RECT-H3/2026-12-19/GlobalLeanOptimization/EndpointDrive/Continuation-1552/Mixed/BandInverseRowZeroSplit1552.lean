import BandMixedFoldedEntry1522
import BandFolded0To1Mark2To41552Entry
import BandFolded0To1Mark4To61552Entry
import BandFolded0To1Mark6To81552Entry
import BandFolded0To1Mark8To101552Entry
import BandFolded0To1Mark10To121552Entry
namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix
open scoped BigOperators
noncomputable section
theorem band_left_inverse_row_zero_split1552 (t : Ot) (k : Gt) :
    (∑ i : Dt × Qt, (leftRow i : ZMod 1009) * donorReduced1522 L H pi eta i (t,k)) =
      if t=0 ∧ k=0 then 1 else 0 := by
  by_cases ht : t.val < 2
  · simpa using band_first_left_inverse_two_marks1522 ⟨t.val, ht⟩ k
  have ht0 : t ≠ 0 := fun h => ht (h ▸ by decide)
  have hz : ¬ 10*t.val+k.val = 0+(0 : Fin 1).val := by omega
  by_cases h2 : t.val < 4
  · let b : Fin 2 := ⟨t.val - 2, by omega⟩
    have h := band_inverse_row0_marks2to4_1552 0 b k
    dsimp only at h
    have he : (⟨2+b.val, by omega⟩ : Ot) = t := by apply Fin.ext; dsimp [b]; omega
    rw [he] at h
    have hsame (i : Dt × Qt) : R0T2.leftRow 0 i = leftRow i := rfl
    simp only [hsame] at h
    simpa only [hz, ht0, false_and, if_false] using h
  by_cases h4 : t.val < 6
  · let b : Fin 2 := ⟨t.val - 4, by omega⟩
    have h := band_inverse_row0_marks4to6_1552 0 b k
    dsimp only at h
    have he : (⟨4+b.val, by omega⟩ : Ot) = t := by apply Fin.ext; dsimp [b]; omega
    rw [he] at h
    have hsame (i : Dt × Qt) : R0T4.leftRow 0 i = leftRow i := rfl
    simp only [hsame] at h
    simpa only [hz, ht0, false_and, if_false] using h
  by_cases h6 : t.val < 8
  · let b : Fin 2 := ⟨t.val - 6, by omega⟩
    have h := band_inverse_row0_marks6to8_1552 0 b k
    dsimp only at h
    have he : (⟨6+b.val, by omega⟩ : Ot) = t := by apply Fin.ext; dsimp [b]; omega
    rw [he] at h
    have hsame (i : Dt × Qt) : R0T6.leftRow 0 i = leftRow i := rfl
    simp only [hsame] at h
    simpa only [hz, ht0, false_and, if_false] using h
  by_cases h8 : t.val < 10
  · let b : Fin 2 := ⟨t.val - 8, by omega⟩
    have h := band_inverse_row0_marks8to10_1552 0 b k
    dsimp only at h
    have he : (⟨8+b.val, by omega⟩ : Ot) = t := by apply Fin.ext; dsimp [b]; omega
    rw [he] at h
    have hsame (i : Dt × Qt) : R0T8.leftRow 0 i = leftRow i := rfl
    simp only [hsame] at h
    simpa only [hz, ht0, false_and, if_false] using h
  let b : Fin 2 := ⟨t.val - 10, by omega⟩
  have h := band_inverse_row0_marks10to12_1552 0 b k
  dsimp only at h
  have he : (⟨10+b.val, by omega⟩ : Ot) = t := by apply Fin.ext; dsimp [b]; omega
  rw [he] at h
  have hsame (i : Dt × Qt) : R0T10.leftRow 0 i = leftRow i := rfl
  simp only [hsame] at h
  simpa only [hz, ht0, false_and, if_false] using h

#print axioms band_left_inverse_row_zero_split1552
end
end RectangularH3.BandCoordinate.Mixed1522
