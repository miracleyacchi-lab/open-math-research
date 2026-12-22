import OfficialOddPencil2320
import OfficialAfterAllPencilSpare0243

namespace RectangularH3.Backwards107
open ShortPencil.Wide

/-- A single arithmetic band is covered by the old even and odd
Pencil constructions, with the literal t=3 and u=2 witnesses. -/
theorem four_pencil_rank_band_old_hits0812 {b c d q : ℕ} (hs : Strict 4 b c)
    (hr : expected 4 b c=2*b+d) (hc : c=b+2+d+q)
    (hbudget : b≤2*d+6) (hmarks : d+3*q+6+c%2≤b) :
    allPencilSpareHit0243 4 b c ∨ oddPencilActualHit2320 4 b c := by
  have hb := hs.ordered₁
  by_cases he : c%2=0
  · left; left; left
    apply gate_iff.mpr
    refine ⟨hb,by omega,he,3,by decide,by decide,?_,?_⟩
    · rw [hr]
      omega
    · rw [hr]
      unfold L
      omega
  · have ho : c%2=1 := by omega
    right
    unfold oddPencilActualHit2320
    left
    refine ⟨hb,ho,3,2,by decide,by decide,by decide,?_,?_,by decide,?_⟩
    · rw [hr]
      omega
    · rw [hr]
      unfold L
      omega
    · rw [hr]
      omega

/-- This is a paired arithmetic complement at the real rank top; it
does not certify all remaining q/d combinations. -/
theorem four_pencil_rank_band_residual0812 {b c d q : ℕ} (hs : Strict 4 b c)
    (hr : expected 4 b c=2*b+d) (hc : c=b+2+d+q)
    (hn : ¬allPencilSpareHit0243 4 b c) (ho : ¬oddPencilActualHit2320 4 b c) :
    2*d+6<b ∨ b<d+3*q+6+c%2 := by
  by_contra! h
  rcases four_pencil_rank_band_old_hits0812 hs hr hc h.1 h.2 with hh | hh
  · exact hn hh
  · exact ho hh

#print axioms four_pencil_rank_band_old_hits0812
#print axioms four_pencil_rank_band_residual0812
end RectangularH3.Backwards107
