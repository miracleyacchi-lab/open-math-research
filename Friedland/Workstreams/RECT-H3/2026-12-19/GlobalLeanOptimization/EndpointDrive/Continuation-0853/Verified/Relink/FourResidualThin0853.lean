import FourInteriorParameter0812
import FourShiftTwoOldHits0812
import FourPencilBandOldHits0812

namespace RectangularH3.Backwards107

/-- Actual remaining arithmetic of a=4 after the previously accepted
geometric cuts; no scope-wide theorem is inferred from this expression. -/
theorem four_residual_thin0853 {b c : ℕ}
    (hs : Strict 4 b c) (hi : DirectSmallDeficitInterior0812 4 b c)
    (hb : 13≤b)
    (hshort : c≠b+3) (hthird : c≠b+5)
    (hsp : ¬allPencilSpareHit0243 4 b c)
    (heven : ¬evenOwnerTwoAltHit0143 4 b c)
    (hact : ¬activePermutationHit0338 4 b c)
    (hodd : ¬oddPencilActualHit2320 4 b c) :
    ∃ d q : ℕ, 4≤d ∧ d+3≤b ∧ deficit 4 b c=2*b-d ∧
      expected 4 b c=2*b+d ∧ q=d*(d+4)/(2*b-d) ∧
      c=b+2+d+q ∧ 0<(2*b-d)%4 ∧
      (2*d+6<b ∨ b<d+3*q+6+c%2) := by
  obtain ⟨d,hd0,hdb,he,hr,hc,hm⟩ := four_interior_parameter0812 hs hi
  have hd4 : 4≤d := by
    by_contra! hlt
    have H : d=1 ∨ d=2 ∨ d=3 := by omega
    rcases H with h1|h2|h3
    · exact hshort (four_shift_one0812 hs.ordered₁ h1 hc)
    · have hc' := four_shift_two_wide0812 (by omega : 8≤b) h2 hc
      have hr' : expected 4 b c=2*b+2 := by simpa [h2] using hr
      rcases four_shift_two_old_hits0812 hs (by omega) hc' hr' with h|h|h
      · exact hsp h
      · exact heven h
      · exact hact h
    · subst d
      have hq : 3*(3+4)/(2*b-3)=0 := Nat.div_eq_of_lt (by omega)
      rw [hq] at hc
      exact hthird (by omega)
  refine ⟨d,d*(d+4)/(2*b-d),hd4,hdb,he,hr,rfl,hc,hm,?_⟩
  exact four_pencil_rank_band_residual0812 hs hr hc hsp hodd

#print axioms four_residual_thin0853
end RectangularH3.Backwards107
