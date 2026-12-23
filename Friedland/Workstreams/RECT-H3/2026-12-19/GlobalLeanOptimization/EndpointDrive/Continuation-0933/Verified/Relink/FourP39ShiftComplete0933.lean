import FourP39Remainder0853
import FourP36Facts0812
import FourAncestorThird0853
import FourShiftTwoOldHits0812
import FourPencilBandOldHits0812
import FourSmallRemainder0853
import P37Deficit0853

namespace RectangularH3.Backwards107

/-- All of the d=1,2 layers, and all but four small widths of d=3,
are already cut by the actual ancestors of P39. No new geometry. -/
theorem four_p39_shift_complete0933 {b c d : ℕ}
    (hs : Strict 4 b c) (hp : scopeAfterFive8120853 4 b c)
    (hd : 0<d) (hdb : d+3≤b)
    (hr : expected 4 b c=2*b+d)
    (hc : c=b+2+d+d*(d+4)/(2*b-d)) :
    4≤d ∨ (d=3 ∧ (b=6 ∨ b=9 ∨ b=10 ∨ b=11)) := by
  have h37 : scopeAfterFive10140812 4 b c := hp.1.1
  have h36 : scopeAfterSeven77170711 4 b c := h37.1
  obtain ⟨hshort,heven⟩ := four_p36_ancestor_short0812 h36
  obtain ⟨_,hsp,_,_⟩ := p36_scope_small_deficit_ancestor_facts0812 h36
  have hact := p36_no_activePermutationHit0338_0812 h36
  have hodd := p36_no_oddPencilActualHit2320_0812 h36
  have hthird := four_p36_no_gap_five0853 h36
  have hB4 := hs.ordered₁
  by_cases h4 : 4≤d
  · exact .inl h4
  have hD : d=1 ∨ d=2 ∨ d=3 := by omega
  rcases hD with rfl|rfl|rfl
  · have hc' := four_shift_one0812 hB4 rfl hc
    by_cases hB8 : 8≤b
    · exact False.elim (hshort ⟨rfl,hB8,hc'⟩)
    have hP32 : scopeAfterEvenFiveBottom0450 4 b c := h36.1.1.1.1
    have hP26 : scopeAfterLowerOddBoundary0225 4 b c := hP32.1.1.1.1.1.1
    have hP5 : scopeAfterFirstAxis4692033 4 b c := hP26.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hP4 : scopeAfterFirstAxis4471858 4 b c := hP5.1
    have hB : b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by omega
    rcases hB with rfl|rfl|rfl|rfl
    · subst c
      exact False.elim (hP4.2.2 rfl)
    · have he : deficit 4 5 c=L 4 5+2 := by unfold deficit L; omega
      exact False.elim (p37_no_second_excess0853 hs h37 he)
    · subst c
      exact False.elim (hP5.2.2 rfl)
    · rcases four_pencil_rank_band_old_hits0812 (d:=1) (q:=0) hs hr
        (by omega) (by omega) (by omega) with h|h
      · exact False.elim (hsp h)
      · exact False.elim (hodd h)
  · by_cases hB8 : 8≤b
    · have hc' := four_shift_two_wide0812 hB8 rfl hc
      rcases four_shift_two_old_hits0812 hs hB8 hc' hr with h|h|h
      · exact False.elim (hsp h)
      · exact False.elim (heven h)
      · exact False.elim (hact h)
    · have hpos : 0<2*b-2 := by omega
      have hlo : 1≤2*(2+4)/(2*b-2) :=
        (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have hhi : 2*(2+4)/(2*b-2)<2 :=
        (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
      have hq : 2*(2+4)/(2*b-2)=1 := by omega
      rw [hq] at hc
      exact False.elim (hthird (by omega))
  · by_cases hB13 : 13≤b
    · have hq : 3*(3+4)/(2*b-3)=0 := Nat.div_eq_of_lt (by omega)
      rw [hq] at hc
      exact False.elim (hthird (by omega))
    have hB : b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 := by omega
    rcases hB with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr ⟨rfl,.inl rfl⟩
    · have he : deficit 4 7 c=L 4 7+2 := by unfold deficit L; omega
      exact False.elim (p37_no_second_excess0853 hs h37 he)
    · have hc' : c=14 := by omega
      subst c
      exact False.elim (four_small_remainder_not_live0853 (.inl rfl) h37)
    · exact .inr ⟨rfl,.inr (.inl rfl)⟩
    · exact .inr ⟨rfl,.inr (.inr (.inl rfl))⟩
    · exact .inr ⟨rfl,.inr (.inr (.inr rfl))⟩
    · rcases four_pencil_rank_band_old_hits0812 (d:=3) (q:=1) hs hr
        (by omega) (by omega) (by omega) with h|h
      · exact False.elim (hsp h)
      · exact False.elim (hodd h)

#print axioms four_p39_shift_complete0933
end RectangularH3.Backwards107
