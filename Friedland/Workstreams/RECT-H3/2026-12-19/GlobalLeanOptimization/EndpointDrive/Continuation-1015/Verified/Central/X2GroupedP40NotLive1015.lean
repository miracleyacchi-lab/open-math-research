import X2Grouped1320531015
import X2Grouped1320541015
import FourS1CutP390933
namespace RectangularH3.Backwards107

/-- The precise P40 ancestor excludes the old Grouped hit, independent of
Cap. This does not add a new official cut. -/
theorem p40_no_old_grouped1015 {a b c : ℕ}
    (h40 : scopeAfterFourFirstExcess0933 a b c) :
      ¬activeGroupedHit0411 a b c := by
  have h39 : scopeAfterFive8120853 a b c := h40.1
  have h38 : scopeAfterFive12160853 a b c := h39.1
  have h37 : scopeAfterFive10140812 a b c := h38.1
  have h36 : scopeAfterSeven77170711 a b c := h37.1
  have h35 : scopeAfterGapTwoEven0615 a b c := h36.1
  have h34 : scopeAfterG9FullRankTop0615 a b c := h35.1
  have h33 : scopeAfterGapTwoOdd0534 a b c := h34.1
  have h32 : scopeAfterEvenFiveBottom0450 a b c := h33.1
  have h31 : scopeAfterOddFiveBottom0411 a b c := h32.1
  have h30 : scopeAfterGroupedShift0411 a b c := h31.1
  exact h30.2.2

theorem x2_132053_not_p40_scope1015 : ¬scopeAfterFourFirstExcess0933 13 20 53 :=
  fun h=>p40_no_old_grouped1015 h x2_132053_old_grouped_hit1015

theorem x2_132054_not_p40_scope1015 : ¬scopeAfterFourFirstExcess0933 13 20 54 :=
  fun h=>p40_no_old_grouped1015 h x2_132054_old_grouped_hit1015

#print axioms p40_no_old_grouped1015
#print axioms x2_132053_not_p40_scope1015
#print axioms x2_132054_not_p40_scope1015
end RectangularH3.Backwards107
