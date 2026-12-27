import U5EveryOriginalScopeAfterTheEntireWholeTrueFiveOwnerBandOnlyHasDeficitAboveThreeSeamsDec27
import U5NativeFiveOwnerGridBeyondThreeSeamsToTheUnconditionalTwentyFiveOverEightBandDec27
namespace RectangularH3.Backwards107.YearEnd
/-- Keeping all the old true scope/cap/rank/roster/negative-hit data, only the
deficits strictly beyond 25L/8 can remain in the original fifth obligation. -/
def trueFifthAfterTheUnconditionalTwentyFiveEighthsBankDec27 (P:Scope):Scope:=
 fun a b c=>P a b c ∧ 25*L a b<8*deficit a b c
theorem original_fifth_scope_iff_only_beyond_the_exact_twenty_five_eighths_of_a_seam_dec27 (P:Scope):
 RootPortFifth198 P ↔ RootPortFifth198 (trueFifthAfterTheUnconditionalTwentyFiveEighthsBankDec27 P) := by
 constructor
 · intro h a b c s p lo hi ha ua hb miss hard
   exact h s ⟨p.1.1,p.2⟩ lo hi ha ua hb miss hard
 intro h a b c s p lo hi ha ua hb miss hard
 by_cases high:25*L a b<8*deficit a b c
 · exact h s ⟨⟨p.1,high⟩,p.2⟩ lo hi ha ua hb miss hard
 by_cases earlier:deficit a b c≤3*L a b
 · exact u5_original_grid_at_every_true_fifth_point_with_at_most_three_seams_deficit_dec27 s ha ua hb hi earlier
 exact u5_original_five_owner_test_grid_beyond_three_seams_and_through_twentyfive_eighths_dec27 s ha ua hb (by omega) (by omega)
#check @original_fifth_scope_iff_only_beyond_the_exact_twenty_five_eighths_of_a_seam_dec27
#print axioms original_fifth_scope_iff_only_beyond_the_exact_twenty_five_eighths_of_a_seam_dec27
end RectangularH3.Backwards107.YearEnd
