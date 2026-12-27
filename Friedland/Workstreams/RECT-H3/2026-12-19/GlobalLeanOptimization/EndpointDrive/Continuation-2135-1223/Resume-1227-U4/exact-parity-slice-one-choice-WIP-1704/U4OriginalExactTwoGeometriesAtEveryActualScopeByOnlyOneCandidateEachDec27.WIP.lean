import U4OriginalParityEveryNativeCertificateExactlyOneMaximalDeficitDec27
import U4OriginalSliceEveryNativeCertificateExactlyOneMinimalDenominatorDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.Backwards107.YearEnd

/-- The *entire* original V24 two physical modes, no arbitrary bounded
search, no additional unproved supply and no aspect restriction. -/
def OriginalU4ExactTwoPhysicalModesDec27 (a b c:ℕ):Prop :=
  let r:=expected a b c
  V24Central.bestParityDec27 a b c r ∨ V24Central.bestSliceDec27 a b c r

theorem original_U4_two_physical_modes_exact_iff_one_choice_each_dec27
 {a b c:ℕ} :
 OriginalU4ExactTwoPhysicalModesDec27 a b c ↔
 (∃ e l h p, V24Central.Parity a b c (expected a b c) e l h p) ∨
 (∃ d p, V24Central.Slice a b c (expected a b c) d p) := by
 unfold OriginalU4ExactTwoPhysicalModesDec27
 exact or_congr V24Central.original_parity_certificate_iff_unique_best_choice_dec27.symm
       V24Central.original_slice_certificate_iff_unique_best_choice_dec27.symm

theorem original_U4_two_physical_modes_exact_valid_dec27 : Valid OriginalU4ExactTwoPhysicalModesDec27 :=by
 intro a b c _ p
 rcases p with p|p
 · exact V24Central.original_best_parity_actual_grid_dec27 p
 · exact V24Central.original_best_slice_actual_grid_dec27 p

theorem fourth_at_every_actual_scope_exactly_outside_both_complete_original_physical_modes_dec27 (P:Scope):
 RootPortFourth198 P ↔ RootPortFourth198
 (fun a b c=>P a b c ∧ ¬OriginalU4ExactTwoPhysicalModesDec27 a b c) :=by
 constructor
 · intro h a b c s g
   exact h s ⟨g.1.1,g.2⟩
 · intro h a b c s g lo hi ha no hard
   classical
   by_cases paid:OriginalU4ExactTwoPhysicalModesDec27 a b c
   · exact original_U4_two_physical_modes_exact_valid_dec27 s paid
   · exact h s ⟨⟨g.1,paid⟩,g.2⟩ lo hi ha no hard

#check @original_U4_two_physical_modes_exact_iff_one_choice_each_dec27
#print axioms original_U4_two_physical_modes_exact_iff_one_choice_each_dec27
#print axioms original_U4_two_physical_modes_exact_valid_dec27
#check @fourth_at_every_actual_scope_exactly_outside_both_complete_original_physical_modes_dec27
#print axioms fourth_at_every_actual_scope_exactly_outside_both_complete_original_physical_modes_dec27
end RectangularH3.Backwards107.YearEnd
