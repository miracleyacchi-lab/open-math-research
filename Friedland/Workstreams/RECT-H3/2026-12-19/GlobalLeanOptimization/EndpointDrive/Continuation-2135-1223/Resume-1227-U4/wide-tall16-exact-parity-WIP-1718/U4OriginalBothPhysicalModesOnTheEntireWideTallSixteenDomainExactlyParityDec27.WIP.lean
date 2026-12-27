import U4OriginalParityGeometryExtendsToSixteenRatiosAndSixteenLDec27
import U4OriginalBothPhysicalModesRequireOneExtraSliceUnitAtEvenLAndOddDeficitDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.Backwards107.YearEnd

/-- A complete classification of the original two even-grade geometric
constructors (not H3), across an unbounded high domain with both aspect ratios
up to sixteen. No arithmetic table and no repeated choice search. -/
theorem original_two_physical_modes_on_all_wide_and_tall_ratios_sixteen_exactly_parity_dec27
 {a b c:ℕ}(s:Strict a b c)(ha:120000≤a)(wide:b≤16*a)(tall:c≤16*L a b):
 OriginalU4ExactTwoPhysicalModesDec27 a b c ↔
 (L a b%2=1 ∨ deficit a b c%2=0 ∨ c*(deficit a b c+1)≤expected a b c*L a b) :=by
 constructor
 · intro h
   by_cases p:L a b%2=1 ∨ deficit a b c%2=0
   · rcases p with p|p
     · exact .inl p
     · exact .inr (.inl p)
   right;right
   by_contra! bad
   exact (either_original_two_prefix_mode_is_impossible_on_the_actual_parity_slack_exception_dec27 s
     (by omega) (by omega) bad) h
 · intro p
   exact original_U4_two_physical_modes_exact_iff_one_choice_each_dec27.mpr
     (.inl (V24Central.innerWide16Tall16Cert s ha wide tall p))
#check @original_two_physical_modes_on_all_wide_and_tall_ratios_sixteen_exactly_parity_dec27
#print axioms original_two_physical_modes_on_all_wide_and_tall_ratios_sixteen_exactly_parity_dec27
end RectangularH3.Backwards107.YearEnd
