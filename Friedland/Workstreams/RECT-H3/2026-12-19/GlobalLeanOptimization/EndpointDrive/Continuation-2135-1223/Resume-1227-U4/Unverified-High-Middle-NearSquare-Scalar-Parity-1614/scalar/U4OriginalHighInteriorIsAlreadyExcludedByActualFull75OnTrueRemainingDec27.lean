import U4OriginalHighNearSquareAndInteriorActualFull75HitsDec27
import ActualOriginalFiniteCAfterWholeFourthRetainsOnlyWidthsAboveTheFirstNativeFourteenDegreeFloorDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.Backwards107.YearEnd

/-- Actual old Full75 native hit is included in the actual G roster
through the original six-axis DP disjunction, not a synthetic fresh hit. -/
theorem original_full75_native_hit_is_in_the_already_excluded_actual_G_dec27
 {a b c:ℕ}(an:a≠9)(bn:b≠9)(cn:c≠9)(hit:rosterFull75ActualHit1353 a b c):
 ActualLiteral679FA47TrueNineUpperAndFourShortFiveAllSixDec26 a b c := by
 have dp:actualOriginalFull75RollingDPDec25 a b c=true :=
   (genuine_full75_at_every_dimension_iff_true_rolling_DP_Dec25 a b c).mp hit
 have base:ActualCanonicalEdgeAndF116AllAxesDec25 a b c:=by
   left
   change OriginalMarkSupplyInAnyAxisOrder
     (fun a b c=>(ActualEvenFromSix a b c ∨ actualOriginalFull75RollingDPDec25 a b c=true) ∨ GenuineEdgeDependentWholePaid a b c) a b c
   exact .inl (.inl (.inr dp))
 have old:ActualCanonicalSharp118bFullLow9To30AllSevenFourAndTenThreeAllAxesDec26 a b c:=by
   repeat' first | exact base | apply Or.inl
 have h0:ActualCanonicalAll74TenThreeLowAndEntireLiteralLarge193AllAxesDec26 a b c:=.inl old
 exact .inl ((every_three_original_axes_not_equal_to_nine_see_exactly_the_former_actual_supply_after_the_complete_U3_all_six_extension_dec26 _ an bn cn).mpr h0)

/-- The original high middle and near-square arithmetic certificates
already hit the live G roster, so their genuine complement follows from
the actual original retained root scope. This is not a new mathematical cut. -/
theorem original_high_middle_and_near_square_true_remaining_arithmetic_shape_dec27
 {a b c:ℕ}(s:Strict a b c)
 (remain:RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26 a b c):
 (220≤a→480≤b→c+135≤2*L a b→2*(c-L a b)<b) ∧
 (480≤a→b≤2*a→c+135≤2*L a b→(c-L a b-9)^2<102*b) :=by
 constructor
 · intro ha hb rt
   by_contra! z
   have h := V24Central.original_high_middle_pays_the_native_full75_actual_genuine_hit_dec27 ha s.ordered₁ hb z rt
   exact remain.2 (original_full75_native_hit_is_in_the_already_excluded_actual_G_dec27 (by omega) (by have:=s.ordered₁;omega) (by have:=s.ordered₁;have:=s.ordered₂;omega) h)
 · intro ha thin rt
   by_contra! z
   have h := V24Central.original_high_near_square_pays_the_native_full75_actual_genuine_hit_dec27 ha s.ordered₁ thin z rt
   exact remain.2 (original_full75_native_hit_is_in_the_already_excluded_actual_G_dec27 (by omega) (by have:=s.ordered₁;omega) (by have:=s.ordered₁;have:=s.ordered₂;omega) h)
#check @original_full75_native_hit_is_in_the_already_excluded_actual_G_dec27
#print axioms original_full75_native_hit_is_in_the_already_excluded_actual_G_dec27
#check @original_high_middle_and_near_square_true_remaining_arithmetic_shape_dec27
#print axioms original_high_middle_and_near_square_true_remaining_arithmetic_shape_dec27
end RectangularH3.Backwards107.YearEnd
