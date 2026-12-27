import ActualH3OriginalFirstSecondThirdBankFourthSixMarkAndFifthShort500Dec27
import U4WholeTrueUpperQuadraticFourthPortDec27
namespace RectangularH3.Backwards107.YearEnd
def FirstFiveAfterU1U2U3BankU4SixAndQuadraticUpperAndFifthShort500Dec27 : Prop :=
 First198OutsideOddAndHighWithExactLowerTest ActualOnlyFirst200ExcludedScopeDec26 directNaturalFirstCrossing ∧
 (U2Second199Outside1225
   (fun a b c => U2FullyPaid679AndTrueScalar661Dec26 a b c ∨ U2UnpaidActualHighAxisStratumDec25 a b c) RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26 ∧
  U2OriginalHighNonpayAtAllTrueVariableIntegerPivotsDec26 RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26) ∧
 Third198AfterKeepingAllFourteenGuardsAndTheTwoTrueOldNineUpperCongruenceFamiliesDec26 (everyScopeOutsideTheTrueOriginalBank89Dec27 RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26) ∧ RootPortFourth198 (fun a b c=>(RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26 a b c ∧ ¬ActualOriginalSixMarkWideSectorDec27 a b c) ∧ ¬ActualFourthQuadraticUpperRegionDec27 a b c) ∧
 (RootPortFifth198 (U5HighExceptActualWidth500Through37Dec27 RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26) ∧
  RootPortFifth198 (U5RealRemainingFiniteLowDegreeThroughSharp51Dec26 RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26))

def RemainingAfterU1U2U3BankU4SixAndQuadraticUpperAndFifthShort500Dec27 : Prop :=
 FirstFiveAfterU1U2U3BankU4SixAndQuadraticUpperAndFifthShort500Dec27 ∧
 (GridSpan 22 23 48 267 ∧ BoxExceptActual199 ActualLiteral679FA47TrueNineUpperAndFourShortFiveAllSixDec26
    (fun a b r=>(13≤a ∧ a≤24 ∧ b≤64 ∧ r≤1343 ∧ (a,b,r)≠(13,13,94)) ∧ (a,b,r)≠(22,23,267))) ∧
 BoxExceptActual199 ActualLiteral679FA47TrueNineUpperAndFourShortFiveAllSixDec26 (fun a b r=>25≤a ∧ a≤47 ∧ b<4*a ∧ b≤187 ∧ r≤8227) ∧
 BoxExceptActual199 ActualLiteral679FA47TrueNineUpperAndFourShortFiveAllSixDec26 (fun a b r=>25≤a ∧ a≤47 ∧ 4*a≤b ∧ b<400*a ∧ b≤18799 ∧ r≤827155)

theorem original_h3_after_true_third_bank_fourth_six_mark_and_quadratic_upper_and_fifth_short500_dec27 :
 H3Exact ↔ RemainingAfterU1U2U3BankU4SixAndQuadraticUpperAndFifthShort500Dec27 := by
 have prior := original_h3_after_true_third_bank_and_fourth_six_mark_and_fifth_short500_dec27
 have fourth := original_fourth_port_iff_remaining_outside_actual_quadratic_upper_region_dec27
   (fun a b c=>RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26 a b c ∧ ¬ActualOriginalSixMarkWideSectorDec27 a b c)
 constructor
 · intro h
   obtain ⟨⟨u1,u2,u3,u4,u5h,u5l⟩,A,B,C⟩ := prior.mp h
   exact ⟨⟨u1,u2,u3,fourth.mp u4,u5h,u5l⟩,A,B,C⟩
 · rintro ⟨⟨u1,u2,u3,u4,u5h,u5l⟩,A,B,C⟩
   exact prior.mpr ⟨⟨u1,u2,u3,fourth.mpr u4,u5h,u5l⟩,A,B,C⟩

theorem terminal_h3_after_original_third_bank_fourth_six_and_quadratic_upper_and_fifth_short500_dec27
 (u1 : First198OutsideOddAndHighWithExactLowerTest ActualOnlyFirst200ExcludedScopeDec26 directNaturalFirstCrossing)
 (u2a : U2Second199Outside1225
   (fun a b c => U2FullyPaid679AndTrueScalar661Dec26 a b c ∨ U2UnpaidActualHighAxisStratumDec25 a b c)
   RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26)
 (u2b : U2OriginalHighNonpayAtAllTrueVariableIntegerPivotsDec26 RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26)
 (u3 : Third198AfterKeepingAllFourteenGuardsAndTheTwoTrueOldNineUpperCongruenceFamiliesDec26 (everyScopeOutsideTheTrueOriginalBank89Dec27 RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26))
 (u4 : RootPortFourth198 (fun a b c=>(RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26 a b c ∧ ¬ActualOriginalSixMarkWideSectorDec27 a b c) ∧ ¬ActualFourthQuadraticUpperRegionDec27 a b c))
 (u5h : RootPortFifth198 (U5HighExceptActualWidth500Through37Dec27 RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26))
 (u5l : RootPortFifth198 (U5RealRemainingFiniteLowDegreeThroughSharp51Dec26 RemainingActualLiteral679FA47TrueNineAndFourShortFivePDec26))
 (point22 : GridSpan 22 23 48 267)
 (fa : BoxExceptActual199 ActualLiteral679FA47TrueNineUpperAndFourShortFiveAllSixDec26
   (fun a b r => (13≤a ∧ a≤24 ∧ b≤64 ∧ r≤1343 ∧ (a,b,r)≠(13,13,94)) ∧ (a,b,r)≠(22,23,267)))
 (fb : BoxExceptActual199 ActualLiteral679FA47TrueNineUpperAndFourShortFiveAllSixDec26
   (fun a b r => 25≤a ∧ a≤47 ∧ b<4*a ∧ b≤187 ∧ r≤8227))
 (fc : BoxExceptActual199 ActualLiteral679FA47TrueNineUpperAndFourShortFiveAllSixDec26
   (fun a b r => 25≤a ∧ a≤47 ∧ 4*a≤b ∧ b<400*a ∧ b≤18799 ∧ r≤827155)) :
 H3Exact :=
 original_h3_after_true_third_bank_fourth_six_mark_and_quadratic_upper_and_fifth_short500_dec27.mpr
   ⟨⟨u1,⟨u2a,u2b⟩,u3,u4,⟨u5h,u5l⟩⟩,⟨point22,fa⟩,fb,fc⟩

#check @original_h3_after_true_third_bank_fourth_six_mark_and_quadratic_upper_and_fifth_short500_dec27
#print axioms original_h3_after_true_third_bank_fourth_six_mark_and_quadratic_upper_and_fifth_short500_dec27
#check @terminal_h3_after_original_third_bank_fourth_six_and_quadratic_upper_and_fifth_short500_dec27
#print axioms terminal_h3_after_original_third_bank_fourth_six_and_quadratic_upper_and_fifth_short500_dec27
end RectangularH3.Backwards107.YearEnd
