namespace RectangularH3.Backwards107.YearEnd
/-- Use the two original full physical charts exactly in their own
stated actual acceptance regions. No application outside high deficit
or outside original critical rank is introduced. -/
def FourthOutsideBothOriginalExtended49And28Dec27 (P:Scope):Scope:=fun a b c =>
 (P a b c ∧ ¬IndependentFA.extended a b c) ∧ ¬V24Central.accept28 a b c

theorem fourth_at_every_actual_scope_is_exactly_outside_both_original_extended49_and_28_dec27 (P:Scope):
 RootPortFourth198 P ↔ RootPortFourth198 (FourthOutsideBothOriginalExtended49And28Dec27 P):=by
 constructor
 · intro h a b c st g
   exact h st ⟨g.1.1.1,g.2⟩
 · intro h a b c st g lo hi ha no hard
   classical
   by_cases ext:IndependentFA.extended a b c
   · exact IndependentFA.extendedGrid ext
   by_cases chart:V24Central.accept28 a b c
   · exact V24Central.run28 chart hi
   · exact h st ⟨⟨⟨g.1,ext⟩,chart⟩,g.2⟩ lo hi ha no hard

def FourthTrueResidualAfterDualComplete16PeakAndBothOriginalChartsDec27 (P:Scope):Scope:=
 FourthOutsideBothOriginalExtended49And28Dec27 (fun a b c=>
   (P a b c ∧ ¬Bank29.actualDualBankScopeDec27 a b c) ∧ FourthOriginal16PeakResidualShapeDec27 a b c)

theorem fourth_at_every_actual_scope_is_exactly_nonpay_for_dual_complete16_peak_and_both_original_charts_dec27 (P:Scope):
 RootPortFourth198 P ↔ RootPortFourth198 (FourthTrueResidualAfterDualComplete16PeakAndBothOriginalChartsDec27 P):=
 (fourth_at_every_actual_scope_is_exactly_nonpay_for_dual_and_the_original_16_peak_residual_shape_dec27 P).trans
 (fourth_at_every_actual_scope_is_exactly_outside_both_original_extended49_and_28_dec27 _)
#check @fourth_at_every_actual_scope_is_exactly_nonpay_for_dual_complete16_peak_and_both_original_charts_dec27
#print axioms fourth_at_every_actual_scope_is_exactly_nonpay_for_dual_complete16_peak_and_both_original_charts_dec27
end RectangularH3.Backwards107.YearEnd
