import U4OriginalDual89PhysicalBankAtEveryMarkCountDec27R2
import OriginalComplete16AllAxesViaActual32AndTheTwoRemainingPhysicalColumnBranchesDec27
import PeakSquare
namespace RectangularH3.Backwards107.YearEnd
/-- Entire original lower/middle geometric window, with no extra degree,
rank-top or roster assumptions beyond the actual fourth input. -/
def ActualFourthOriginalComplete16RegionDec27 (a b c:ℕ):Prop :=
  16*a≤b ∧ c+6≤2*L a b

/-- Peak is the exact original physical upper construction. At a≥48 its
true availability is just this quadratic region and the upper seam. -/
def ActualFourthOriginalPeakUpperRegionDec27 (a b c:ℕ):Prop :=
  a^2≤3*L a b ∧ 2*L a b≤c+5

theorem original_peak_supply_needs_no_extra_width_or_floor_at_every_fourth_axis_dec27
 {a b c:ℕ}(ha:48≤a)(st:Strict a b c)(hi:3*b<deficit a b c)
 (u:ActualFourthOriginalPeakUpperRegionDec27 a b c):GridSpan a b c (expected a b c):=by
 obtain ⟨sq,edge⟩:=u
 have a0:48*a≤a*a:=Nat.mul_le_mul_right a ha
 rw[Nat.pow_two] at sq
 have len:L a b+2=a+b:=by unfold L;have:=st.ordered₁;omega
 have w:15*a≤L a b:=by omega
 have f:676≤b:=by omega
 exact V24Peak.upper (by omega) (by simpa only[Nat.pow_two] using sq) w f edge st.upper.le hi

theorem fourth_at_every_actual_scope_is_exactly_nonpay_for_original_complete16_and_peak_upper_dec27 (P:Scope):
 RootPortFourth198 P ↔ RootPortFourth198 (fun a b c=>(P a b c ∧ ¬ActualFourthOriginalComplete16RegionDec27 a b c) ∧ ¬ActualFourthOriginalPeakUpperRegionDec27 a b c):=by
 constructor
 · intro h a b c st g
   exact h st ⟨g.1.1.1,g.2⟩
 · intro h a b c st g lo hi ha no hard
   classical
   by_cases mn:ActualFourthOriginalComplete16RegionDec27 a b c
   · exact V24Central.complete16 (by omega) mn.1 lo hi mn.2
   by_cases up:ActualFourthOriginalPeakUpperRegionDec27 a b c
   · exact original_peak_supply_needs_no_extra_width_or_floor_at_every_fourth_axis_dec27 ha st hi up
   · exact h st ⟨⟨⟨g.1,mn⟩,up⟩,g.2⟩ lo hi ha no hard

/-- Exact V24Third27.trueFourth, on every arbitrary previous Scope.
The original complete16 and Peak cover all c, with a²≤3b only. -/
theorem original_v24_true_fourth_at_every_scope_on_the_entire_quadratic_b_sector_dec27 (P:Scope):
 RootPortFourth198 (fun a b c=>P a b c ∧ a^2≤3*b):=by
 intro a b c st g lo hi ha _ _
 have q:a^2≤3*b:=g.1.2
 have aa:48*a≤a*a:=Nat.mul_le_mul_right a ha
 have q0:a*a≤3*b:=by simpa only[Nat.pow_two] using q
 have w:16*a≤b:=by omega
 by_cases cap:c+6≤2*L a b
 · exact V24Central.complete16 (by omega) w lo hi cap
 have lb:b≤L a b:=by unfold L;omega
 have sq:a^2≤3*L a b:=q.trans (Nat.mul_le_mul_left 3 lb)
 exact original_peak_supply_needs_no_extra_width_or_floor_at_every_fourth_axis_dec27 ha st hi ⟨sq,by omega⟩

/-- This entire quadratic sector of the fourth input is now covered with
unconditional GridSpan by a central or an original upper geometric proof. -/
theorem every_fourth_axis_at_least_51_has_its_entire_original_quadratic_seam_grid_dec27
 {a b c:ℕ} (st:Strict a b c)(ha:51≤a)(sq:a^2≤3*L a b)(lo:L a b+5≤c)(hi:3*b<deficit a b c):
 GridSpan a b c (expected a b c):=by
 have aa:51*a≤a*a:=Nat.mul_le_mul_right a ha
 have s0:a*a≤3*L a b:=by simpa only[Nat.pow_two] using sq
 have len:L a b+2=a+b:=by unfold L;have:=st.ordered₁;omega
 have w:16*a≤b:=by omega
 by_cases cap:c+6≤2*L a b
 · exact V24Central.complete16 (by omega) w lo hi cap
 exact original_peak_supply_needs_no_extra_width_or_floor_at_every_fourth_axis_dec27 (by omega) st hi ⟨sq,by omega⟩

/-- The actual residual shape from these two original constructions.
This keeps the original fourth guards and explicitly exposes all three
V24Third27/V24Finish27 width-square restrictions. -/
def FourthOriginal16PeakResidualShapeDec27 (a b c:ℕ):Prop :=
  3*b<a^2 ∧ (16*a≤b → 2*L a b≤c+5) ∧ (2*L a b≤c+5 → 3*L a b<a^2)

theorem fourth_at_every_actual_scope_is_exactly_the_original_16_peak_residual_shape_dec27 (P:Scope):
 RootPortFourth198 P ↔ RootPortFourth198 (fun a b c=>P a b c ∧ FourthOriginal16PeakResidualShapeDec27 a b c):=by
 constructor
 · intro h a b c st g
   exact h st ⟨g.1.1,g.2⟩
 · intro h
   apply (fourth_at_every_actual_scope_is_exactly_nonpay_for_original_complete16_and_peak_upper_dec27 P).mpr
   intro a b c st g lo hi ha no hard
   have nc:¬ActualFourthOriginalComplete16RegionDec27 a b c:=g.1.1.2
   have np:¬ActualFourthOriginalPeakUpperRegionDec27 a b c:=g.1.2
   have w:16*a≤b → 2*L a b≤c+5:=by
     intro wide
     by_contra! bad
     exact nc ⟨wide,by omega⟩
   have edge:2*L a b≤c+5 → 3*L a b<a^2:=by
     intro upper
     by_contra! bad
     exact np ⟨bad,upper⟩
   have nsq:3*b<a^2:=by
     by_contra! q
     have aa:48*a≤a*a:=Nat.mul_le_mul_right a ha
     have q0:a*a≤3*b:=by simpa only[Nat.pow_two] using q
     have wb:16*a≤b:=by omega
     have u:=w wb
     have lb:b≤L a b:=by unfold L;omega
     have sq:a^2≤3*L a b:=q.trans (Nat.mul_le_mul_left 3 lb)
     exact np ⟨sq,u⟩
   exact h st ⟨⟨g.1.1.1,⟨nsq,w,edge⟩⟩,g.2⟩ lo hi ha no hard

theorem fourth_at_every_actual_scope_is_exactly_nonpay_for_the_original_dual_complete16_and_peak_dec27 (P:Scope):
 RootPortFourth198 P ↔ RootPortFourth198 (fun a b c=>((P a b c ∧ ¬Bank29.actualDualBankScopeDec27 a b c) ∧ ¬ActualFourthOriginalComplete16RegionDec27 a b c) ∧ ¬ActualFourthOriginalPeakUpperRegionDec27 a b c):=
 (fourth_at_every_actual_scope_is_exactly_nonpay_for_the_genuine_dual_bank_dec27 P).trans
  (fourth_at_every_actual_scope_is_exactly_nonpay_for_original_complete16_and_peak_upper_dec27 _)
theorem fourth_at_every_actual_scope_is_exactly_nonpay_for_dual_and_the_original_16_peak_residual_shape_dec27 (P:Scope):
 RootPortFourth198 P ↔ RootPortFourth198 (fun a b c=>(P a b c ∧ ¬Bank29.actualDualBankScopeDec27 a b c) ∧ FourthOriginal16PeakResidualShapeDec27 a b c):=
 (fourth_at_every_actual_scope_is_exactly_nonpay_for_the_genuine_dual_bank_dec27 P).trans
  (fourth_at_every_actual_scope_is_exactly_the_original_16_peak_residual_shape_dec27 _)
#check @fourth_at_every_actual_scope_is_exactly_nonpay_for_dual_and_the_original_16_peak_residual_shape_dec27
#print axioms fourth_at_every_actual_scope_is_exactly_nonpay_for_dual_and_the_original_16_peak_residual_shape_dec27
#check @original_v24_true_fourth_at_every_scope_on_the_entire_quadratic_b_sector_dec27
#print axioms original_v24_true_fourth_at_every_scope_on_the_entire_quadratic_b_sector_dec27
#check @every_fourth_axis_at_least_51_has_its_entire_original_quadratic_seam_grid_dec27
#print axioms every_fourth_axis_at_least_51_has_its_entire_original_quadratic_seam_grid_dec27
#check @fourth_at_every_actual_scope_is_exactly_the_original_16_peak_residual_shape_dec27
#print axioms fourth_at_every_actual_scope_is_exactly_the_original_16_peak_residual_shape_dec27
#check @fourth_at_every_actual_scope_is_exactly_nonpay_for_the_original_dual_complete16_and_peak_dec27
#print axioms fourth_at_every_actual_scope_is_exactly_nonpay_for_the_original_dual_complete16_and_peak_dec27
end RectangularH3.Backwards107.YearEnd
