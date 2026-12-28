import TheKnownPhysicalFA148IsAlreadyInTheTrueOldTwoBillRosterOnAllLaterOfficialRootsDec28
open RectangularH3 RectangularH3.Backwards107
namespace RectangularH3.Backwards107.YearEnd.ExactEqualStockHitDec28
set_option maxRecDepth 10000
/-- The supply is the real old table with two distinguished heavy owners. No geometric hypothesis. -/
theorem every_numerically_sufficient_equal_stock_hits_the_original_two_bill_table
    {a b c t : ℕ} (hc : 4≤c) (ht : 0<t) (hab:a≤b) (ha:2*t≤a)
    (rank:expected a b c=c*t) (native:(a-t)*(b-t)≤expected a b c-t+t*(t-1)) :
    ActualArbitraryTwoBillsNativeIntegerTableAtTrueHeightDec26 a b c := by
  have ht1 : t-1+1=t := by omega
  let u : Fin 2 → Fin (c-2) := fun _ => ⟨0,by omega⟩
  refine ⟨2,c-2,t,t-1,0,0,u,u,(fun _ => (0 : Fin 1)),?_⟩
  refine ⟨by omega,?_,by decide,by omega,by omega,hab,by simpa only[ht1] using ha,by omega, Or.inl (by decide),?_,?_,?_⟩
  · rw [ht1,rank,←Nat.add_mul]
    congr 1 <;> omega
  · intro l
    simpa using ha
  · intro l
    simpa using native
  · simpa [ht1] using native
/-- When the critical rank is exactly c*t the true light budget follows directly from the unrounded volume. -/
theorem the_ordinary_unrounded_ceiling_alone_pays_every_equal_stock_with_no_receiver_bills
    {a b c t:ℕ} (hc:4≤c)(ht:0<t)(ab:a≤b)(room:2*t≤a)(rank:expected a b c=c*t) :
    ActualArbitraryTwoBillsNativeIntegerTableAtTrueHeightDec26 a b c := by
  have two : 2≤a+b := by omega
  have den : a+b+c-2=L a b+c := by unfold L; omega
  have pos : 0<L a b+c := by omega
  have vol : a*b*c≤(L a b+c)*expected a b c := by
    unfold expected
    rw [den]
    exact (ceilDiv_le_iff_le_mul pos).mp (le_refl _)
  have rect : a*b≤t*(L a b+c) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<c by omega)
    calc a*b*c ≤ (L a b+c)*expected a b c := vol
         _ = t*(L a b+c)*c := by rw [rank];ring
  have ta:t≤a := by omega
  have tb:t≤b := by omega
  have ct:t≤c*t := by simpa using Nat.mul_le_mul_right t (show 1≤c by omega)
  apply every_numerically_sufficient_equal_stock_hits_the_original_two_bill_table hc ht ab room rank
  rw [rank]
  unfold L at rect
  zify [ta,tb,ct,two,show 1≤t by omega] at rect ⊢
  nlinarith only [rect]
/-- On the ordered strict region the equal-stock width fits automatically: a counterexample would force the actual ceiling below itself. -/
theorem on_every_ordered_rectangular_format_divisibility_of_the_native_critical_rank_by_the_last_axis_is_already_a_true_two_bill_hit
    {a b c : ℕ} (ha:4≤a)(ab:a≤b)(bc:b<c)(div:c ∣ expected a b c) :
    ActualArbitraryTwoBillsNativeIntegerTableAtTrueHeightDec26 a b c := by
  obtain ⟨t,rank⟩ := div
  have hc:4≤c := by omega
  have cp:0<c := by omega
  have den : a+b+c-2=L a b+c := by unfold L;omega
  have pos:0<L a b+c := by omega
  have vol : a*b*c≤(L a b+c)*expected a b c := by
    unfold expected;rw[den];exact (ceilDiv_le_iff_le_mul pos).mp (le_refl _)
  have tp:0<t := by
    by_contra! h
    have hz:t=0:=by omega
    rw [rank,hz,Nat.mul_zero,Nat.mul_zero] at vol
    have p:0<a*b*c:=Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) cp
    omega
  have room:2*t≤a := by
    by_contra! bad
    have big: a+1≤2*t := by omega
    have bigc:=Nat.mul_le_mul_left c big
    have one : 1≤c*t:=Nat.mul_pos cp tp
    have tt:=Nat.sub_add_cancel one
    have slack : a*c≤2*(c*t-1) := by nlinarith only [bigc,tt,hc]
    have sd:2*b≤L a b+c:=by unfold L;omega
    have small:a*b*c≤(L a b+c)*(c*t-1) := by
      calc a*b*c = (a*c)*b := by ring
           _ ≤ (2*(c*t-1))*b := Nat.mul_le_mul_right _ slack
           _ = (c*t-1)*(2*b) := by ring
           _ ≤ (c*t-1)*(L a b+c) := Nat.mul_le_mul_left _ sd
           _ = _ := Nat.mul_comm ..
    have contra : expected a b c≤c*t-1 := by
      unfold expected;rw[den];exact (ceilDiv_le_iff_le_mul pos).mpr small
    rw [rank] at contra
    omega
  exact the_ordinary_unrounded_ceiling_alone_pays_every_equal_stock_with_no_receiver_bills hc tp ab room rank
/-- The original fixed-marks complex grid, stated on all ordered rectangular formats and not just on a finite table. -/
theorem every_ordered_rectangular_format_whose_critical_rank_is_divisible_by_its_last_axis_has_its_true_original_grid
    {a b c:ℕ} (ha:4≤a)(ab:a≤b)(bc:b<c)(div:c ∣ expected a b c) :
    GridSpan a b c (expected a b c) :=
  the_whole_pure_native_integer_table_with_arbitrary_receivers_and_unequal_two_way_bills_has_real_grid
    (on_every_ordered_rectangular_format_divisibility_of_the_native_critical_rank_by_the_last_axis_is_already_a_true_two_bill_hit ha ab bc div)
/-- These are literal nested unions in the adopted G. Thus no small-format or non-nine qualifier is necessary. -/
theorem original_two_bill_table_hits_the_true_current_G_on_absolutely_every_format
    {a b c:ℕ}(p:ActualArbitraryTwoBillsNativeIntegerTableAtTrueHeightDec26 a b c) :
    ActualLiteral679FA47TrueNineUpperAndFourShortFiveAllSixDec26 a b c := by
  have q : ActualCanonicalSharp118bFullLow9To30AllSevenFourAndTenThreeAllAxesDec26 a b c :=
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl p)))))
  exact Or.inl (Or.inl (Or.inl q))
/-- The genuine old guard in the actual finite A/B/C residual forces a non-integral height, not only a computational filter. -/
theorem any_actual_ordered_rectangular_residual_outside_the_current_original_roster_has_nondivisible_critical_rank
    {a b c:ℕ}(ha:4≤a)(ab:a≤b)(bc:b<c)
    (remaining:¬ActualLiteral679FA47TrueNineUpperAndFourShortFiveAllSixDec26 a b c) :
    ¬ c ∣ expected a b c := fun div => remaining (original_two_bill_table_hits_the_true_current_G_on_absolutely_every_format
      (on_every_ordered_rectangular_format_divisibility_of_the_native_critical_rank_by_the_last_axis_is_already_a_true_two_bill_hit ha ab bc div))
/-- Unconditional transfer on the actual quantified finite consumer, retaining its original cap, Q193 and all four nonhit tests. This adds no genuine cut: it exposes an old hit. -/
theorem every_finite_box_on_the_true_adopted_roster_can_be_read_only_on_nondivisible_original_critical_ends
    (B:Scope) : BoxExceptActual199 ActualLiteral679FA47TrueNineUpperAndFourShortFiveAllSixDec26 B ↔
    BoxExceptActual199 ActualLiteral679FA47TrueNineUpperAndFourShortFiveAllSixDec26
      (fun a b r => B a b r ∧ ¬smallRankHigh0225 a b r ∣ r) := by
  constructor
  · intro h a b r p
    exact h a b r p.1
  intro h a b r b0 win q mix one either long miss
  have hk := win
  obtain ⟨ha,hb,hr,he,v,_,_,_⟩ := hk
  obtain ⟨st,eq⟩ := direct_rank_top_window0711 ha hb hr he v
  have nondiv : ¬smallRankHigh0225 a b r ∣ r := by
    rw [←eq]
    exact any_actual_ordered_rectangular_residual_outside_the_current_original_roster_has_nondivisible_critical_rank st.first st.ordered₁ st.ordered₂ miss
  exact h a b r ⟨b0,nondiv⟩ win q mix one either long miss
/-- These are two of the 68 points beyond the original JDirect13 book; not two further official cuts. -/
theorem new_j81_points_225_and_318_have_original_critical_grids_and_were_already_inside_the_true_finite_roster :
    (GridSpan 20 21 45 225 ∧ ActualLiteral679FA47TrueNineUpperAndFourShortFiveAllSixDec26 20 21 45) ∧
    (GridSpan 24 25 53 318 ∧ ActualLiteral679FA47TrueNineUpperAndFourShortFiveAllSixDec26 24 25 53) := by
  have p := the_ordinary_unrounded_ceiling_alone_pays_every_equal_stock_with_no_receiver_bills (a:=20)(b:=21)(c:=45)(t:=5) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q := the_ordinary_unrounded_ceiling_alone_pays_every_equal_stock_with_no_receiver_bills (a:=24)(b:=25)(c:=53)(t:=6) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨?_,original_two_bill_table_hits_the_true_current_G_on_absolutely_every_format p⟩, ?_⟩
  · exact the_whole_pure_native_integer_table_with_arbitrary_receivers_and_unequal_two_way_bills_has_real_grid p
  · exact ⟨the_whole_pure_native_integer_table_with_arbitrary_receivers_and_unequal_two_way_bills_has_real_grid q,original_two_bill_table_hits_the_true_current_G_on_absolutely_every_format q⟩
end RectangularH3.Backwards107.YearEnd.ExactEqualStockHitDec28
