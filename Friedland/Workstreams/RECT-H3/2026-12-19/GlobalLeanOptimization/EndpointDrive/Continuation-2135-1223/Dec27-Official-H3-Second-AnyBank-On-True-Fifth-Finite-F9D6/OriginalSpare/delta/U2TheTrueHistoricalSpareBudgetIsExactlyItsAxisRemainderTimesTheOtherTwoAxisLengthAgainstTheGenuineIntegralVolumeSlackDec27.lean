import U4True1037OriginalWScopeOnCanonicalRootDec27
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3.Packet.Multi.Spare
/-- At either ordered choice of owner, one exact integer comparison replaces
the old spare test (including a nonzero remainder of 1). No rank ceiling,
genericity, marks or residual assumptions are used for the equivalence. -/
theorem u2_the_original_historical_spare_slicing_budget_is_equivalent_to_the_exact_owner_remainder_fitting_the_undivided_volume_slack_dec27
  {a b c r:ℕ}(ha:0<a):
  Slice a b c r ↔ a*(b*c)+(r%a)*L b c≤(a+L b c)*r:=by
  have rhs:(a+L b c)*r=a*(r+(r/a)*(L b c))+(r%a)*(L b c):=by
    calc
      _=a*r+r*(L b c):=by ring
      _=a*r+(a*(r/a)+r%a)*(L b c):=by rw [Nat.div_add_mod]
      _=_:=by ring
  rw [rhs,Nat.add_le_add_iff_right]
  exact ⟨fun h=>Nat.mul_le_mul_left a h,fun h=>Nat.le_of_mul_le_mul_left (c:=a) h ha⟩
/-- True critical volume slack g = (L(a,b)+c)r−abc. At a strict ceiling
the identity below is automatic; writing it additively avoids arithmetic
truncation. This characterization distinguishes spare=1 positive and
negative cases correctly, unlike just ruling out remainders ≥2. -/
theorem u2_the_true_original_spare_at_either_owner_is_paid_exactly_when_its_axis_remainder_times_the_opposite_two_axis_length_fits_the_true_volume_slack_dec27
  {a b c r g:ℕ}(ha:0<a)(eq:(a+L b c)*r=a*(b*c)+g):
  Slice a b c r ↔ (r%a)*L b c≤g:=by
  rw [u2_the_original_historical_spare_slicing_budget_is_equivalent_to_the_exact_owner_remainder_fitting_the_undivided_volume_slack_dec27 ha,eq,Nat.add_le_add_iff_left]
/-- These old #20 and #21 guards are now discharged for all hard points
of either remainder, solely by their two original, exact volume gaps. -/
theorem u2_two_exact_old_axis_spare_gaps_on_a_true_hard_pencil_point_exclude_the_complete_old_band_and_all_pencil_spare_hits_dec27
  {a b c:ℕ}(hard:CurrentP71.hard a b c (expected a b c))
  (x:¬Slice a b c (expected a b c))(y:¬Slice b a c (expected a b c)):
  ¬allPencilSpareHit0243 a b c ∧ ¬bandCheapHit0158 a b c:=by
  let r:=expected a b c
  have p1:¬CurrentP71.pencil a b c r:=fun p=>hard (.inr (.inr (.inl p)))
  have p2:¬CurrentP71.pencil a c b r:=fun p=>hard (.inr (.inr (.inr (.inl p))))
  have p3:¬CurrentP71.pencil b c a r:=fun p=>hard (.inr (.inr (.inr (.inr p))))
  have noc:¬RectangularH3.ShortPencil.Wide.Certified a b c:=by
    intro h
    first
    | exact p1 (Or.inl h)
    | rcases h with z|z|z
      · exact p1 (Or.inl z)
      · exact p2 (Or.inl z)
      · exact p3 (Or.inl z)
  have both:¬allPencilSpareHit0243 a b c:=by rintro (u|u|u);exact noc u;exact x u;exact y u
  exact ⟨both,fun h=>both h.2⟩
/-- No hidden advance of cut: this discharges precisely both historical
spare/band gates. All undealt older predicates remain genuine obligations. -/
theorem u2_at_the_thirteen_owner_clipped_point_the_whole_historical_spare_and_band_hits_really_fail_despite_a_remainder_of_one_dec27
  : ¬allPencilSpareHit0243 14 319 3741 ∧ ¬bandCheapHit0158 14 319 3741:=by
  apply u2_two_exact_old_axis_spare_gaps_on_a_true_hard_pencil_point_exclude_the_complete_old_band_and_all_pencil_spare_hits_dec27
  · exact actual_three_axis_hard_from_one_scalar_pivot_gap_and_two_axis_ceil_slacks_Dec25 (T:=2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change ¬1193379≤1193097
    decide
  · change ¬52374≤49139
    decide
end RectangularH3.Backwards107.YearEnd
