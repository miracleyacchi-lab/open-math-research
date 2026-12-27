import U4MiddleTwoOriginalWholeGridDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.Backwards107.YearEnd

/-- The original V24Ledger27.MiddleTwo condition, no changed guards. -/
def OriginalPaid27MiddleTwoDec27 (a b c : ℕ) : Prop :=
  2*a≤b ∧ b<4*a ∧ 100≤b ∧ L a b+14≤c ∧ (3*a≤b ∨ L a b+20≤c) ∧
  2*(expected a b c/a)-b<14 ∧ c-L a b≤2*(expected a b c/a)-b+32

theorem original_middle_two_whole_physical_grid_at_every_actual_axis_dec27
 {a b c:ℕ}(ha:25≤a)(g:OriginalPaid27MiddleTwoDec27 a b c):
 GridSpan a b c (expected a b c) := by
 obtain ⟨w,u,bw,l,z,sm,k⟩:=g
 exact V24Central.short2 ha w u bw l z sm k

theorem fourth_at_every_actual_scope_is_exactly_nonpay_for_original_middle_two_dec27 (P:Scope):
 RootPortFourth198 P ↔
 RootPortFourth198 (fun a b c=>P a b c ∧ ¬OriginalPaid27MiddleTwoDec27 a b c):=by
 constructor
 · intro h a b c s g
   exact h s ⟨g.1.1,g.2⟩
 · intro h a b c s g lo hi ha no hard
   classical
   by_cases paid:OriginalPaid27MiddleTwoDec27 a b c
   · exact original_middle_two_whole_physical_grid_at_every_actual_axis_dec27 (by omega) paid
   · exact h s ⟨⟨g.1,paid⟩,g.2⟩ lo hi ha no hard

/-- The original middle-two guard is not the same as the earlier original
initial4 and quadratic/16x shape. It genuinely lies on their complementary
arithmetic width side for fourth axes >=48. This is not a W/G/Hard non-hit
witness, and old roster and native guards still have to be retained. -/
theorem original_middle_two_matches_the_fourth_complementary_arithmetic_width_dec27
 {a b c:ℕ}(ha:48≤a)(g:OriginalPaid27MiddleTwoDec27 a b c):
 3*b<a^2 ∧ (16*a≤b → 2*L a b≤c+5) ∧
 (2*L a b≤c+5 → 3*L a b<a^2) ∧ b<4*a := by
 obtain ⟨w,u,bw,l,z,sm,k⟩:=g
 have sq:12*a≤a^2 := by
   rw[Nat.pow_two]
   exact Nat.mul_le_mul_right a (by omega)
 have cb:c≤L a b+45:=by omega
 have ll:50<L a b:=by unfold L;omega
 refine ⟨by omega,?_,?_,u⟩
 · intro ww;omega
 · intro cc;omega

#check @original_middle_two_whole_physical_grid_at_every_actual_axis_dec27
#print axioms original_middle_two_whole_physical_grid_at_every_actual_axis_dec27
#check @fourth_at_every_actual_scope_is_exactly_nonpay_for_original_middle_two_dec27
#print axioms fourth_at_every_actual_scope_is_exactly_nonpay_for_original_middle_two_dec27
#check @original_middle_two_matches_the_fourth_complementary_arithmetic_width_dec27
#print axioms original_middle_two_matches_the_fourth_complementary_arithmetic_width_dec27
end RectangularH3.Backwards107.YearEnd
