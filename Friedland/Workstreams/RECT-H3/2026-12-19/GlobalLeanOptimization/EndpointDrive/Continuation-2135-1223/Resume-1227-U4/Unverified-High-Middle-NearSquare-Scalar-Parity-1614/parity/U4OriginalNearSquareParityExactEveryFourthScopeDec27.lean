import U4OriginalNearSquareUnboundedOriginalInnerDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.Backwards107.YearEnd
def OriginalU4NearSquareParityScopeDec27 (a b c:ℕ):Prop :=
 480≤a ∧ b≤2*a ∧ c≤2*L a b ∧
 (L a b%2=1 ∨ deficit a b c%2=0 ∨ c*(deficit a b c+1)≤expected a b c*L a b)
theorem original_near_square_parity_valid_dec27 : Valid OriginalU4NearSquareParityScopeDec27 := by
 intro a b c s g
 exact V24Central.inner s g.1 g.2.1 g.2.2.1 g.2.2.2
theorem fourth_at_every_actual_scope_exactly_outside_original_near_square_parity_dec27 (P:Scope):
 RootPortFourth198 P ↔ RootPortFourth198
 (fun a b c=>P a b c ∧ ¬OriginalU4NearSquareParityScopeDec27 a b c) :=by
 constructor
 · intro h a b c s g
   exact h s ⟨g.1.1,g.2⟩
 · intro h a b c s g lo hi ha no hard
   classical
   by_cases pay:OriginalU4NearSquareParityScopeDec27 a b c
   · exact original_near_square_parity_valid_dec27 s pay
   · exact h s ⟨⟨g.1,pay⟩,g.2⟩ lo hi ha no hard
theorem actual_near_square_parity_nonpay_has_the_true_three_numeric_obstructions_dec27
 {a b c:ℕ}(ha:480≤a)(thin:b≤2*a)(cc:c≤2*L a b)
 (no:¬OriginalU4NearSquareParityScopeDec27 a b c):
 L a b%2=0 ∧ deficit a b c%2=1 ∧ expected a b c*L a b<c*(deficit a b c+1) := by
 unfold OriginalU4NearSquareParityScopeDec27 at no
 omega
#check @original_near_square_parity_valid_dec27
#print axioms original_near_square_parity_valid_dec27
#check @fourth_at_every_actual_scope_exactly_outside_original_near_square_parity_dec27
#print axioms fourth_at_every_actual_scope_exactly_outside_original_near_square_parity_dec27
#print axioms actual_near_square_parity_nonpay_has_the_true_three_numeric_obstructions_dec27
end RectangularH3.Backwards107.YearEnd
