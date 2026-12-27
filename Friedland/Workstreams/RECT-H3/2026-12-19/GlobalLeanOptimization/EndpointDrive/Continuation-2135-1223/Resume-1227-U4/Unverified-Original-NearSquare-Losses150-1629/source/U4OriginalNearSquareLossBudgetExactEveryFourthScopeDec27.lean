import U4OriginalNearSquareSmall150ExactLossesDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.Backwards107.YearEnd
/-- Original V24 lowerAxis numerical threshold, with all true original rank
and remainder quantities. The underlying Slice certificate is constructed. -/
def OriginalU4NearSquareActualLossesScopeDec27 (a b c:ℕ):Prop :=
 150≤a ∧ b≤2*a ∧ c≤2*L a b ∧
 (let r:=expected a b c
  c*deficit a b c+V24Central.losses (L a b) (deficit a b c) (r/c) c (r%c)≤r*L a b)
theorem original_near_square_loss_threshold_valid_dec27 : Valid OriginalU4NearSquareActualLossesScopeDec27 :=by
 intro a b c s g
 obtain ⟨d,p,cert⟩:=V24Central.lowerAxis s g.1 g.2.1 g.2.2.1 g.2.2.2
 exact V24Central.sliceGrid cert
theorem fourth_at_every_actual_scope_exactly_outside_original_near_square_loss_threshold_dec27 (P:Scope):
 RootPortFourth198 P ↔ RootPortFourth198
 (fun a b c=>P a b c ∧ ¬OriginalU4NearSquareActualLossesScopeDec27 a b c) :=by
 constructor
 · intro h a b c s g
   exact h s ⟨g.1.1,g.2⟩
 · intro h a b c s g lo hi ha no hard
   classical
   by_cases pay:OriginalU4NearSquareActualLossesScopeDec27 a b c
   · exact original_near_square_loss_threshold_valid_dec27 s pay
   · exact h s ⟨⟨g.1,pay⟩,g.2⟩ lo hi ha no hard
theorem true_near_square_nonpay_implies_original_loss_shortfall_dec27
 {a b c:ℕ}(ha:150≤a)(thin:b≤2*a)(cc:c≤2*L a b)
 (no:¬OriginalU4NearSquareActualLossesScopeDec27 a b c):
 let r:=expected a b c
 r*L a b<c*deficit a b c+V24Central.losses (L a b) (deficit a b c) (r/c) c (r%c) :=by
 intro r
 by_contra! pay
 exact no ⟨ha,thin,cc,pay⟩
#check @original_near_square_loss_threshold_valid_dec27
#print axioms original_near_square_loss_threshold_valid_dec27
#check @fourth_at_every_actual_scope_exactly_outside_original_near_square_loss_threshold_dec27
#print axioms fourth_at_every_actual_scope_exactly_outside_original_near_square_loss_threshold_dec27
#print axioms true_near_square_nonpay_implies_original_loss_shortfall_dec27
end RectangularH3.Backwards107.YearEnd
