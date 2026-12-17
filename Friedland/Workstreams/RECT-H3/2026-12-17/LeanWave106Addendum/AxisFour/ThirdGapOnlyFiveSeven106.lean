import ThirdGapFromLayerFive106
import FourAllGapThree106

namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- Axes four and six are completely discharged by actual original-grid witnesses. -/
def ThirdSmallFiveSeven106 (a b : Nat) : Prop :=
  (a=5 ∧ ((b%2=0 ∧ b<20) ∨ (b%2=1 ∧ b<65))) ∨
  (a=7 ∧ 20≤b ∧ ((b%2=0 ∧ b<132) ∨ (b%2=1 ∧ b<41)))

theorem third_gap_grid_only_five_seven106 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (small : (¬a ∣ expected a b (a+b+1)) → ThirdSmallFiveSeven106 a b →
      GridSpan a b (a+b+1) (expected a b (a+b+1)))
    (canonical : (¬a ∣ expected a b (a+b+1)) → ∀ s, 5≤s → s<a →
      s*(a+b-2-s+1)≤a*b-expected a b (a+b+1) →
      a*b-expected a b (a+b+1)<(s+1)*(a+b-2-s) →
      a*b-expected a b (a+b+1)≤s*(a+b-2) →
      2*s+1≤a → a+1≤4*s → (a-2*s)*b+2≤s*(2*a-1) → b+2≤4*s*s+s →
      GridSpan a b (a+b+1) (expected a b (a+b+1)))
    (finite : (¬a ∣ expected a b (a+b+1)) → ¬ThirdFourFixture105 a b →
      (5≤a → 17≤b → expected a b (a+b+1)≠(a*(2*b+3)) ⌈/⌉ 4) →
      ((9≤a ∧ a<25 ∧ 2*b≤(3*a-1)*(2*a-1)) ∨
      (25≤a ∧ a<116 ∧ b<696)) → GridSpan a b (a+b+1) (expected a b (a+b+1))) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  apply third_gap_grid_from_layer_five106 ha hab ?_ canonical finite
  intro hd hs
  rcases hs with rfl | h5 | h7
  · exact third_gap_four_all106 hab
  · exact small hd (Or.inl h5)
  · exact small hd (Or.inr h7)

#print axioms third_gap_grid_only_five_seven106
end RectangularH3.EarlyTransport46

