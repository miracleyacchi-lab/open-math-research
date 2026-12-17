import ThirdGapGridReduced105
import ThirdGapGridThin105
import ThirdCanonicalLow105

namespace RectangularH3.EarlyTransport46
open scoped Nat

 /-- Exact third-gap dispatch after removing the realizable canonical slices. -/
theorem third_gap_grid_from_layer_four105 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (small : (¬a ∣ expected a b (a+b+1)) → ThirdSmallResidual105 a b →
      GridSpan a b (a+b+1) (expected a b (a+b+1)))
    (canonical : (¬a ∣ expected a b (a+b+1)) → ∀ s, 4≤s → s<a →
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
  apply third_gap_grid_thin105 ha hab small ?_ finite
  intro hd s hs hlo hhi hE h₁ h₂ h₃ h₄
  by_cases hw : s≤3
  · exact third_gap_canonical_le_three_grid105 ha hab hs hw hlo hE
  · exact canonical hd s (by omega) hs hlo hhi hE h₁ h₂ h₃ h₄

#print axioms third_gap_grid_from_layer_four105
end RectangularH3.EarlyTransport46

