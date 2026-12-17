import ThirdGapWithoutSix106
import ThirdCanonicalFour106

namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- Original third-gap geometry through canonical layer four, and axis six. -/
theorem third_gap_grid_from_layer_five106 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (small : (¬a ∣ expected a b (a+b+1)) → ThirdSmallWithoutSix106 a b →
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
  apply third_gap_grid_except_axis_six106 ha hab small ?_ finite
  intro hd t ht₄ ht hlo hhi hE h₁ h₂ h₃ h₄
  by_cases h : t≤4
  · exact third_gap_canonical_le_four_grid106 ha hab ht h hlo hE
  · exact canonical hd t (by omega) ht hlo hhi hE h₁ h₂ h₃ h₄

#print axioms third_gap_grid_from_layer_five106
end RectangularH3.EarlyTransport46

