import Mathlib

namespace ResearchVerification

/-- Counts of two balanced periodic words of ordered densities differ by at most one
in the indicated direction on every finite interval. -/
theorem fourierIntervalBound (m n : ℤ) (x y : ℝ)
    (hm : x - 1 < (m : ℝ)) (hn : (n : ℝ) < y + 1) (hxy : y ≤ x) :
    n - m ≤ 1 := by
  by_contra! h
  have h' : (m : ℝ) + 2 ≤ (n : ℝ) := by
    exact_mod_cast (show m + 2 ≤ n by omega)
  linarith

/-- The two different transfer coefficients on a doubled edge force both values to vanish. -/
theorem fourierDoubleEdge {K : Type*} [Field K] {x y c d : K}
    (hcd : c ≠ d) (h₁ : y = c*x) (h₂ : y = d*x) : x = 0 ∧ y = 0 := by
  have he : (c-d)*x = 0 := by
    rw [sub_mul, ← h₁, ← h₂, sub_self]
  have hx : x = 0 := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hcd)
  exact ⟨hx, by simpa [hx] using h₁⟩

/-- Propagation along an oriented chain. -/
theorem fourierChainProduct {K : Type*} [Field K] (v c : ℕ → K)
    (h : ∀ i, v (i+1) = c i * v i) (n : ℕ) :
    v n = (∏ i ∈ Finset.range n, c i) * v 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n, ih, Finset.prod_range_succ]
    ring

/-- A closed chain with nonunit total multiplier has zero initial value. -/
theorem fourierCycleZero {K : Type*} [Field K] (v c : ℕ → K)
    (h : ∀ i, v (i+1) = c i * v i) (n : ℕ) (hc : v n = v 0)
    (hp : (∏ i ∈ Finset.range n, c i) ≠ 1) : v 0 = 0 := by
  have hh := fourierChainProduct v c h n
  have he : ((∏ i ∈ Finset.range n, c i)-1)*v 0 = 0 := by
    rw [sub_mul, one_mul, ← hh, hc, sub_self]
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hp)

/-- Exact budget for a rectangular growth block. -/
theorem fourierRectangularBudget (a b p t R D u q : ℤ)
    (h : t*(a*b-R) = p*(a+b-2)+D) (hq : t*q = a*t*u-p*u) :
    t*(a*(b+u)-(R+q)) = p*(a+b+u-2)+D := by
  nlinarith

end ResearchVerification

#print axioms ResearchVerification.fourierIntervalBound
#print axioms ResearchVerification.fourierDoubleEdge
#print axioms ResearchVerification.fourierChainProduct
#print axioms ResearchVerification.fourierCycleZero
#print axioms ResearchVerification.fourierRectangularBudget
