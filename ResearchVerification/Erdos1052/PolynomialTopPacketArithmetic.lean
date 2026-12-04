import Mathlib

namespace ResearchVerification

/-- The balanced-remainder argument after the resultant estimate. -/
theorem polynomialRemainderBound (h n k L : ℕ)
    (hs : h ≤ 4*k*L+4) (hk : k*h ≤ n+h) :
    h*h ≤ 4*n*L+(4*L+4)*h := by
  have h1 := Nat.mul_le_mul_right h hs
  have h2 := Nat.mul_le_mul_right (4*L) hk
  nlinarith only [h1, h2]

/-- Three values of a quadratic, in a division-free interpolation identity. -/
theorem polynomialQuadraticDifference (c0 c1 c2 x y z : ℤ) :
    (y-z)*(c0+c1*x+c2*x*x-1) +
    (z-x)*(c0+c1*y+c2*y*y-1) +
    (x-y)*(c0+c1*z+c2*z*z-1) =
    c2*(x-y)*(x-z)*(y-z) := by ring

/-- The degree-two instance of the Vandermonde divisibility step. -/
theorem polynomialQuadraticSpacing (R c0 c1 c2 x y z : ℤ)
    (hx : R ∣ c0+c1*x+c2*x*x-1)
    (hy : R ∣ c0+c1*y+c2*y*y-1)
    (hz : R ∣ c0+c1*z+c2*z*z-1) :
    R ∣ c2*(x-y)*(x-z)*(y-z) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  obtain ⟨c, hc⟩ := hz
  refine ⟨(y-z)*a+(z-x)*b+(x-y)*c, ?_⟩
  calc
    _ = (y-z)*(c0+c1*x+c2*x*x-1) +
        (z-x)*(c0+c1*y+c2*y*y-1) +
        (x-y)*(c0+c1*z+c2*z*z-1) :=
      (polynomialQuadraticDifference c0 c1 c2 x y z).symm
    _ = _ := by rw [ha, hb, hc]; ring

/-- The final contradiction from the two mass estimates. -/
theorem polynomialMassContradiction (s a m l : ℝ)
    (ha : 0 < a) (hm : 0 < m) (hl : 0 < l)
    (hlo : a / (2*m*l) < s) (hhi : s ≤ a / (4*m*l)) : False := by
  have hd : 0 < 2*m*l := by positivity
  have he : 0 < 4*m*l := by positivity
  have h1 := (div_lt_iff₀ hd).mp hlo
  have h2 := (le_div_iff₀ he).mp hhi
  nlinarith only [h1, h2, ha]

#print axioms ResearchVerification.polynomialRemainderBound
#print axioms ResearchVerification.polynomialQuadraticDifference
#print axioms ResearchVerification.polynomialQuadraticSpacing
#print axioms ResearchVerification.polynomialMassContradiction

end ResearchVerification
