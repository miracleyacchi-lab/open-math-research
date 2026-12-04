import Mathlib

namespace ResearchVerification

/-- The determinant identity used to normalize three projective forms. -/
theorem projectivePrimeDetIdentity (a b c d e f u v : ℚ) :
    (a*d-b*c)*(e*u+f*v) = (e*d-f*c)*(a*u+b*v)+(a*f-b*e)*(c*u+d*v) := by
  ring

/-- In the signed three-term matching case the quadratic is positive. -/
theorem projectivePrimeSignedQuadratic (A B C z : ℚ)
    (ha : 0 < A) (hc : 0 < C) (h : B^2 = 2*A*C) :
    0 < A*z^2+B*z+C := by
  have hh : 4*A*(A*z^2+B*z+C) = (2*A*z+B)^2+2*A*C := by
    calc
      4*A*(A*z^2+B*z+C) = (2*A*z+B)^2+4*A*C-B^2 := by ring
      _ = (2*A*z+B)^2+2*A*C := by rw [h]; ring
  have hp : 0 < 4*A*(A*z^2+B*z+C) := by
    rw [hh]
    positivity
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*A) hn)) hp

/-- The nine candidates are separately proved exhaustive in the paper proof.
This finite table only checks their cross products. -/
def projectivePrimeUnitPairs : Fin 9 → ℤ × ℤ :=
  ![(-4,1),(-1,1),(-1,4),(1,5),(1,2),(4,5),(5,4),(2,1),(5,1)]

theorem projectivePrimeCrossTable :
    ∀ i j : Fin 9, (projectivePrimeUnitPairs i).1 * (projectivePrimeUnitPairs j).2 -
      (projectivePrimeUnitPairs j).1 * (projectivePrimeUnitPairs i).2 ∣ (2520 : ℤ) ∨ i = j := by
  decide

/-- The elementary parity step for the {2,5}-unit classification. -/
theorem projectivePrimeFivePowModFour (w : ℕ) : ∃ k : ℕ, 5^w = 4*k+1 := by
  induction w with
  | zero => exact ⟨0, by norm_num⟩
  | succ w ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨5*k+1, ?_⟩
    rw [pow_succ,hk]
    ring

#print axioms projectivePrimeDetIdentity
#print axioms projectivePrimeSignedQuadratic
#print axioms projectivePrimeCrossTable
#print axioms projectivePrimeFivePowModFour

end ResearchVerification
