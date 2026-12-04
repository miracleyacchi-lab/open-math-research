import Mathlib

namespace ResearchVerification

/-- Absolute coefficient mass of an integer-root polynomial, after bounding
    its lower coefficients by `tail`. -/
theorem latticeRootCoefficientGap (x lead tail mass : ℕ)
    (hl : 1 ≤ lead) (ht : x * lead ≤ tail) (hm : lead + tail ≤ mass) :
    x + 1 ≤ mass := by
  have hx : x ≤ x * lead := by
    simpa using Nat.mul_le_mul_left x hl
  omega

/-- The final real inequality in the exceptional-lattice bound. -/
theorem latticeLinearOrSquare (B M U V : ℝ) (hB : 0 < B)
    (h : B * B < 4 * M * U * B + 4 * M ^ 2 * V) :
    B < 8 * M * U ∨ B ^ 2 < 8 * M ^ 2 * V := by
  by_contra hn
  push Not at hn
  have h₁ := mul_le_mul_of_nonneg_right hn.1 hB.le
  nlinarith [h₁, hn.2]

/-- From the rounded coefficient bound to the strict scale bound. -/
theorem latticeHalfRemainder (H d R D : ℤ)
    (hd : 2*d ≤ H) (hg : H < d + R + D) : H < 2*(R+D) := by
  omega

/-- Modular event bound after partitioning into regular chains. -/
theorem modularEventCardinality (N E K q : ℕ)
    (he : E + 1 ≤ 2*(K+1)) (hn : N ≤ q*(E+1)) :
    N ≤ 2*q*(K+1) := by
  calc
    N ≤ q*(E+1) := hn
    _ ≤ q*(2*(K+1)) := Nat.mul_le_mul_left q he
    _ = 2*q*(K+1) := by ring

/-- Rational separation and the cleared tail inequality give the next
    prime-power cap. -/
theorem modularRationalPeeling (A B q m : ℕ)
    (hg : A+1 ≤ 2*B) (ht : (2*B-A)*q ≤ 2*m*B) : q ≤ 2*m*B := by
  have hp : 1 ≤ 2*B-A := by omega
  calc
    q = 1*q := by simp
    _ ≤ (2*B-A)*q := Nat.mul_le_mul_right q hp
    _ ≤ 2*m*B := ht

end ResearchVerification

#print axioms ResearchVerification.latticeRootCoefficientGap
#print axioms ResearchVerification.latticeLinearOrSquare
#print axioms ResearchVerification.latticeHalfRemainder

#print axioms ResearchVerification.modularEventCardinality
#print axioms ResearchVerification.modularRationalPeeling
