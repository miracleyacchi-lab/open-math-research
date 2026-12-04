import Mathlib

namespace ResearchVerification

/-- The residue-field kernel argument for a Sylvester map with one constant input.
The bound on the degree of A suffices even when B has arbitrary degree. -/
theorem modularWordSylvesterKernel {F : Type*} [Field F]
    (c : F) (hc : c ≠ 0) (A B T : Polynomial F)
    (hT : T ≠ 0) (hA : A.natDegree < T.natDegree)
    (he : A * Polynomial.C c + B * T = 0) :
    A = 0 ∧ B = 0 := by
  have hc' : Polynomial.C c ≠ 0 := by simpa using hc
  have hb : B = 0 := by
    by_contra hb0
    have ha : A ≠ 0 := by
      intro ha0
      have hz : B * T = 0 := by simpa [ha0] using he
      exact (mul_ne_zero hb0 hT) hz
    have hdeg : (B * T).natDegree = B.natDegree + T.natDegree :=
      Polynomial.natDegree_mul hb0 hT
    have heq : B * T = -(A * Polynomial.C c) := by
      calc
        B * T = (A * Polynomial.C c + B * T) - A * Polynomial.C c := by ring
        _ = -(A * Polynomial.C c) := by rw [he, zero_sub]
    rw [heq, Polynomial.natDegree_neg, Polynomial.natDegree_mul ha hc',
      Polynomial.natDegree_C, add_zero] at hdeg
    omega
  have hz : A * Polynomial.C c = 0 := by simpa [hb] using he
  exact ⟨(mul_eq_zero.mp hz).resolve_right hc', hb⟩

/-- Clearing the denominator in the marked affine word leaves a constant
when the actual bottom value is a fixed point in the residue field. -/
theorem modularWordFixedPoint {R : Type*} [CommRing R]
    (m u z x : R) (h : m * z = u) :
    x * (m * z - u) + u = u := by
  simp [h]

/-- Division-free final rearrangement of the mass budget. -/
theorem modularWordAggregate (n mass t M B : ℝ)
    (hlo : n ≤ 2 * t * mass)
    (hhi : 4 * t * mass ≤ 4 * t * M * B + n + 8 * t * M^2 + 2*M) :
    n ≤ 4 * t * M * B + 8 * t * M^2 + 2*M := by
  nlinarith only [hlo, hhi]

end ResearchVerification

#print axioms ResearchVerification.modularWordSylvesterKernel
#print axioms ResearchVerification.modularWordFixedPoint
#print axioms ResearchVerification.modularWordAggregate
