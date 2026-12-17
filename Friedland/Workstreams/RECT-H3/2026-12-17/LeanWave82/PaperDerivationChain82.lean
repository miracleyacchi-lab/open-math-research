import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Chain rule expressed using a derivation of the target algebra. Applicable
to rational coordinate fields, not just affine polynomial coordinates. -/
namespace RectangularH3.Paper
open MvPolynomial
open scoped BigOperators
universe u
variable {K B J : Type u} [Field K] [CommRing B] [Algebra K B] [Fintype J]

theorem derivation_chain82 (D : Derivation K B B) (f : J → B) (p : MvPolynomial J K) :
    D (aeval f p) = ∑ j, aeval f (pderiv j p) * D (f j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp
  | add p q hp hq =>
      simp only [map_add, add_mul, Finset.sum_add_distrib, hp,hq]
  | mul_X p i hp =>
      simp only [map_mul, aeval_X, D.leibniz, smul_eq_mul, hp]
      have hab (j : J) : pderiv j (p * X i) =
          pderiv j p * X i + p * pderiv j (X i) := pderiv_mul
      simp only [hab, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
      have h1 : (∑ j, (aeval f (pderiv j p) * f i) * D (f j)) =
          f i * ∑ j, aeval f (pderiv j p) * D (f j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ac_rfl
      have h2 : (∑ j, (aeval f p * aeval f (pderiv j (X i : MvPolynomial J K))) * D (f j)) =
          aeval f p * D (f i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j hj hji
          simp [pderiv_X_of_ne (Ne.symm hji)]
        · simp
      rw [h1,h2,add_comm]

theorem gradient_killed82 (D : Derivation K B B) (f : J → B) (p : MvPolynomial J K)
    (hp : aeval f p = 0) : (∑ j, aeval f (pderiv j p) * D (f j)) = 0 := by
  rw [← derivation_chain82 D f p, hp, map_zero]

#print axioms derivation_chain82
#print axioms gradient_killed82
end RectangularH3.Paper
