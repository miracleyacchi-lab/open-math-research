import CoreFanRationalGuard286
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Formal partial derivatives of a common-denominator record readout.
On the regular locus the ordinary quotient-rule matrix has exactly the
same rank as its polynomial numerator. -/
namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial Matrix
open RectangularH3.Contact

variable {K σ τ : Type*} [Field K]

noncomputable def fanRecordJacNum286 (D : MvPolynomial σ K)
    (A : τ → MvPolynomial σ K) : Matrix τ σ (MvPolynomial σ K) :=
  fun i j => D * pderiv j (A i) - A i * pderiv j D

noncomputable def fanRecordJac286 (D : MvPolynomial σ K)
    (A : τ → MvPolynomial σ K) (x : σ → K) : Matrix τ σ K :=
  fun i j => (eval x D * eval x (pderiv j (A i)) -
    eval x (A i) * eval x (pderiv j D)) / eval x D ^ 2

theorem fanRecordJac_eval286 (D : MvPolynomial σ K) (A : τ → MvPolynomial σ K)
    (x : σ → K) (hx : eval x D ≠ 0) :
    (fanRecordJacNum286 D A).map (eval x) = eval x D ^ 2 • fanRecordJac286 D A x := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, fanRecordJac286,
    fanRecordJacNum286, map_mul, map_sub]
  field_simp

theorem fan_aligned_formal_record_jacobian286 [Infinite K] [Fintype σ] [Fintype τ]
    (D : MvPolynomial σ K) (A : τ → MvPolynomial σ K)
    (dense : ∀ P : MvPolynomial τ K, P ≠ 0 →
      ∃ x : σ → K, eval x D ≠ 0 ∧ eval (fun i => eval x (A i) / eval x D) P ≠ 0)
    (P : MvPolynomial τ K) (hp : P ≠ 0)
    (actual : (σ → K) → Prop) (hActual : Generic actual)
    (seed : ∃ x, eval x D ≠ 0 ∧ Function.Surjective (fanRecordJac286 D A x).mulVec) :
    ∃ x, actual x ∧ eval x D ≠ 0 ∧ eval (fun i => eval x (A i) / eval x D) P ≠ 0 ∧
      Function.Surjective (fanRecordJac286 D A x).mulVec :=
  fan_rational_record_aligned_derivative286 D A dense P hp actual hActual
    (fanRecordJacNum286 D A) (fanRecordJac286 D A) 2 (fanRecordJac_eval286 D A) seed

#print axioms fan_aligned_formal_record_jacobian286
end RectangularH3.FortyEight.SmallWide
