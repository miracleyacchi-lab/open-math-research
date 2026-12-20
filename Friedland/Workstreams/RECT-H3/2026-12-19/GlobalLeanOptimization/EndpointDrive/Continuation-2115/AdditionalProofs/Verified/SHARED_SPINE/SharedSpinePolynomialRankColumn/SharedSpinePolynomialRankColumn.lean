import SharedSpineRankPencil
import Mathlib.Algebra.Polynomial.Inductions

namespace RectangularH3.SharedSpine
open Matrix Polynomial

/-- For a polynomial rank curve, the zero base column can be divided by
the parameter. The residual column at zero is precisely coefficient 1. -/
theorem zero_column_polynomial_rank_curve {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ[X]) (j : n) (hzero : ∀ i, (P i j).coeff 0 = 0)
    (hdet : ∀ t : ℂ, (P.map (Polynomial.evalRingHom t)).det = 0) :
    ((P.map (fun p => p.coeff 0)).updateCol j (fun i => (P i j).coeff 1)).det = 0 := by
  let v : n → ℂ[X] := fun i => (P i j).divX
  let Q := P.updateCol j v
  have hP : P.updateCol j ((X : ℂ[X]) • v) = P := by
    apply Matrix.ext
    intro i k
    by_cases hk : k=j
    · subst k
      simp only [Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul, v]
      simpa only [hzero i, Polynomial.C_0, add_zero] using Polynomial.X_mul_divX_add (P i j)
    · simp [hk]
  have hfactor : P.det = (X : ℂ[X])*Q.det := by
    rw [← Matrix.det_updateCol_smul, hP]
  have hEval : ∀ t : ℂ, P.det.eval t=0 := by
    intro t
    rw [show P.det.eval t = (P.map (Polynomial.evalRingHom t)).det from
      (Polynomial.evalRingHom t).map_det P, hdet]
  have hP0 : P.det=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hall : { t : ℂ | Polynomial.IsRoot P.det t } = Set.univ := by
      ext t
      simp [Polynomial.IsRoot,hEval]
    rw [hall]
    let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n:ℂ)) Nat.cast_injective
    exact Set.infinite_univ
  have hQ0 : Q.det=0 := (mul_eq_zero.mp (hfactor ▸ hP0)).resolve_left Polynomial.X_ne_zero
  have hQ : Q.map (Polynomial.evalRingHom 0) =
      (P.map (fun p => p.coeff 0)).updateCol j (fun i => (P i j).coeff 1) := by
    apply Matrix.ext
    intro i k
    by_cases hk : k=j
    · subst k
      simp [Q,v, ← coeff_zero_eq_eval_zero, coeff_divX]
    · simp [Q,hk, ← coeff_zero_eq_eval_zero]
  have h : Q.det.eval 0=0 := by simp [hQ0]
  rw [show Q.det.eval 0 = (Q.map (Polynomial.evalRingHom 0)).det from
    (Polynomial.evalRingHom 0).map_det Q, hQ] at h
  exact h

#print axioms zero_column_polynomial_rank_curve
end RectangularH3.SharedSpine
