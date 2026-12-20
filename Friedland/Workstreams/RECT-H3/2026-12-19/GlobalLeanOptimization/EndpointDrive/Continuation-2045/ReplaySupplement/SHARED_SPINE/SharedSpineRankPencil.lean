import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Algebra.Polynomial.Roots

namespace RectangularH3.SharedSpine
open Matrix Polynomial

/-- Literal mixed-column statement for the rank pencil in LIFTS.
If a selected square minor is identically singular and the j-th
constant column is zero, replacing only that column by its moving
part still gives a singular matrix. No differentiability is needed. -/
theorem zero_column_rank_pencil {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (j : n) (hzero : ∀ i, A i j = 0)
    (hdet : ∀ t : ℂ, (A+t • B).det=0) :
    (A.updateCol j (fun i => B i j)).det = 0 := by
  let P : Matrix n n ℂ[X] := A.map C+(X : ℂ[X]) • B.map C
  let v : n → ℂ[X] := fun i => C (B i j)
  let Q := P.updateCol j v
  have hP : P.updateCol j ((X : ℂ[X]) • v) = P := by
    ext i k
    by_cases hk : k=j
    · subst k
      simp [P,v,hzero]
    · simp [hk]
  have hfactor : P.det = (X : ℂ[X])*Q.det := by
    rw [← det_updateCol_smul, hP]
  have hEval : ∀ t : ℂ, P.det.eval t=0 := by
    intro t
    rw [show P.det.eval t = (P.map (Polynomial.evalRingHom t)).det from
      (Polynomial.evalRingHom t).map_det P]
    have H : P.map (Polynomial.evalRingHom t) = A+t • B := by
      ext i k
      simp [P]
      exact mul_comm _ _
    rw [H,hdet]
  have hP0 : P.det=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hall : { t : ℂ | Polynomial.IsRoot P.det t } = Set.univ := by
      ext t
      simp [Polynomial.IsRoot,hEval]
    rw [hall]
    let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n:ℂ)) Nat.cast_injective
    exact Set.infinite_univ
  have hQ0 : Q.det=0 := (mul_eq_zero.mp (hfactor ▸ hP0)).resolve_left Polynomial.X_ne_zero
  have hQ : Q.map (Polynomial.evalRingHom 0) = A.updateCol j (fun i => B i j) := by
    ext i k
    by_cases hk : k=j
    · subst k
      simp [Q,P,v]
    · simp [Q,P,hk]
  have h : Q.det.eval 0=0 := by simp [hQ0]
  rw [show Q.det.eval 0 = (Q.map (Polynomial.evalRingHom 0)).det from
    (Polynomial.evalRingHom 0).map_det Q, hQ] at h
  exact h

#print axioms zero_column_rank_pencil
end RectangularH3.SharedSpine
