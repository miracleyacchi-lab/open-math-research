import DuetU2.LeadingDegree
import DuetU2.Orbit

/-!
# `J(T) = I + S D(T)` の行列式と左核（第6.12節）

* 左核の方程式：`x J(t) = 0` ⇔ 全ての `i` で `x_i = -β_i t^{e_i} x_{π i}`（`vecMul_strip_eq_zero_iff`）。
* `J(0) = I` なので `det J ≠ 0`（`det_strip_ne_zero`）。
* 列の次数から `deg det J ≤ Σ e_j`（`natDegree_det_strip_le`）。
-/

namespace RectangularH3.DuetU2

open Polynomial Matrix Finset

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

theorem strip_apply (π : Equiv.Perm n) (β : n → K) (e : n → ℕ) (k i : n) :
    stripMatrix π β e k i = (if k = i then 1 else 0) + (if k = π i then C (β i) else 0) * X ^ e i := by
  simp only [stripMatrix, Matrix.add_apply, one_apply, mul_diagonal, map_apply, monomialMatrix,
    of_apply]
  split_ifs <;> simp

theorem vecMul_strip_eval_apply (π : Equiv.Perm n) (β : n → K) (e : n → ℕ) (t : K)
    (x : n → K) (i : n) :
    (x ᵥ* (stripMatrix π β e).map (eval t)) i = x i + x (π i) * (β i * t ^ e i) := by
  simp only [vecMul, dotProduct, map_apply, strip_apply, eval_add, eval_mul, eval_pow, eval_X,
    apply_ite (eval t), eval_one, eval_zero, eval_C, mul_add, Finset.sum_add_distrib, ite_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- 左核の方程式。 -/
theorem vecMul_strip_eq_zero_iff (π : Equiv.Perm n) (β : n → K) (e : n → ℕ) (t : K)
    (x : n → K) :
    x ᵥ* (stripMatrix π β e).map (eval t) = 0 ↔ ∀ i, x i = (-(β i) * t ^ e i) * x (π i) := by
  constructor
  · intro h i
    have := congrFun h i
    rw [vecMul_strip_eval_apply, Pi.zero_apply] at this
    rw [eq_neg_of_add_eq_zero_left this]; ring
  · intro h
    funext i
    rw [vecMul_strip_eval_apply, Pi.zero_apply, h i]
    ring

theorem strip_eval_zero (π : Equiv.Perm n) (β : n → K) (e : n → ℕ) (he : ∀ j, 1 ≤ e j) :
    (stripMatrix π β e).map (eval 0) = 1 := by
  refine Matrix.ext fun k i => ?_
  rw [map_apply, strip_apply, eval_add, eval_mul, eval_pow, eval_X,
    zero_pow (by have := he i; omega), mul_zero, add_zero, one_apply]
  split_ifs <;> simp

theorem det_strip_ne_zero (π : Equiv.Perm n) (β : n → K) (e : n → ℕ) (he : ∀ j, 1 ≤ e j) :
    (stripMatrix π β e).det ≠ 0 := by
  intro h
  have := (Polynomial.evalRingHom (0 : K)).map_det (stripMatrix π β e)
  rw [h, map_zero] at this
  have h1 : ((Polynomial.evalRingHom (0 : K)).mapMatrix (stripMatrix π β e)) = 1 := by
    rw [← strip_eval_zero π β e he]; rfl
  rw [h1, det_one] at this
  exact zero_ne_one this

/-- 列 `i` の成分の次数は `e i` 以下。 -/
theorem natDegree_strip_le (π : Equiv.Perm n) (β : n → K) (e : n → ℕ) (k i : n) :
    (stripMatrix π β e k i).natDegree ≤ e i := by
  rw [strip_apply]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · split_ifs <;> simp
  · refine (natDegree_mul_le).trans ?_
    split_ifs <;> simp

/-- 行列式の次数は `Σ e_j` 以下。 -/
theorem natDegree_det_strip_le (π : Equiv.Perm n) (β : n → K) (e : n → ℕ) :
    (stripMatrix π β e).det.natDegree ≤ ∑ j, e j := by
  rw [det_apply]
  refine natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  refine (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  exact Finset.sum_le_sum (fun i _ => natDegree_strip_le π β e (σ i) i)

end RectangularH3.DuetU2
