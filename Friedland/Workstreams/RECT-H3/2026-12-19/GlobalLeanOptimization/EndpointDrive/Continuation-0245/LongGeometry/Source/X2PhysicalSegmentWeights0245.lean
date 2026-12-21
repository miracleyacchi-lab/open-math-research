import Mathlib.LinearAlgebra.Lagrange

/-! Exact scalar readout for V24 §8.42. The vector row with
k+1 distinct nodes has the two evaluation weights at 0 and at α*,
both componentwise nonzero under the original node separations. -/
namespace RectangularH3.X2
open Polynomial
open scoped BigOperators

noncomputable def segmentWeight0245 {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → K) (x : K) (i : Fin n) : K :=
  (Lagrange.basis Finset.univ α i).eval x

theorem segment_weight_ne_zero_0245 {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → K) (hα : Function.Injective α)
    (x : K) (hx : ∀ i, x ≠ α i) (i : Fin n) :
    segmentWeight0245 α x i ≠ 0 := by
  unfold segmentWeight0245 Lagrange.basis
  rw [eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X]
  exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr (fun h => hji (hα h).symm)))
    (sub_ne_zero.mpr (hx j))

theorem segment_weight_power_0245 {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → K) (hα : Function.Injective α) (x : K) (r : Fin n) :
    (∑ i, segmentWeight0245 α x i * α i ^ (r : ℕ)) = x ^ (r : ℕ) := by
  have hd : ((X : K[X]) ^ (r : ℕ)).degree < (Finset.univ : Finset (Fin n)).card := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast r.isLt
  have h := congrArg (eval x) (Lagrange.eq_interpolate (s:=Finset.univ) (v:=α) hα.injOn hd)
  simpa only [eval_pow,eval_X,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,
    segmentWeight0245, mul_comm] using h.symm

#print axioms segment_weight_ne_zero_0245
#print axioms segment_weight_power_0245
end RectangularH3.X2
