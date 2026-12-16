import ContactChartJet
import Mathlib.Algebra.Polynomial.Derivative

namespace RectangularH3.Contact
open Polynomial
open scoped Matrix

variable {K I J H : Type*} [Field K] [Fintype I] [Fintype J] [Fintype H]

abbrev evalMatrix (t : K) (M : Matrix I J K[X]) : Matrix I J K :=
  M.map (Polynomial.eval t)

noncomputable abbrev jetMatrix (t : K) (M : Matrix I J K[X]) : Matrix I J K :=
  M.map (fun p => p.derivative.eval t)

omit [Fintype I] [Fintype J] in
theorem evalMatrix_mul (t : K) (L : Matrix I H K[X]) (R : Matrix H J K[X]) :
    evalMatrix t (L * R) = evalMatrix t L * evalMatrix t R := by
  ext i j
  simp [Matrix.mul_apply,Matrix.map_apply,eval_finsetSum,eval_mul]

omit [Fintype I] [Fintype J] in
theorem jetMatrix_mul (t : K) (L : Matrix I H K[X]) (R : Matrix H J K[X]) :
    jetMatrix t (L * R) = jetMatrix t L * evalMatrix t R + evalMatrix t L * jetMatrix t R := by
  ext i j
  simp [Matrix.mul_apply,Matrix.map_apply,derivative_mul,eval_finsetSum,
    eval_add,eval_mul,Finset.sum_add_distrib]

omit [Fintype I] [Fintype J] in
theorem evalMatrix_smul (t : K) (d : K[X]) (M : Matrix I J K[X]) :
    evalMatrix t (d • M) = d.eval t • evalMatrix t M := by
  ext i j
  simp [Matrix.map_apply,eval_mul]

omit [Fintype I] [Fintype J] in
theorem jetMatrix_smul (t : K) (d : K[X]) (M : Matrix I J K[X]) :
    jetMatrix t (d • M) = d.derivative.eval t • evalMatrix t M + d.eval t • jetMatrix t M := by
  ext i j
  simp [Matrix.map_apply,derivative_mul,eval_mul,eval_add]

omit [Fintype I] in
/-- A denominator-cleared pivot chart produces a lift of every kernel
vector at first order. This is a polynomial identity test, not a
hypothesis asserting the required lifts themselves. -/
theorem polynomial_chart_kernel_lift (t : K) (M : Matrix I J K[X]) (d : K[X])
    (L : Matrix I H K[X]) (R : Matrix H J K[X])
    (hd : d.eval t ≠ 0) (hchart : d • M = L * R)
    (hL : Function.Injective (evalMatrix t L).mulVec)
    (hR : Function.Surjective (evalMatrix t R).mulVec)
    (x : J → K) (hx : (evalMatrix t M).mulVec x = 0) :
    ∃ y : J → K, (jetMatrix t M).mulVec x = (evalMatrix t M).mulVec y := by
  have h₀ := congrArg (evalMatrix t) hchart
  rw [evalMatrix_smul,evalMatrix_mul] at h₀
  have h₁ := congrArg (jetMatrix t) hchart
  rw [jetMatrix_smul,jetMatrix_mul] at h₁
  have h0x := congrArg (fun P : Matrix I J K => P.mulVec x) h₀
  simp only [Matrix.smul_mulVec,← Matrix.mulVec_mulVec,hx,smul_zero] at h0x
  have hrx : (evalMatrix t R).mulVec x = 0 := hL (h0x.symm.trans (Matrix.mulVec_zero _).symm)
  obtain ⟨y,hy⟩ := hR ((jetMatrix t R).mulVec x)
  have h0y := congrArg (fun P : Matrix I J K => P.mulVec y) h₀
  simp only [Matrix.smul_mulVec,← Matrix.mulVec_mulVec,hy] at h0y
  have h1x := congrArg (fun P : Matrix I J K => P.mulVec x) h₁
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,hx,hrx,
    smul_zero,Matrix.mulVec_zero,zero_add] at h1x
  exact ⟨y,smul_right_injective _ hd (h1x.trans h0y.symm)⟩

#print axioms polynomial_chart_kernel_lift
end RectangularH3.Contact
