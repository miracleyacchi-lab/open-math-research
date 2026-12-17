import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

/-! Exact G49A §1.2 matrix polynomial division from the actual left-null
tests at all distinct roots. The cyclic matrix construction must establish
the hypotheses on the determinant and corank-one images separately. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Polynomial Matrix
noncomputable section
variable {F : Type*} [Field F] {m : ℕ}
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem poly_prod_dvd_of_eval_zero (t : Fin m → F) (ht : Function.Injective t)
    (f : Polynomial F) (hf : ∀ i, f.eval (t i)=0) :
    (∏ i, (X-C (t i))) ∣ f := by
  refine Fintype.prod_dvd_of_coprime (s := fun i => X-C (t i)) ?_ ?_
  · intro i j hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (ht.ne hij)))
  · intro i
    exact Polynomial.dvd_iff_isRoot.mpr (hf i)

def evalMatrix (x : F) (H : Matrix I I (Polynomial F)) : Matrix I I F :=
  H.map (Polynomial.evalRingHom x)

omit [DecidableEq I] in
theorem eval_mulVec (x : F) (H : Matrix I I (Polynomial F))
    (v : I → Polynomial F) (i : I) :
    (H.mulVec v i).eval x =
      (evalMatrix x H).mulVec (fun j => (v j).eval x) i := by
  simp [Matrix.mulVec,dotProduct,evalMatrix,Polynomial.eval_finsetSum]

theorem eval_adjugateMatrix (x : F) (H : Matrix I I (Polynomial F)) :
    evalMatrix x H.adjugate = (evalMatrix x H).adjugate := by
  exact (RingHom.map_adjugate (Polynomial.evalRingHom x) H)

theorem eval_detMatrix (x : F) (H : Matrix I I (Polynomial F)) :
    (H.det).eval x = (evalMatrix x H).det := by
  exact RingHom.map_det (Polynomial.evalRingHom x) H

/-- If every selected root imposes the complete corank-one image condition,
then the vector polynomial is in the actual polynomial image. -/
theorem bin_polynomial_image_iff
    (H : Matrix I I (Polynomial F)) (f : I → Polynomial F)
    (t : Fin m → F) (ht : Function.Injective t) (c : F) (hc : c≠0)
    (hdet : H.det = C c * ∏ i, (X-C (t i))) :
    (∀ i, ∃ y : I → F, (evalMatrix (t i) H).mulVec y = fun j => (f j).eval (t i)) ↔
      ∃ g : I → Polynomial F, H.mulVec g = f := by
  classical
  constructor
  · intro hroot
    have hdet0 : H.det ≠ 0 := by
      rw [hdet]
      exact mul_ne_zero (C_ne_zero.mpr hc)
        (Finset.prod_ne_zero_iff.mpr (by intro j _; exact X_sub_C_ne_zero _))
    have hs (i : Fin m) : (evalMatrix (t i) H).det=0 := by
      rw [← eval_detMatrix,hdet,Polynomial.eval_mul,Polynomial.eval_prod]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp),mul_zero]
    have hzero (j : I) (i : Fin m) : (H.adjugate.mulVec f j).eval (t i)=0 := by
      obtain ⟨y,hy⟩ := hroot i
      rw [eval_mulVec, eval_adjugateMatrix, ← hy, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        hs, zero_smul, Matrix.zero_mulVec, Pi.zero_apply]
    have hdiv (j : I) : H.det ∣ H.adjugate.mulVec f j := by
      have hj := poly_prod_dvd_of_eval_zero t ht (H.adjugate.mulVec f j) (hzero j)
      rw [hdet]
      obtain ⟨q,hq⟩ := hj
      refine ⟨C c⁻¹*q,?_⟩
      rw [hq]
      let P : Polynomial F := ∏ i, (X-C (t i))
      change P*q = (C c*P)*(C c⁻¹*q)
      calc
        _ = (C c*C c⁻¹)*(P*q) := by rw [← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
        _ = _ := by ring
    choose g hg using hdiv
    have he : H.adjugate.mulVec f = H.det • g := funext fun j => hg j
    have hmul : H.det • f = H.det • H.mulVec g := by
      calc
        _ = H.mulVec (H.adjugate.mulVec f) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = _ := by rw [he, Matrix.mulVec_smul]
    refine ⟨g,funext fun j => ?_⟩
    have hz := congrFun hmul j
    change H.det * f j = H.det * (H.mulVec g j) at hz
    exact (mul_left_cancel₀ hdet0 hz).symm
  · rintro ⟨g, rfl⟩ i
    exact ⟨fun j => (g j).eval (t i), funext fun j => (eval_mulVec (t i) H g j).symm⟩

#print axioms poly_prod_dvd_of_eval_zero
#print axioms bin_polynomial_image_iff
end
end RectangularH3.FirstAxes.SixOne
