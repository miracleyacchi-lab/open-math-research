import PaperArcSolve65
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open scoped Polynomial
namespace RectangularH3.Paper
open RectangularH3.PaperArc65
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "EndC" => (ι → ℂ) →ₗ[ℂ] (ι → ℂ)

noncomputable def endPencil68 (A B : EndC) : Matrix ι ι ℂ[X] :=
  Matrix.of fun i j => Polynomial.C (LinearMap.toMatrix' A i j)+
    Polynomial.X*Polynomial.C (LinearMap.toMatrix' B i j)

theorem endPencil_eval68 (A B : EndC) (t : ℂ) :
    evalM t (endPencil68 A B)=LinearMap.toMatrix' (A+t • B) := by
  ext i j
  change (Polynomial.C (LinearMap.toMatrix' A i j)+
    Polynomial.X*Polynomial.C (LinearMap.toMatrix' B i j)).eval t=_
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    LinearMap.toMatrix'_apply,LinearMap.add_apply,Pi.add_apply,LinearMap.smul_apply,
    Pi.smul_apply,smul_eq_mul]

theorem endMatrix_det_ne_zero_iff68 (A : EndC) :
    (LinearMap.toMatrix' A).det≠0 ↔ Function.Bijective A := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro h
    have hi := Matrix.mulVec_injective_iff_isUnit.2 h
    have hs := Matrix.mulVec_surjective_iff_isUnit.2 h
    refine ⟨fun x y hxy => hi ?_,fun y => ?_⟩
    · simpa only [LinearMap.toMatrix'_mulVec] using hxy
    · obtain ⟨x,hx⟩ := hs y
      exact ⟨x,by simpa only [LinearMap.toMatrix'_mulVec] using hx⟩
  · intro h
    apply Matrix.mulVec_injective_iff_isUnit.1
    intro x y hxy
    apply h.1
    simpa only [LinearMap.toMatrix'_mulVec] using hxy

theorem bijective_row_open68 (A B : EndC) (hA : Function.Bijective A) :
    ∃ g : ℂ[X], g.eval 0≠0 ∧ ∀ t, g.eval t≠0 → Function.Bijective (A+t • B) := by
  refine ⟨(endPencil68 A B).det,?_,fun t ht => ?_⟩
  · rw [← eval_det,endPencil_eval68,zero_smul,add_zero]
    exact (endMatrix_det_ne_zero_iff68 A).2 hA
  · apply (endMatrix_det_ne_zero_iff68 _).1
    rwa [← endPencil_eval68 A B t,eval_det]
end
#print axioms bijective_row_open68
end RectangularH3.Paper
