import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! BOUNDARY final quotient elimination once representatives have been
chosen on the same marks. The evaluator of the distinguished 3D block
is a genuine linear map e, and the other local residuals are lines. -/
namespace RectangularH3.OddBoundary137
open scoped BigOperators

/-- Independence of actual local evaluations modulo the range of the 3D
block implies injectivity of the sum of all their last evaluations. -/
theorem last_evaluation_zero {W V I : Type*} [Fintype I]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (e : W →ₗ[ℂ] V) (he : Function.Injective e) (line : I→V)
    (hl : LinearIndependent ℂ (fun i => e.range.mkQ (line i)))
    {w : W} {f : I→ℂ} (hf : e w + ∑ i, f i • line i = 0) :
    w = 0 ∧ ∀ i, f i=0 := by
  have ht : e.range.mkQ (e w)=0 := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨w,rfl⟩
  have hsum := congrArg e.range.mkQ hf
  simp only [map_add,map_sum,map_smul,map_zero,ht,zero_add] at hsum
  have hz := (Fintype.linearIndependent_iff.mp hl) f hsum
  refine ⟨?_,hz⟩
  simp [hz] at hf
  apply he
  simpa using hf

#print axioms last_evaluation_zero
end RectangularH3.OddBoundary137
