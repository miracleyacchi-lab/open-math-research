import SharedMiddle
import Mathlib.LinearAlgebra.Span.Basic

namespace RectangularH3.OneSided
open MvPolynomial
open scoped Matrix BigOperators
noncomputable section
variable {P : Type*} [Fintype P] [DecidableEq P]

def yMatrix : Matrix P P (MvPolynomial (SharedVar P) ℂ) :=
  Matrix.of fun p j => X (.inl (j,p))

theorem shared_y_span :
    Contact.Generic (fun v : SharedVar P → ℂ =>
      Submodule.span ℂ (Set.range (sharedRel v)) = ⊤) := by
  have h : ∃ x : SharedVar P → ℂ,
      Function.Surjective (((yMatrix (P:=P)).map (eval x)).mulVec) := by
    let x : SharedVar P → ℂ := Sum.elim (fun jp => if jp.1 = jp.2 then 1 else 0) (fun _ => 0)
    have hx : ((yMatrix (P:=P)).map (eval x)) = 1 := by
      ext i j
      simp [yMatrix,x,Matrix.one_apply,eq_comm]
    exact ⟨x,by rw [hx]; intro f; exact ⟨f,by rw [Matrix.one_mulVec]⟩⟩
  apply (Contact.generic_surjective yMatrix h).mono
  intro v hv
  apply top_unique
  intro f _
  obtain ⟨u,hu⟩ := hv f
  have he : (∑ j : P, u j • sharedRel v (some j)) = f := by
    funext p
    simpa [Matrix.mulVec,dotProduct,yMatrix,sharedRel,sharedY,mul_comm] using congrFun hu p
  rw [← he]
  refine Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨some j,rfl⟩

#print axioms shared_y_span
end
end RectangularH3.OneSided
