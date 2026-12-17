import SixOneCycleDet134
import Mathlib.Logic.Equiv.Prod

/-! The actual operator for disjoint weighted cycles of the same length is
block diagonal in the cycle coordinates. G49A's additive shift has
equal-length cycles. No independence of differently placed rows is assumed. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Polynomial Matrix
noncomputable section
variable {F : Type*} [Field F]
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype I] [Fintype J] in
theorem binH_disjoint_cycles
    (σ : J → Equiv.Perm I) (u : J → I → F) (e : J → I → ℕ) :
    binH (Equiv.prodCongrLeft σ) (fun ij => u ij.2 ij.1) (fun ij => e ij.2 ij.1) =
      Matrix.blockDiagonal (fun j => binH (σ j) (u j) (e j)) := by
  ext ⟨i,j⟩ ⟨i',j'⟩
  by_cases hj : j=j'
  · subst j'
    rw [Matrix.blockDiagonal_apply_eq]
    simp [binH_entry,Equiv.prodCongrLeft_apply]
  · rw [Matrix.blockDiagonal_apply_ne _ _ _ hj]
    simp [binH_entry,Equiv.prodCongrLeft_apply,hj,Ne.symm hj]

theorem binH_disjoint_cycles_det
    (σ : J → Equiv.Perm I) (u : J → I → F) (e : J → I → ℕ) :
    (binH (Equiv.prodCongrLeft σ) (fun ij => u ij.2 ij.1) (fun ij => e ij.2 ij.1)).det =
      ∏ j, (binH (σ j) (u j) (e j)).det := by
  rw [binH_disjoint_cycles,Matrix.det_blockDiagonal]

#print axioms binH_disjoint_cycles
#print axioms binH_disjoint_cycles_det
end
end RectangularH3.FirstAxes.SixOne
