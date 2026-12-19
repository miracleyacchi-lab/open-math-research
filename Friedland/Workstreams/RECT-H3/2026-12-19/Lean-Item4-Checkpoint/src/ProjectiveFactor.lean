import ProjectiveCharts
import ContactColumns
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Linear restriction along the selected-mark evaluation subspace.
A covector annihilating the kernel of the evaluation matrix literally
factors through it; no dimension argument or generic extension is assumed. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
variable {K J H : Type*} [Field K] [Fintype J] [Fintype H]

theorem rect_dot (w : Matrix J H K) (x : J → K) (y : H → K) :
    (w *ᵥ y) ⬝ᵥ x = y ⬝ᵥ (wᵀ *ᵥ x) := by
  simp only [dotProduct,Matrix.mulVec_apply_eq_sum,Matrix.transpose_apply,Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem factors_through {w : Matrix J H K} (h : Function.Surjective (wᵀ.mulVec))
    (s : J → K) (hs : ∀ t, wᵀ *ᵥ t = 0 → s ⬝ᵥ t = 0) :
    ∃ y, w *ᵥ y = s := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  refine ⟨Bᵀ *ᵥ s,?_⟩
  apply dotProduct_eq
  intro t
  have hker : wᵀ *ᵥ (t-B *ᵥ (wᵀ *ᵥ t)) = 0 := by
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,hB,Matrix.one_mulVec,sub_self]
  have hd := hs _ hker
  rw [dotProduct_sub,sub_eq_zero] at hd
  rw [rect_dot,rect_dot,Matrix.transpose_transpose]
  rw [dotProduct_comm s] at hd
  exact hd.symm.trans (dotProduct_comm _ _)

omit [Fintype J] in
theorem eval_injective {w : J → H → K} (hw : FullEval w) (e : H ↪ J) :
    Function.Injective (Matrix.of w).mulVec := by
  intro s t he
  apply sub_eq_zero.mp
  apply hw e
  intro i
  change ((Matrix.of w) *ᵥ (s-t)) (e i) = 0
  rw [Matrix.mulVec_sub,he,sub_self]
  rfl

/-- Recover the actual selected scalar list from annihilation by all
legal (selected marks fixed) row-velocity functionals. -/
theorem selected_scalar_list {w : J → H → K} (hw : FullEval w) (e : H ↪ J)
    (s : J → K) (hs : ∀ t, (∀ h, ∑ j, w j h * t j = 0) → s ⬝ᵥ t = 0) :
    ∃ v : H → K, ∀ j, s j = ∑ h, w j h * v h := by
  have hsur := (Contact.mulVec_injective_iff_transpose_surjective (Matrix.of w)).mp
    (eval_injective hw e)
  obtain ⟨v,hv⟩ := factors_through hsur s (fun t ht => hs t (fun h =>
    congrFun ht h))
  exact ⟨v,fun j => (congrFun hv j).symm⟩

#print axioms selected_scalar_list
end
end RectangularH3.Projective
