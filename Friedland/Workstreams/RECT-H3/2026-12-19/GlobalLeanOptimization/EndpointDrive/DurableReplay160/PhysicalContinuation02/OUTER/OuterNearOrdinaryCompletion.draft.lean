import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace RectangularH3.PaperOuter44.Receiver
open Matrix
noncomputable section
variable {J C K : Type} [Fintype J] [Fintype C] [Fintype K]
  [DecidableEq J] [DecidableEq C]

/-- For an actual group with selected columns J, the ordinary rows
are the literal complementary coordinate axes C. Their determinant
test on the original quotient is upper triangular. -/
theorem near_ordinary_coordinate_completion
    (E : J ⊕ C ≃ K) (A : Matrix J K ℂ)
    (hA : (A.submatrix id (fun j => E (.inl j))).det ≠ 0) :
    ∃ D : Matrix (J ⊕ C) K ℂ, Function.Surjective D.mulVec ∧
      (∀ j k, D (.inl j) k = A j k) ∧
      ∀ c k, D (.inr c) (E k)=if k=.inr c then 1 else 0 := by
  let T := Matrix.fromBlocks (A.submatrix id (fun j => E (.inl j)))
    (A.submatrix id (fun c => E (.inr c))) (0 : Matrix C J ℂ) 1
  have hT : T.det ≠ 0 := by
    change (Matrix.fromBlocks _ _ (0 : Matrix C J ℂ) 1).det ≠ 0
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]
    exact hA
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hT))
  let D := T.submatrix id E.symm
  refine ⟨D,?_,?_,?_⟩
  · intro z
    obtain ⟨v,hv⟩ := hs z
    refine ⟨v ∘ E.symm,?_⟩
    rw [Matrix.submatrix_mulVec_equiv]
    exact hv
  · intro j k
    dsimp [D]
    cases h : E.symm k with
    | inl l =>
      have he : E (.inl l)=k := by rw [← h,E.apply_symm_apply]
      simpa [T,h] using congrArg (A j) he
    | inr l =>
      have he : E (.inr l)=k := by rw [← h,E.apply_symm_apply]
      simpa [T,h] using congrArg (A j) he
  · intro c k
    change T (.inr c) (E.symm (E k)) = _
    rw [E.symm_apply_apply]
    cases k with
    | inl j => rfl
    | inr j => simp [T,Matrix.one_apply,eq_comm]

#print axioms near_ordinary_coordinate_completion
end
end RectangularH3.PaperOuter44.Receiver
