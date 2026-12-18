import NearRepRawSource153

namespace RectangularH3.SmallWide.Split157
open Matrix Submodule RectangularH3.SmallWide.RepChart153
open scoped Matrix
noncomputable section
variable {F K D : Type*} [Field F] [Fintype K] [Fintype D]
variable [DecidableEq K] [DecidableEq D]

omit [Fintype D] in
/-- A candidate reduced frame is certified by one linear solve and the
chosen pivot. No numerical adjugate evaluation occurs in the witness. -/
theorem normalized_frame_eq_scaled (A : Matrix K K F) (B U : Matrix K D F)
    (h : A*U+B=0) :
    A.det • Matrix.fromRows U (1 : Matrix D D F) = pivotKernel A B := by
  have h1 : A*U = -B := by
    apply eq_neg_of_add_eq_zero_left
    exact h
  have h2 : A.det • U = -(A.adjugate*B) := by
    calc
      A.det • U = (A.adjugate*A)*U := by
        rw [Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
      _ = A.adjugate*(A*U) := Matrix.mul_assoc _ _ _
      _ = -(A.adjugate*B) := by rw [h1,Matrix.mul_neg]
  unfold pivotKernel
  ext i j
  cases i with
  | inl i => exact congrFun (congrFun h2 i) j
  | inr i => rfl

theorem normalized_frame_exact (A : Matrix K K F) (B U : Matrix K D F)
    (h : A*U+B=0) (hd : A.det≠0) :
    Function.Injective (Matrix.fromRows U (1 : Matrix D D F)).mulVec ∧
    LinearMap.range (Matrix.fromRows U (1 : Matrix D D F)).mulVecLin =
      LinearMap.ker (Matrix.fromCols A B).mulVecLin := by
  let W : Matrix (K⊕D) D F := Matrix.fromRows U 1
  have hW : A.det • W = pivotKernel A B := normalized_frame_eq_scaled A B U h
  have hmul (x : D → F) : (pivotKernel A B).mulVec x=A.det • W.mulVec x := by
    rw [← hW,Matrix.smul_mulVec]
  obtain ⟨hi,hr⟩ := pivotKernel_exact A B hd
  constructor
  · intro x y he
    apply hi
    rw [hmul,hmul]
    exact congrArg (A.det • ·) he
  · rw [← hr]
    apply le_antisymm
    · rintro v ⟨x,rfl⟩
      refine ⟨A.det⁻¹ • x,?_⟩
      change (pivotKernel A B).mulVec (A.det⁻¹ • x)=W.mulVec x
      rw [hmul,Matrix.mulVec_smul,smul_smul,mul_inv_cancel₀ hd,one_smul]
    · rintro v ⟨x,rfl⟩
      refine ⟨A.det • x,?_⟩
      change W.mulVec (A.det • x)=(pivotKernel A B).mulVec x
      rw [Matrix.mulVec_smul,hmul]

#print axioms normalized_frame_exact
end
end RectangularH3.SmallWide.Split157
