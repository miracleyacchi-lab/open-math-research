import Mathlib.LinearAlgebra.Matrix.Rank

namespace RectangularH3.X2

/-- Guard-cleared numerators may have different exact nonzero factors
in each original marked column and in the free-third block. -/
theorem rank_eq_of_nonzero_column_scale0203 {K I J : Type*}
    [Field K] [Fintype I] [Fintype J]
    (A B : Matrix I J K) (d : J → K) (hne : ∀ j,d j≠0)
    (he : ∀ j,B.col j=d j • A.col j) : B.rank=A.rank := by
  suffices hSpan : Submodule.span K (Set.range B.col)=Submodule.span K (Set.range A.col) by
    rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols,hSpan]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have h : (d j)⁻¹ • B.col j ∈ Submodule.span K (Set.range B.col) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
    rwa [he,smul_smul,inv_mul_cancel₀ (hne j),one_smul] at h

#print axioms rank_eq_of_nonzero_column_scale0203
end RectangularH3.X2
