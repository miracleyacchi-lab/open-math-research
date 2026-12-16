import FortyEightBlockRank
import FortyEightMinorChart

/-! Extraction of an invertible row block in an arbitrary rectangular
matrix of given column rank, without the general rank module. -/
namespace RectangularH3.FortyEight
open Matrix Module
variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype I] [Fintype J] {d : ℕ}

theorem get_independent (v : I → V)
    (h : d ≤ finrank K (Submodule.span K (Set.range v))) :
    ∃ t : Fin d ↪ I, LinearIndependent K (v ∘ t) := by
  obtain ⟨κ,f,hi,he,hl⟩ := exists_linearIndependent' K v
  let _ := Fintype.ofInjective f hi
  rw [← he, finrank_span_eq_card hl] at h
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le (α := Fin d) (β := κ)
    (by simpa using h)
  exact ⟨u.trans ⟨f,hi⟩,hl.comp u u.injective⟩

theorem nonzero_row_minor (A : Matrix I (Fin d) K) (h : LinearIndependent K A.col) :
    ∃ t : Fin d ↪ I, (A.submatrix t id).det ≠ 0 := by
  have hr := coordinate_rank_le A
  rw [finrank_span_eq_card h,Fintype.card_fin] at hr
  obtain ⟨t,ht⟩ := get_independent A.row hr
  refine ⟨t,isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp ?_))⟩
  exact ht

theorem minor_rank_iff (A : Matrix I J K) :
    d ≤ finrank K (Submodule.span K (Set.range A.col)) ↔
      ∃ (t : Fin d ↪ I) (s : Fin d ↪ J), (A.submatrix t s).det ≠ 0 := by
  constructor
  · intro hr
    obtain ⟨s,hs⟩ := get_independent A.col hr
    obtain ⟨t,ht⟩ := nonzero_row_minor (A.submatrix id s) hs
    exact ⟨t,s,ht⟩
  · rintro ⟨t,s,ht⟩
    let p : (I → K) →ₗ[K] (Fin d → K) := LinearMap.pi fun i => LinearMap.proj (t i)
    have hi : LinearIndependent K (A.col ∘ s) :=
      LinearIndependent.of_comp p (Matrix.linearIndependent_cols_of_det_ne_zero ht)
    have hle : Submodule.span K (Set.range (A.col ∘ s)) ≤
        Submodule.span K (Set.range A.col) :=
      Submodule.span_mono (Set.range_comp_subset_range _ _)
    have hr := Submodule.finrank_mono hle
    rwa [finrank_span_eq_card hi,Fintype.card_fin] at hr

#print axioms get_independent
#print axioms nonzero_row_minor
#print axioms minor_rank_iff
end RectangularH3.FortyEight
