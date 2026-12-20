import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Logic.Equiv.Set

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

/-- Extract the labelled coordinate pivot required by the original
normal and moving support restriction. No arbitrary basis change on
the actual rows and columns is retained in the output. -/
theorem actual_matrix_rank_coordinate_pivot {K : Type} [Field K] {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J K) (w : ℕ) (hw : A.rank = w) :
    ∃ (I' J' : Type) (_ : Fintype J') (er : Fin w ⊕ I' ≃ I) (ec : Fin w ⊕ J' ≃ J),
      (A.submatrix (fun i => er (.inl i)) (fun j => ec (.inl j))).det ≠ 0 := by
  classical
  have hd (M : Matrix (Fin w) (Fin w) K) (hM : M.rank = w) : M.det ≠ 0 := by
    have hs : Function.Surjective M.toLin' := by
      apply LinearMap.range_eq_top.mp
      apply Submodule.eq_top_of_finrank_eq
      have hm : finrank K (LinearMap.range M.toLin') = w := hM
      exact hm.trans (by simp)
    obtain ⟨V,hV⟩ := M.toLin'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
    have hI : M * V.toMatrix' = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_one]
      exact hV
    intro hz
    have hdt := congrArg Matrix.det hI
    rw [Matrix.det_mul,hz,zero_mul,Matrix.det_one] at hdt
    exact zero_ne_one hdt
  have hc {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J K) (hM : M.rank = w) :
      ∃ j : Fin w ↪ J, (M.submatrix _root_.id j).rank = w := by
    have hp : finrank K (Submodule.span K (Set.range M.col)) = w :=
      M.rank_eq_finrank_span_cols.symm.trans hM
    have hh : ∃ v : Fin w → I → K, (∀ i, v i ∈ Set.range M.col) ∧
        Submodule.span K (Set.range v) = Submodule.span K (Set.range M.col) ∧ LinearIndependent K v := by
      rw [← hp]
      exact Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.col)
    obtain ⟨v,hv,hsp,hli⟩ := hh
    choose j hj using hv
    have hj' : Function.Injective j := by
      intro s t h
      apply hli.injective
      rw [← hj s,← hj t,h]
    let e : Fin w ↪ J := ⟨j,hj'⟩
    have hcols : (M.submatrix _root_.id e).col = v := by
      funext k i
      exact congrFun (hj k) i
    exact ⟨e,by rw [Matrix.rank_eq_finrank_span_cols,hcols,hsp,hp]⟩
  obtain ⟨j,hj⟩ := hc A hw
  let A' := A.submatrix _root_.id j
  have hr : A'ᵀ.rank = w := A'.rank_transpose.trans hj
  obtain ⟨i,hi⟩ := hc A'ᵀ hr
  have hSq : A'ᵀ.submatrix _root_.id i = (A.submatrix i j)ᵀ := by
    ext u v
    rfl
  rw [hSq,Matrix.rank_transpose] at hi
  let es := Equiv.ofInjective i i.injective
  let et := Equiv.ofInjective j j.injective
  let er := (Equiv.sumCongr es (Equiv.refl (↥((Set.range i)ᶜ)))).trans (Equiv.Set.sumCompl _)
  let ec := (Equiv.sumCongr et (Equiv.refl (↥((Set.range j)ᶜ)))).trans (Equiv.Set.sumCompl _)
  refine ⟨_,_,inferInstance,er,ec,?_⟩
  exact hd _ hi

#print axioms actual_matrix_rank_coordinate_pivot
end RectangularH3.SharedSpine.Literal
