import PaperSelectPivot81
import Mathlib.LinearAlgebra.Matrix.Rank
namespace RectangularH3.Paper
open Matrix Module
open scoped Matrix
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

theorem physical_rank_minor85 (M : Matrix I J K) :
    ∃ (r : Fin M.rank ↪ I) (c : Fin M.rank ↪ J), (M.submatrix r c).det ≠ 0 := by
  classical
  obtain ⟨L,t,ht,hsp,hi⟩ := exists_linearIndependent' K M.col
  let : Finite L := Finite.of_injective t ht
  let : Fintype L := Fintype.ofFinite L
  have hc : M.rank = Fintype.card L := by
    rw [Matrix.rank_eq_finrank_span_cols,← hsp]
    exact finrank_span_eq_card hi
  let e : Fin M.rank ≃ L := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hc)
  let c : Fin M.rank ↪ J := e.toEmbedding.trans ⟨t,ht⟩
  let N : Matrix I (Fin M.rank) K := M.submatrix id c
  have hN : LinearIndependent K N.col := hi.comp e e.injective
  have hNr : N.rank=M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols,finrank_span_eq_card hN,Fintype.card_fin]
  have hs : Function.Surjective Nᵀ.mulVec := by
    change Function.Surjective Nᵀ.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    change Nᵀ.rank = _
    rw [Matrix.rank_transpose,hNr,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  obtain ⟨r,hr⟩ := select_pivot81 Nᵀ hs
  refine ⟨r,c,?_⟩
  have hT : Nᵀ.submatrix id r = (M.submatrix r c)ᵀ := rfl
  rwa [hT,Matrix.det_transpose] at hr

#print axioms physical_rank_minor85
end RectangularH3.Paper
