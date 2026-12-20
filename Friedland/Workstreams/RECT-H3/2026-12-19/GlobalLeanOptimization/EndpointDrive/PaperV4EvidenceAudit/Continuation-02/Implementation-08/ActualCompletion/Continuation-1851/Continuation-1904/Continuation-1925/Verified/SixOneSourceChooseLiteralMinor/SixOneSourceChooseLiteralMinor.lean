import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Complex.Basic
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module

private theorem source_independent_columns {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) {n : ℕ} (hn : n ≤ M.rank) :
    ∃ c : Fin n ↪ J, LinearIndependent ℂ (M.col ∘ c) := by
  classical
  let S := Set.range M.col
  obtain ⟨f,hf,_,hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  choose c hc using hf
  have hle : n ≤ finrank ℂ (Submodule.span ℂ S) := by
    rw [← M.rank_eq_finrank_span_cols]
    exact hn
  let e := Fin.castLEEmb hle
  let g := c ∘ e
  have hg (i : Fin n) : M.col (g i) = f (e i) := hc (e i)
  have hli' : LinearIndependent ℂ (M.col ∘ g) := by
    have h : M.col ∘ g = f ∘ e := funext hg
    rw [h]
    exact hli.comp _ e.injective
  exact ⟨⟨g, fun a b h => hli'.injective (congrArg M.col h)⟩,hli'⟩

theorem sourceOnly_choose_literal_minor {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (n : ℕ) (hn : n ≤ M.rank) :
    ∃ (r : Fin n ↪ I) (c : Fin n ↪ J), (M.submatrix r c).det ≠ 0 := by
  classical
  obtain ⟨c,hc⟩ := source_independent_columns M hn
  let B := M.submatrix id c
  have hB : LinearIndependent ℂ B.col := hc
  have hbi : Function.Injective B.mulVec := Matrix.mulVec_injective_iff.mpr hB
  have hrank : B.rank = n := by
    rw [Matrix.rank,LinearMap.finrank_range_of_inj hbi,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  obtain ⟨r,hr⟩ := source_independent_columns B.transpose (by rw [Matrix.rank_transpose,hrank])
  have hh : LinearIndependent ℂ (M.submatrix r c).transpose.col := hr
  have hu := Matrix.linearIndependent_cols_iff_isUnit.mp hh
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [Matrix.det_transpose] at hd
  exact ⟨r,c,hd.ne_zero⟩

end RectangularH3.FirstAxes.SixOne
