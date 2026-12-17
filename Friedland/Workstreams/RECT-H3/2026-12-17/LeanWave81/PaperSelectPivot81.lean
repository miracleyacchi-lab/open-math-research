import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Every onto finite testing matrix admits a physical pivot column set. -/
namespace RectangularH3.Paper
open Matrix Module
universe u
variable {K P E : Type u} [Field K] [Fintype P] [Fintype E] [DecidableEq P]

theorem select_pivot81 (M : Matrix P E K)
    (hM : Function.Surjective M.mulVec) :
    ∃ e : P ↪ E, (M.submatrix id e).det ≠ 0 := by
  classical
  have hspan : Submodule.span K (Set.range M.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin]
    exact LinearMap.range_eq_top.mpr hM
  obtain ⟨J, t, ht, hsp, hl⟩ := exists_linearIndependent' K M.col
  let : Finite J := Finite.of_injective t ht
  let _ := Fintype.ofFinite J
  have hc := finrank_span_eq_card hl
  rw [hsp, hspan, finrank_top, Module.finrank_fintype_fun_eq_card] at hc
  let r : P ≃ J := Fintype.equivOfCardEq hc
  let e := r.toEmbedding.trans ⟨t,ht⟩
  refine ⟨e, ?_⟩
  have hi : LinearIndependent K (M.submatrix id e).col :=
    hl.comp r r.injective
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp hi))

#print axioms select_pivot81
end RectangularH3.Paper
