import Mathlib.LinearAlgebra.Matrix.Rank

namespace RectangularH3.ThirdG9
open Matrix
variable {K : Type*} [Field K] {I J : Type*} [Fintype I] [Fintype J]

/-- Choose rank-sized original columns spanning the original column space,
then rank-sized original rows on that restricted matrix. -/
theorem actual_rank_pivot_exists (M : Matrix I J K) :
    ∃ (r : Fin M.rank → I) (c : Fin M.rank → J),
      Function.Injective r ∧ Function.Injective c ∧ (M.submatrix r c).det ≠ 0 := by
  classical
  obtain ⟨C,c,hci,hcs,hcl⟩ := exists_linearIndependent' K M.col
  let _ : Fintype C := Fintype.ofInjective c hci
  let B : Matrix I C K := M.submatrix id c
  have hbc : B.rank = Fintype.card C := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact finrank_span_eq_card hcl
  have hb : B.rank = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
    exact congrArg (fun U : Submodule K (I → K) => Module.finrank K U) hcs
  obtain ⟨S,s,hsi,hss,hsl⟩ := exists_linearIndependent' K B.row
  let _ : Fintype S := Fintype.ofInjective s hsi
  have hs : Fintype.card S = M.rank := by
    rw [← finrank_span_eq_card hsl, hss, ← Matrix.rank_eq_finrank_span_row, hb]
  have hc : Fintype.card C = M.rank := hbc.symm.trans hb
  let er : Fin M.rank ≃ S := (Fintype.equivFinOfCardEq hs).symm
  let ec : Fin M.rank ≃ C := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨s ∘ er, c ∘ ec, hsi.comp er.injective, hci.comp ec.injective, ?_⟩
  have hl : LinearIndependent K (B.row ∘ s ∘ er) := hsl.comp er er.injective
  let e := LinearEquiv.funCongrLeft K K ec
  have hll := hl.map' e.toLinearMap e.ker
  have hrows : LinearIndependent K (M.submatrix (s ∘ er) (c ∘ ec)).row := hll
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero

#print axioms actual_rank_pivot_exists
end RectangularH3.ThirdG9
