import ThirdG7ActualLinearChart1732
import ThirdG7LiteralStep1732
import ThirdG7PhysicalCentreResidue1732

namespace RectangularH3.ThirdG9
open Matrix Module
variable {K I P Q : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

omit [DecidableEq I] in
private theorem g7_row_pivot_onto (V : Matrix Q I K) (q : Q → I)
    (h : (Vᵀ.submatrix q id).det ≠ 0) : Function.Surjective V.mulVecLin := by
  have hd : (V.submatrix id q).det ≠ 0 := by
    have he : (V.submatrix id q)ᵀ = Vᵀ.submatrix q id := rfl
    rw [← he, Matrix.det_transpose] at h
    exact h
  have hr : V.rank = Fintype.card Q := by
    apply le_antisymm V.rank_le_card_height
    rw [← Matrix.rank_of_det_ne_zero hd]
    exact V.rank_submatrix_le id q
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rwa [← Matrix.rank,Module.finrank_pi]

/-- Compose both actual pivot charts with one exact residual-diagonal step.
No paired chart or dimension matching is an extra hypothesis. -/
theorem g7_original_centre_step_from_pivots
    (U : Matrix I P K) (V : Matrix Q I K) (p : P → I) (q : Q → I)
    (hp : (U.submatrix p id).det ≠ 0) (hq : (Vᵀ.submatrix q id).det ≠ 0)
    (hVU : V * U = 0)
    (x y : I → K) (hx : V *ᵥ x = 0) (hy : Uᵀ *ᵥ y = 0)
    (hxy : dotProduct x y = 0) :
    let d := Fintype.card I - Fintype.card P - Fintype.card Q
    let x' := g7FirstActualResidue U V p hp hVU x hx
    let y' := g7FirstActualResidue Vᵀ Uᵀ q hq (by rw [← Matrix.transpose_mul,hVU,Matrix.transpose_zero]) y hy
    ∃ (eL : (g7LiteralStacked V p).ker ≃ₗ[K] (Fin d → K))
      (eR : (g7LiteralStacked Uᵀ q).ker ≃ₗ[K] (Fin d → K))
      (c : G7StepChart (Fin d)) (z : c.Slots → K),
      g7StepPair (g7ActualRepresentativeEvaluation U V p q eL eR) c z =
        (eL x',eR y') ∧
      (c.leftRaised = true ↔ x' ≠ 0) ∧ (c.rightRaised = true ↔ y' ≠ 0) := by
  classical
  dsimp only
  let d := Fintype.card I - Fintype.card P - Fintype.card Q
  have hUV : Uᵀ * Vᵀ = 0 := by rw [← Matrix.transpose_mul,hVU,Matrix.transpose_zero]
  have hU : Function.Surjective (Uᵀ).mulVecLin :=
    g7_row_pivot_onto Uᵀ p (by simpa only [Matrix.transpose_transpose] using hp)
  have hV := g7_row_pivot_onto V q hq
  obtain ⟨rL,cL,_,hL,_⟩ := g7_actual_stacked_pivot V U p hp hVU hV
  obtain ⟨rR,cR,_,hR,_⟩ := g7_actual_stacked_pivot Uᵀ Vᵀ q hq hUV hU
  have hRankL : (g7StackRows V p).rank = Fintype.card (Fin (Fintype.card P + Fintype.card Q)) := by
    have hs : Function.Surjective (g7StackRows V p).mulVecLin := g7_stack_rows_onto V U p hp hVU hV
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hs,finrank_top, Module.finrank_pi,
      Fintype.card_sum, Fintype.card_fin]
  have hRankR : (g7StackRows Uᵀ q).rank = Fintype.card (Fin (Fintype.card Q + Fintype.card P)) := by
    have hs : Function.Surjective (g7StackRows Uᵀ q).mulVecLin :=
      g7_stack_rows_onto Uᵀ Vᵀ q hq hUV hU
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hs,finrank_top, Module.finrank_pi,
      Fintype.card_sum, Fintype.card_fin]
  let L := g7ActualStackedLinearChart V p rL cL hRankL hL
  let R := g7ActualStackedLinearChart Uᵀ q rR cR hRankR hR
  have hCardL : Fintype.card {j // j ∉ Set.range cL} = Fintype.card (Fin d) := by
    rw [original_centre_free_slots, Fintype.card_fin, Fintype.card_fin]
    dsimp [d]
    omega
  have hCardR : Fintype.card {j // j ∉ Set.range cR} = Fintype.card (Fin d) := by
    rw [original_centre_free_slots, Fintype.card_fin, Fintype.card_fin]
    dsimp [d]
    omega
  let eL := L.trans (LinearEquiv.piCongrLeft K (fun _ => K) (Fintype.equivOfCardEq hCardL))
  let eR := R.trans (LinearEquiv.piCongrLeft K (fun _ => K) (Fintype.equivOfCardEq hCardR))
  have ht := (g7_centre_residue_pairing_readback U V p q hp hq hVU hUV x y hx hy).trans hxy
  obtain ⟨c,z,hz,hl,hr⟩ := g7_original_representative_step U V p q hp hq hVU eL eR _ _ ht
  exact ⟨eL,eR,c,z,hz,hl,hr⟩

#print axioms g7_original_centre_step_from_pivots
end RectangularH3.ThirdG9
