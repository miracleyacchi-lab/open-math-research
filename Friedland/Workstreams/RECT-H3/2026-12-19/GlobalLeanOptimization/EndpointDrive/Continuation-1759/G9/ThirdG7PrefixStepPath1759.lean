import ThirdG7EveryPrefix1703
import ThirdG7ActualPivotConsumers1732

namespace RectangularH3.ThirdG9
open Matrix
variable {K I J P T : Type*} [Field K] [Fintype I] [Fintype J] [Fintype P]
  [DecidableEq P] [Fintype T] [LinearOrder T]

abbrev g7PrefixL (M : Matrix I J K) (c : P → J) (sel : T → Prop)
    (U : T → I → K) (j : T) : Matrix P (EarlierChosen sel j) K :=
  fun i a => donorFirstCoords M c (U a.val) i

noncomputable abbrev g7PrefixR (M : Matrix I J K) (r : P → I) (c : P → J) (sel : T → Prop)
    (V : T → J → K) (j : T) : Matrix (EarlierChosen sel j) P K :=
  fun b i => donorSecondCoords M r c (V b.val) i

/-- All branches share one literal donor roster. In particular, the rank
inputs of this step are the ranks of the actual earlier selected labels,
not independently assigned states. -/
theorem g7_original_prefix_step
    (M : Matrix I J K) (r : P → I) (c : P → J) (hr : M.rank = Fintype.card P)
    (hp : (M.submatrix r c).det ≠ 0) (sel : T → Prop) [DecidablePred sel]
    (U : T → I → K) (V : T → J → K)
    (hd : ∀ j, dotProduct (U j) (M *ᵥ V j) = 0)
    (hc : ∀ i j, i < j → sel i →
      dotProduct (U i) (M *ᵥ V j) = 0 ∧ dotProduct (U j) (M *ᵥ V i) = 0)
    (j : T) :
    let L := g7PrefixL M c sel U j
    let R := g7PrefixR M r c sel V j
    let d := Fintype.card P - Fintype.card (Fin L.rank) - Fintype.card (Fin R.rank)
    let x := donorFirstCoords M c (U j)
    let y := donorSecondCoords M r c (V j)
    ∃ (u : Fin L.rank ↪ P) (v : Fin L.rank ↪ EarlierChosen sel j)
      (s : Fin R.rank ↪ EarlierChosen sel j) (t : Fin R.rank ↪ P),
      let U' := L.submatrix id v
      let V' := R.submatrix s id
      ∃ (hu : (U'.submatrix u id).det ≠ 0) (hv : ((V'ᵀ).submatrix t id).det ≠ 0)
        (hV : V' * U' = 0) (hU : U'ᵀ * V'ᵀ = 0)
        (hx : V' *ᵥ x = 0) (hy : U'ᵀ *ᵥ y = 0),
        let x' := g7FirstActualResidue U' V' u hu hV x hx
        let y' := g7FirstActualResidue V'ᵀ U'ᵀ t hv hU y hy
        ∃ (eL : (g7LiteralStacked V' u).ker ≃ₗ[K] (Fin d → K))
          (eR : (g7LiteralStacked U'ᵀ t).ker ≃ₗ[K] (Fin d → K))
          (branch : G7StepChart (Fin d)) (z : branch.Slots → K),
          g7StepPair (g7ActualRepresentativeEvaluation U' V' u t eL eR) branch z =
            (eL x',eR y') ∧
          (branch.leftRaised = true ↔ x' ≠ 0) ∧ (branch.rightRaised = true ↔ y' ≠ 0) := by
  classical
  dsimp only
  let L := g7PrefixL M c sel U j
  let R := g7PrefixR M r c sel V j
  let x := donorFirstCoords M c (U j)
  let y := donorSecondCoords M r c (V j)
  obtain ⟨u,v,s,t,_,_,_,hu,hv,_,_⟩ := g7_every_original_prefix_pivot M r c hr hp sel U V hd hc j
  let U' := L.submatrix id v
  let V' := R.submatrix s id
  have hhU : (U'.submatrix u id).det ≠ 0 := hu
  have hhV : (V'ᵀ.submatrix t id).det ≠ 0 := by
    change ((R.submatrix s t)ᵀ).det ≠ 0
    rwa [Matrix.det_transpose]
  have hV : V' * U' = 0 := by
    ext b a
    change dotProduct (donorSecondCoords M r c (V (s b).val))
      (donorFirstCoords M c (U (v a).val)) = 0
    rw [dotProduct_comm, ← donor_coords_literal_eval M r c hr hp]
    rcases lt_trichotomy (v a).val (s b).val with h | h | h
    · exact (hc _ _ h (v a).property.2).1
    · rw [h]; exact hd _
    · exact (hc _ _ h (s b).property.2).2
  have hU : U'ᵀ * V'ᵀ = 0 := by rw [← Matrix.transpose_mul,hV,Matrix.transpose_zero]
  have hx : V' *ᵥ x = 0 := by
    funext b
    change dotProduct (donorSecondCoords M r c (V (s b).val)) x = 0
    rw [dotProduct_comm]
    exact (donor_coords_literal_eval M r c hr hp _ _).symm.trans
      ((hc _ _ (s b).property.1 (s b).property.2).2)
  have hy : U'ᵀ *ᵥ y = 0 := by
    funext a
    change dotProduct (donorFirstCoords M c (U (v a).val)) y = 0
    exact (donor_coords_literal_eval M r c hr hp _ _).symm.trans
      ((hc _ _ (v a).property.1 (v a).property.2).1)
  have hxy : dotProduct x y = 0 :=
    (donor_coords_literal_eval M r c hr hp _ _).symm.trans (hd j)
  refine ⟨u,v,s,t,hhU,hhV,hV,hU,hx,hy,?_⟩
  have hstep := g7_original_centre_step_from_pivots U' V' u t hhU hhV hV x y hx hy hxy
  dsimp only at hstep
  exact hstep

#print axioms g7_original_prefix_step
end RectangularH3.ThirdG9
