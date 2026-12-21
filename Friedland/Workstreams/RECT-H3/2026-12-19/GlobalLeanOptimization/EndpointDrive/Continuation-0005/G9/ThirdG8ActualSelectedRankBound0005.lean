import ThirdG8ActualPrefixSpan2342

namespace RectangularH3.ThirdG9
open Matrix Module
variable {K I J P B : Type*} [Field K] [Fintype I] [Fintype J] [Fintype P] [DecidableEq P] {s : ℕ}

/-- A selected actual donor cannot add two independent axes to a
one-dimensional residual pairing. Use the full actual old-plus-current
span and its original orthogonality, not the existence of syntactic
branch codes. -/
theorem g8_selected_actual_rank_cap0005 (M : Matrix I J K) (row : P ↪ I) (col : P ↪ J)
    (hr : M.rank = Fintype.card P) (hP : (M.submatrix row col).det ≠ 0)
    (part : ℕ → B) (sel : ℕ → Prop) (X : Fin s → I → K) (Y : Fin s → J → K)
    (hD : G7OriginalDiagonal M X Y) (hS : G7OriginalBlockStar M part sel X Y)
    (i : Fin s) (hi : sel i.val) :
    let u := fun j => donorFirstCoords M col (X j)
    let v := fun j => donorSecondCoords M row col (Y j)
    g8ActualPrefixRank2342 part sel u v i + g8ActualGain2342 part sel u v i ≤ Fintype.card P := by
  classical
  dsimp only
  let u := fun j => donorFirstCoords M col (X j)
  let v := fun j => donorSecondCoords M row col (Y j)
  let keep : Fin s → Prop := g8BlockMask2342 part sel (part i.val)
  let A := G7BeforeCut keep (i.val+1)
  let L : Matrix P A K := Matrix.of (fun k j => u j.val k)
  let R : Matrix A P K := Matrix.of (fun j k => v j.val k)
  have hRL : R*L=0 := by
    ext j k
    change dotProduct (v j.val) (u k.val) = 0
    rw [dotProduct_comm,← donor_coords_literal_eval M row col hr hP]
    rcases lt_trichotomy k.val j.val with hh | hh | hh
    · exact (hS _ _ hh k.property.2.1 (k.property.2.2.trans j.property.2.2.symm)).1
    · rw [hh]; exact hD _
    · exact (hS _ _ hh j.property.2.1 (j.property.2.2.trans k.property.2.2.symm)).2
  obtain ⟨_,_,_,_,_,_,_,_,_,cc,_,_,_⟩ := g7_original_centre_step_input L R hRL
  have hCap : L.rank+R.rank ≤ Fintype.card P := by
    simpa using Fintype.card_le_of_injective cc cc.injective
  have hL : LinearMap.range L.mulVecLin = g7OriginalCentreSpan (K := K) keep u (i.val+1) := by
    rw [Matrix.range_mulVecLin,g7OriginalCentreSpan]
    rfl
  have hR : LinearMap.range Rᵀ.mulVecLin = g7OriginalCentreSpan (K := K) keep v (i.val+1) := by
    rw [Matrix.range_mulVecLin,g7OriginalCentreSpan]
    rfl
  have hLi := g7_actual_prefix_span_step (K := K) keep u i
  have hRi := g7_actual_prefix_span_step (K := K) keep v i
  have hKeep : keep i := ⟨hi,rfl⟩
  simp only [hKeep,exists_true_left] at hLi hRi
  rw [← Matrix.rank_transpose R] at hCap
  change Module.finrank K ↥(LinearMap.range L.mulVecLin) +
    Module.finrank K ↥(LinearMap.range Rᵀ.mulVecLin) ≤ Fintype.card P at hCap
  rw [hL,hR] at hCap
  change Module.finrank K ↥(g7OriginalCentreSpan keep u (i.val+1)) =
    Module.finrank K ↥(g7OriginalCentreSpan keep u i.val) +
      (if u i ∉ g7OriginalCentreSpan keep u i.val then 1 else 0) at hLi
  change Module.finrank K ↥(g7OriginalCentreSpan keep v (i.val+1)) =
    Module.finrank K ↥(g7OriginalCentreSpan keep v i.val) +
      (if v i ∉ g7OriginalCentreSpan keep v i.val then 1 else 0) at hRi
  rw [hLi,hRi] at hCap
  change (Module.finrank K ↥(g7OriginalCentreSpan keep u i.val) +
      Module.finrank K ↥(g7OriginalCentreSpan keep v i.val)) +
      ((if u i ∈ g7OriginalCentreSpan keep u i.val then 0 else 1) +
       (if v i ∈ g7OriginalCentreSpan keep v i.val then 0 else 1)) ≤ _
  split_ifs at * <;> omega

#print axioms g8_selected_actual_rank_cap0005
end RectangularH3.ThirdG9
