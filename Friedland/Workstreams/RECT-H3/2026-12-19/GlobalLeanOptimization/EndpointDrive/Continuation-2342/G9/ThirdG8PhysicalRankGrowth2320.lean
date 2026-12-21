import ThirdG8CalibratedFullCover2320

namespace RectangularH3.ThirdG9
open Matrix
variable {K I J P : Type*} [Field K]
  [Fintype I] [Fintype J] [Fintype P] [DecidableEq P]

omit [Fintype I] in
/-- A selected old pivot that has the full old rank spans the actual
prior columns, not a new independent sample. -/
theorem g8_selected_old_span (A : Matrix I J K) (u : P → I) (v : P → J)
    (hdet : (A.submatrix u v).det ≠ 0) (hRank : A.rank = Fintype.card P) :
    LinearMap.range (A.submatrix id v).mulVecLin = LinearMap.range A.mulVecLin := by
  classical
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨v i,rfl⟩
  · change (A.submatrix id v).rank = A.rank
    rw [hRank]
    apply le_antisymm (A.submatrix id v).rank_le_card_width
    have hlo := (A.submatrix id v).rank_submatrix_le u id
    rw [show ((A.submatrix id v).submatrix u id) = A.submatrix u v by rfl,
      Matrix.rank_of_det_ne_zero hdet] at hlo
    exact hlo

omit [Fintype I] in
/-- Physical nonzero residual means the new donor really raises the
old selected span rank. It is not enough for the selected row count
to equal the old rank: the nonvanishing literal pivot is used. -/
theorem g8_old_residue_zero_iff_actual_span (A : Matrix I J K)
    (u : P → I) (v : P → J) (hdet : (A.submatrix u v).det ≠ 0)
    (hRank : A.rank = Fintype.card P) (x : I → K) :
    let U := A.submatrix id v
    (x - U *ᵥ actualCentreLiftCoords U u x) = 0 ↔
      x ∈ LinearMap.range A.mulVecLin := by
  dsimp only
  rw [← g8_selected_old_span A u v hdet hRank,actual_centre_representative_zero_iff]
  · rfl
  · exact hdet

/-- Zero tests carried by a counted leaf are exactly membership tests
in the two full old physical spans once the selected pivots are supplied. -/
theorem g8_occupied_stratum_is_original_growth {s : ℕ}
    (M : Matrix I J K) (row : P ↪ I) (col : P ↪ J)
    (X : Fin (s+1) → I → K) (Y : Fin (s+1) → J → K)
    (sel : Fin (s+1) → Prop) [DecidablePred sel]
    (t : G7StepBudgetCode P (EarlierChosen sel (Fin.last s)))
    (hTag : G7OriginalStepStratum M row col X Y sel t) :
    let j := Fin.last s
    let L := g7PrefixL M col sel X j
    let R := g7PrefixR M row col sel Y j
    let Q := t.1.2.2
    let x := donorFirstCoords M col (X j)
    let y := donorSecondCoords M row col (Y j)
    (L.submatrix Q.c.u Q.c.v).det ≠ 0 → (R.submatrix Q.c.s Q.c.t).det ≠ 0 →
    match t.2 with
    | .inl _ => x ∈ LinearMap.range L.mulVecLin ∧ y ∈ LinearMap.range Rᵀ.mulVecLin
    | .inr (.inl _) => x ∉ LinearMap.range L.mulVecLin ∧ y ∈ LinearMap.range Rᵀ.mulVecLin
    | .inr (.inr (.inl _)) => x ∈ LinearMap.range L.mulVecLin ∧ y ∉ LinearMap.range Rᵀ.mulVecLin
    | .inr (.inr (.inr _)) => x ∉ LinearMap.range L.mulVecLin ∧ y ∉ LinearMap.range Rᵀ.mulVecLin := by
  dsimp only at hTag ⊢
  intro hL hR
  obtain ⟨hp,hq,hPattern⟩ := hTag
  have hp' := hp.symm.trans (Fintype.card_fin _).symm
  have hq' := hq.symm.trans (Fintype.card_fin _).symm
  let j := Fin.last s
  let L := g7PrefixL M col sel X j
  let R := g7PrefixR M row col sel Y j
  let Q := t.1.2.2
  have hRt : (Rᵀ.submatrix Q.c.t Q.c.s).det ≠ 0 := by
    change ((R.submatrix Q.c.s Q.c.t)ᵀ).det ≠ 0
    rwa [Matrix.det_transpose]
  have hqT : (Rᵀ).rank = Fintype.card (Fin t.1.2.1.val) := by
    rw [Matrix.rank_transpose]
    exact hq'
  have hX := g8_old_residue_zero_iff_actual_span L Q.c.u Q.c.v hL hp'
    (donorFirstCoords M col (X j))
  have hY := g8_old_residue_zero_iff_actual_span Rᵀ Q.c.t Q.c.s hRt hqT
    (donorSecondCoords M row col (Y j))
  dsimp only at hX hY
  have hPattern' : G7ResidualMatches t.2
    (donorFirstCoords M col (X j) - L.submatrix id Q.c.v *ᵥ
      actualCentreLiftCoords (L.submatrix id Q.c.v) Q.c.u (donorFirstCoords M col (X j)))
    (donorSecondCoords M row col (Y j) - Rᵀ.submatrix id Q.c.s *ᵥ
      actualCentreLiftCoords (Rᵀ.submatrix id Q.c.s) Q.c.t (donorSecondCoords M row col (Y j))) :=
    hPattern
  rcases hh : t.2 with a | (b | (c | d))
  · rw [hh] at hPattern'
    exact ⟨hX.mp hPattern'.1,hY.mp hPattern'.2⟩
  · rw [hh] at hPattern'
    exact ⟨mt hX.mpr hPattern'.1,hY.mp hPattern'.2⟩
  · rw [hh] at hPattern'
    exact ⟨hX.mp hPattern'.1,mt hY.mpr hPattern'.2⟩
  · rw [hh] at hPattern'
    exact ⟨mt hX.mpr hPattern'.1,mt hY.mpr hPattern'.2⟩

#print axioms g8_selected_old_span
#print axioms g8_old_residue_zero_iff_actual_span
#print axioms g8_occupied_stratum_is_original_growth
end RectangularH3.ThirdG9
