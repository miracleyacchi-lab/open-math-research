import ThirdG7FullLiteralDonor2232
import ThirdG7LiteralPathRecursion2123
import ThirdG7OriginalZeroTail2232

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
universe wP
variable {K I J : Type*} {P : Type wP} [Field K] [Fintype I] [Fintype J]
  [Fintype P] [DecidableEq P] {s : ℕ}

/-- At one original donor, a finite family is chosen from the old
rational chart alone. Every physical continuation realizes a member
of that family while preserving its old form and old raw coefficients.
The normalized form stays on the originally selected rank pivot. -/
theorem g7_actual_next_raw_roster
    (C : G7RawPathChart K I J s) (row : P ↪ I) (col : P ↪ J)
    (hN : IsUnit (C.N.submatrix row col).det)
    (sel : Fin (s+1) → Prop) [DecidablePred sel] :
    ∃ (T : Type wP) (_ : Fintype T) (Leg : T → G7OriginalRawLeg C),
      ∀ (M : Matrix I J K) (X : Fin (s+1) → I → K) (Y : Fin (s+1) → J → K)
        (z : Fin C.m → K) (hz : eval z C.D ≠ 0),
        let f : Localization.Away C.D →ₐ[K] K := @g7PathEval K _ C.m C.D z hz
        C.N.map f = M →
        (∀ j : Fin s, f ∘ C.X j = X j.castSucc) →
        (∀ j : Fin s, f ∘ C.Y j = Y j.castSucc) →
        M.rank = Fintype.card P →
        (∀ i, dotProduct (X i) (M *ᵥ Y i) = 0) →
        (∀ i j, i < j → sel i →
          dotProduct (X i) (M *ᵥ Y j) = 0 ∧ dotProduct (X j) (M *ᵥ Y i) = 0) →
        ∃ t : T, G7OriginalLegRead C (Leg t) z hz (X (Fin.last s)) (Y (Fin.last s)) := by
  classical
  let j := Fin.last s
  let A := EarlierChosen sel j
  let Pivot := G7OriginalPivotCodes P A
  let Cfg (c : Pivot) := c.2.2
  let RTag (c : Pivot) := G7ResidualCodes {i // i ∉ Set.range (Cfg c).cc}
  let T := Σ c : Pivot, RTag c
  let hFT : Fintype T := Fintype.ofFinite T
  let L := g7PathPrefixLeft C.D C.N col sel C.zeroTailX j
  let R := g7PathPrefixRight C.D C.N row col sel C.zeroTailY j
  have uC : Fintype.card {i // i ∉ Set.range row} = Fintype.card I - Fintype.card P :=
    original_centre_free_slots row
  have vC : Fintype.card {i // i ∉ Set.range col} = Fintype.card J - Fintype.card P :=
    original_centre_free_slots col
  let ex := Fintype.equivFinOfCardEq uC
  let ey := Fintype.equivFinOfCardEq vC
  have hLoc (c : Pivot) := g7_fixed_original_code_residual C.D L R (Cfg c)
  choose F hF using hLoc
  have hRaw (t : T) :=
    g7_full_literal_donor_from_residues C.D C.N row col hN
      (L.submatrix id (Cfg t.1).c.v) (R.submatrix (Cfg t.1).c.s id)
      (Cfg t.1).c.u (Cfg t.1).c.t (F t.1 t.2) ex ey
  choose B hB using hRaw
  let Leg (t : T) : G7OriginalRawLeg C :=
    ⟨_,(B t).D,(B t).G,(B t).X,(B t).Y⟩
  refine ⟨T,hFT,Leg,?_⟩
  intro M X Y z hz
  dsimp only
  intro hM hX hY hr hd hs
  let f : Localization.Away C.D →ₐ[K] K := @g7PathEval K _ C.m C.D z hz
  obtain ⟨hPrev,hDiag,hStar⟩ :=
    g7_original_zero_tail_selectors C z hz M X Y hX hY sel hd hs
  have hr' : (C.N.map f).rank = Fintype.card P := hM.symm ▸ hr
  obtain ⟨c,_,_,hOld,hRight⟩ := g7_select_original_pivot_code C.D z hz C.N row col hN
    sel C.zeroTailX C.zeroTailY hr'
    (hM.symm ▸ hDiag) (hM.symm ▸ hStar) j
  let Q := Cfg c
  let U := (L.map f).submatrix id Q.c.v
  let V := (R.map f).submatrix Q.c.s id
  let x := X j
  let y := Y j
  let x₀ := donorFirstCoords (C.N.map f) col x
  let y₀ := donorSecondCoords (C.N.map f) row col y
  have hDet : (M.submatrix row col).det ≠ 0 := by
    rw [← hM]
    change (f.mapMatrix (C.N.submatrix row col)).det ≠ 0
    rw [← f.map_det]
    exact isUnit_iff_ne_zero.mp (hN.map f)
  obtain ⟨hL,hR⟩ := g7_original_prefix_frames_readback C.D z hz C.N row col hN
    sel C.zeroTailX C.zeroTailY j
  have hLx : L.map f = g7PrefixL M col sel X j := by
    rw [hL,hM]
    ext i a
    change donorFirstCoords M col (f ∘ C.zeroTailX a.val) i = donorFirstCoords M col (X a.val) i
    exact congrArg (fun v => donorFirstCoords M col v i) (hPrev a).1
  have hRy : R.map f = g7PrefixR M row col sel Y j := by
    rw [hR,hM]
    ext a i
    change donorSecondCoords M row col (f ∘ C.zeroTailY a.val) i =
      donorSecondCoords M row col (Y a.val) i
    exact congrArg (fun v => donorSecondCoords M row col v i) (hPrev a).2
  obtain ⟨hVU,hx,hy,hxy⟩ := g7_fixed_donor_annihilator_inputs M row col hr hDet
    sel X Y j Q hd hs
  have hVU' : V*U=0 := by
    change (R.map f).submatrix Q.c.s id * (L.map f).submatrix id Q.c.v = 0
    rw [hRy,hLx]
    exact hVU
  have hx' : V *ᵥ x₀ = 0 := by
    change (R.map f).submatrix Q.c.s id *ᵥ donorFirstCoords (C.N.map f) col (X j) = 0
    rw [hRy,hM]
    exact hx
  have hy' : Uᵀ *ᵥ y₀ = 0 := by
    change ((L.map f).submatrix id Q.c.v)ᵀ *ᵥ donorSecondCoords (C.N.map f) row col (Y j) = 0
    rw [hLx,hM]
    exact hy
  have hxy' : dotProduct x₀ y₀ = 0 := by
    change dotProduct (donorFirstCoords (C.N.map f) col (X j))
      (donorSecondCoords (C.N.map f) row col (Y j)) = 0
    rw [hM]
    exact hxy
  have hUV : Uᵀ*Vᵀ=0 := by rw [← Matrix.transpose_mul,hVU',Matrix.transpose_zero]
  have hp : (U.submatrix Q.c.u id).det ≠ 0 := by
    have h := hOld (0 : Fin 3)
    rw [g7_prefix_pivot_tape_eval] at h
    exact h
  have hq : (Vᵀ.submatrix Q.c.t id).det ≠ 0 := by
    have h := hOld (1 : Fin 3)
    rw [g7_prefix_pivot_tape_eval] at h
    change (((R.map f).submatrix Q.c.s Q.c.t)ᵀ).det ≠ 0
    rw [Matrix.det_transpose]
    exact h
  let x' := g7FirstActualResidue U V Q.c.u hp hVU' x₀ hx'
  let y' := g7FirstActualResidue Vᵀ Uᵀ Q.c.t hq hUV y₀ hy'
  have hxy'' : dotProduct x'.val y'.val = 0 :=
    (g7_centre_residue_pairing_readback U V Q.c.u Q.c.t hp hq hVU' hUV x₀ y₀ hx' hy').trans hxy'
  obtain ⟨b,hRead⟩ := hF c z hz hOld hRight x' y' hVU' hxy''
  exact ⟨⟨c,b⟩,hB ⟨c,b⟩ z hz x y hp hq hVU' hUV hx' hy' hRead⟩

#print axioms g7_actual_next_raw_roster
end RectangularH3.ThirdG9
