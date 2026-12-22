import X2EtaSelectExactPivot1057

namespace RectangularH3.X2
open scoped Matrix
open MvPolynomial

/-- Retain the selected original rows of the same literal affine η system,
and choose one nonzero η where their determinant is still nonzero. -/
theorem near_eta_restore_literal1057 {K : Type*} [Field K] [Infinite K]
    {q k v w : ℕ} (len : Fin (q+1) → ℕ)
    (D : NearState0945 K k v w →ₗ[K] NearState0945 K k v w)
    (N C₀ C₁ : NearState0945 K k v w →ₗ[K] (Fin v → K)) :
    let R := nearEtaMatrix1057 len D N C₀ C₁
    ∀ pick : NearEtaVar1057 q k v w ↪ NearEtaRow1057 q v len,
      eval 0 (R.submatrix id pick).det ≠ 0 →
      ∃ η : K, η ≠ 0 ∧ Function.Injective (nearEtaPhysicalRows1057 len D N (C₀+η • C₁)) := by
  classical
  intro R pick h
  let d := (R.submatrix id pick).det
  have hd : d ≠ 0 := by
    intro hz
    exact h (by change eval 0 d = 0; simp [hz])
  have hp : X (0 : Fin 3) * d ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero (0 : Fin 3)) hd
  have ef : ∃ t : Fin 3 → K, eval t (X (0 : Fin 3) * d) ≠ 0 := by
    by_contra! hh
    exact hp (MvPolynomial.funext (fun t => by simpa using hh t))
  obtain ⟨t,ht⟩ := ef
  have ht' : t 0 * eval t d ≠ 0 := by simpa using ht
  have hdet : ((R.map (eval t)).submatrix id pick).transpose.det ≠ 0 := by
    have he : (R.submatrix id pick).map (eval t) = (R.map (eval t)).submatrix id pick := by
      ext i j
      rfl
    rw [Matrix.det_transpose, ← he]
    have hh : eval t (R.submatrix id pick).det ≠ 0 := right_ne_zero_of_mul ht'
    rw [(eval t).map_det (R.submatrix id pick)] at hh
    exact hh
  refine ⟨t 0,left_ne_zero_of_mul ht',?_⟩
  have H : Function.Injective (nearEtaCoordObs1057 len D N (C₀+t 0 • C₁)) := by
    intro x y hxy
    apply Matrix.mulVec_injective_of_det_ne_zero hdet
    funext i
    have hr (z : NearEtaVar1057 q k v w → K) :
        ((R.map (eval t)).submatrix id pick).transpose.mulVec z i =
          ((R.map (eval t)).transpose.mulVec z) (pick i) := rfl
    rw [hr,hr,near_eta_matrix_same_obs1057,near_eta_matrix_same_obs1057,hxy]
  intro U V hUV
  let x := fun p : NearEtaVar1057 q k v w => (nearBankCoords1057 (k+1) v w).symm (U p.1) p.2
  let y := fun p : NearEtaVar1057 q k v w => (nearBankCoords1057 (k+1) v w).symm (V p.1) p.2
  have hx : (fun j => nearBankCoords1057 (k+1) v w (fun h => x (j,h))) = U := by
    funext j
    exact (nearBankCoords1057 (k+1) v w).apply_symm_apply (U j)
  have hy : (fun j => nearBankCoords1057 (k+1) v w (fun h => y (j,h))) = V := by
    funext j
    exact (nearBankCoords1057 (k+1) v w).apply_symm_apply (V j)
  have hxy : x = y := H (by
    funext r
    change nearEtaPhysicalRows1057 len D N (C₀+t 0 • C₁)
        (fun j => nearBankCoords1057 (k+1) v w (fun h => x (j,h))) r.1 r.2 =
      nearEtaPhysicalRows1057 len D N (C₀+t 0 • C₁)
        (fun j => nearBankCoords1057 (k+1) v w (fun h => y (j,h))) r.1 r.2
    rw [hx,hy,hUV])
  rw [← hx,← hy,hxy]

#print axioms near_eta_restore_literal1057
end RectangularH3.X2
