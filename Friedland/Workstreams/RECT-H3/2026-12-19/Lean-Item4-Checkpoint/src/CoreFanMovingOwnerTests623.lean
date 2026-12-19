import CoreFanTransportedBaseTests611

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
noncomputable section

/-- A physical covector pulled back from the actual transformed owner
still satisfies the normalized physical pair equation. This identity
holds pointwise, with no dependence on the choice of the inner frame. -/
theorem moving_owner_pullback623 {a b c p s k d r E : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (ha : IsUnit A₁.det) (hb : IsUnit A₂.det)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (t : HigherGramExtra565 J c r → ℂ) (z : HigherPinnedAmbient571 p s k d r E → ℂ)
    (word : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (i : Fin r) (l : Module.Dual ℂ (Fin E → ℂ)) :
    let x := higherGramExtension565 e₁ e₂ t z
    let y := higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 A₁ A₂ z)
    let M := pinnedHigherQuotient583 e₁ e₂ e z
    let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
      (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
    let N := M.comp G.symm.toLinearMap
    (dotProductEquiv ℂ (Fin a × Fin b)).symm (N.dualMap l)∈actualCoefficient460 Sum.inl word y {i} →
      M.dualMap l∈(range (literalPairMatrix362 (literalMarkOf294 (x ∘ Sum.inl)) i).mulVecLin).dualAnnihilator := by
  dsimp only
  intro hl
  let y := higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 A₁ A₂ z)
  let M := pinnedHigherQuotient583 e₁ e₂ e z
  let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
    (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
  let N := M.comp G.symm.toLinearMap
  have h := singleton_actual_pair_ann611 Sum.inl word y i
    ((dotProductEquiv ℂ (Fin a × Fin b)).symm (N.dualMap l)) hl
  rw [LinearEquiv.apply_symm_apply] at h
  have hp := pinned_frame_pullback_pair585 e₁ e₂ A₁ A₂ t z i (N.dualMap l) h
  have hG : pairFrameAction585 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)=G.toLinearMap := rfl
  rw [hG] at hp
  have he : (N.dualMap l).comp G.toLinearMap=M.dualMap l := by
    apply LinearMap.ext
    intro v
    change l (M (G.symm (G v)))=l (M v)
    rw [G.symm_apply_apply]
  rwa [he] at hp

#print axioms moving_owner_pullback623
end
end RectangularH3.FortyEight.SmallWide
