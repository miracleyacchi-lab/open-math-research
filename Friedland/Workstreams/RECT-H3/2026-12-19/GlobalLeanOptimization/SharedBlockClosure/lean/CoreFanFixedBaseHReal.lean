import CoreFanCommonBaseAdapter

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Filter
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 280000 in
theorem actual_hReal_selected_base_from_matrix_jets_scratch {a b c p s k d r E g w L : ℕ}
    {J : Type*} {D : Type} [AddCommGroup D] [Module ℂ D]
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (ha : IsUnit A₁.det) (hb : IsUnit A₂.det)
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (aux : HigherGramExtra565 J c r → ℂ)
    (z : D → ℂ → HigherPinnedAmbient571 p s k d r E → ℂ)
    (z₀ : HigherPinnedAmbient571 p s k d r E → ℂ) (h₀ : ∀ v, z v 0=z₀)
    (word : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (F : FanPrivate344 (Fin k) (Fin E) (Fin (d+1)))
    (P : Fin k → Matrix (Fin (d+1)) (Fin E) ℂ)
    (Z₀ : Matrix (Fin E) (Fin w) ℂ) (B₀ : Fin k → Matrix (Fin w) (Fin g) ℂ)
    (π : Matrix (Fin L) (Fin E) ℂ) :
    let Y (v : D) (t : ℂ) := higherGramExtension565 e₁ e₂ aux (pinnedFrameAction584 A₁ A₂ (z v t))
    let M (v : D) (t : ℂ) := pinnedHigherQuotient583 e₁ e₂ e (z v t)
    let E₀ := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
      (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
    let N (v : D) (t : ℂ) := (M v t).comp E₀.symm.toLinearMap
    let V (v : D) := pinnedPrivateCurve624 mark e (z v)
    let S (v : D) := pinnedScalarCurve624 mark e (z v)
    let V₀ := pinnedPrivateCurve624 mark e (fun _ => z₀) 0
    let F₀ := higherPrivateNormalize579 V₀ P
    ∀ R : D →ₗ[ℂ] (((ReserveNonmark192 mark s × Fin E) → ℂ) ×
      range (fanPrivateProject344 F₀ P)),
    (∀ v, ∀ᶠ t in 𝓝 (0:ℂ), ∀ i, IsUnit (P i*V v t i).det) →
    (∀ v i, HasDerivAt (fun t => S v t i) ((R v).1 i) 0) →
    (∀ v i o j, HasDerivAt (fun t => (higherPhysicalGraph431 F (V v t) P).val i o j)
      ((R v).2.val i o j) 0) →
    (∀ v, ∀ᶠ t in 𝓝 (0:ℂ), HigherPinned571 mark sel (z v t)) →
    (∀ v, ∃ (dF : Matrix (Fin E) (Fin w) ℂ)
        (H : Fin k → ℂ → Matrix (Fin E) (Fin g) ℂ)
        (dH : Fin k → Matrix (Fin E) (Fin g) ℂ),
      (∀ i, H i 0=Z₀*B₀ i) ∧
      (∀ i q j, HasDerivAt (fun t => H i t q j) (dH i q j) 0) ∧
      (∀ᶠ t in 𝓝 (0:ℂ), ∀ i j, (dotProductEquiv ℂ (Fin a × Fin b)).symm
        ((N v t).dualMap (dotProductEquiv ℂ (Fin E) ((H i t).col j)))∈
          actualCoefficient460 Sum.inl word (Y v t) {sel i}) ∧
      ∀ i, π*dH i=(π*dF)*B₀ i) →
    ∀ v : D × PhysicalPrivateGen388 k (d+1),
      ∃ (A : Matrix (Fin E) (Fin w) ℂ) (H : Fin k → Matrix (Fin E) (Fin g) ℂ),
        (∀ i, π*H i=(π*A)*B₀ i) ∧
        ∀ (cell : PhysicalMixedCell387 mark s (d+1)) j,
          physicalMixedRestoreDerivative388 mark F₀ P R v cell ⬝ᵥ (Z₀*B₀ (higherCellOwner574 cell)).col j +
          pinnedHigherArcCells583 mark e z₀ (fun i => (P i*V₀ i)⁻¹) cell ⬝ᵥ (H (higherCellOwner574 cell)).col j=0 := by
  classical
  dsimp only
  intro R hPriv hS hGraph hPin hJets v
  obtain ⟨dF,H,dH,hH₀,hDH,hOwn,hRel⟩ := hJets v.1
  refine ⟨dF,dH,hRel,?_⟩
  exact actual_624_common_base_cancellation_scratch e₁ e₂ e A₁ A₂ ha hb mark sel
    (fun _ => aux) (z v.1) z₀ (h₀ v.1) word F P v.1 v.2 H dH Z₀ B₀ hH₀ hDH
    R (hPriv v.1) (hS v.1) (hGraph v.1) ((hPin v.1).and hOwn)

#print axioms actual_hReal_selected_base_from_matrix_jets_scratch
end
end RectangularH3.FortyEight.SmallWide
