import CoreFanActualRealCancellation624

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Filter
open scoped Topology Matrix
noncomputable section

theorem physical_restore_frame_transport_scratch {k p s n : ℕ} {D O : Type}
    [AddCommGroup D] [Module ℂ D] [Fintype O] [DecidableEq O]
    (mark : Fin k ↪ Fin p)
    (F F' : FanPrivate344 (Fin k) O (Fin n)) (P : Fin k → Matrix (Fin n) O ℂ)
    (hF : F=F')
    (J : D →ₗ[ℂ] (((ReserveNonmark192 mark s × O)→ℂ) × range (fanPrivateProject344 F P))) :
    let e := LinearEquiv.ofEq (range (fanPrivateProject344 F P)) (range (fanPrivateProject344 F' P))
      (congrArg (fun A => range (fanPrivateProject344 A P)) hF)
    let J' := ((LinearEquiv.refl ℂ ((ReserveNonmark192 mark s × O)→ℂ)).prodCongr e).toLinearMap.comp J
    (∀ v, (J' v).2.val=(J v).2.val) ∧
    physicalMixedRestoreDerivative388 mark F' P J' = physicalMixedRestoreDerivative388 mark F P J := by
  subst F'
  exact ⟨fun _ => rfl,rfl⟩

set_option maxHeartbeats 650000 in
theorem actual_624_common_base_cancellation_scratch {a b c p s k d r E g w : ℕ} {J : Type*} {D : Type}
    [AddCommGroup D] [Module ℂ D]
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (ha : IsUnit A₁.det) (hb : IsUnit A₂.det)
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (T : ℂ → HigherGramExtra565 J c r → ℂ) (z : ℂ → HigherPinnedAmbient571 p s k d r E → ℂ)
    (z₀ : HigherPinnedAmbient571 p s k d r E → ℂ) (h₀ : z 0=z₀)
    (word : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (F : FanPrivate344 (Fin k) (Fin E) (Fin (d+1)))
    (P : Fin k → Matrix (Fin (d+1)) (Fin E) ℂ)
    (v : D) (G : PhysicalPrivateGen388 k (d+1))
    (H : Fin k → ℂ → Matrix (Fin E) (Fin g) ℂ)
    (dH : Fin k → Matrix (Fin E) (Fin g) ℂ)
    (Z₀ : Matrix (Fin E) (Fin w) ℂ) (B₀ : Fin k → Matrix (Fin w) (Fin g) ℂ)
    (hH₀ : ∀ i, H i 0=Z₀*B₀ i)
    (hH : ∀ i q j, HasDerivAt (fun t => H i t q j) (dH i q j) 0) :
    let Y (t : ℂ) := higherGramExtension565 e₁ e₂ (T t) (pinnedFrameAction584 A₁ A₂ (z t))
    let M (t : ℂ) := pinnedHigherQuotient583 e₁ e₂ e (z t)
    let E₀ := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
      (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
    let N (t : ℂ) := (M t).comp E₀.symm.toLinearMap
    let V := pinnedPrivateCurve624 mark e z
    let S := pinnedScalarCurve624 mark e z
    let V₀ := pinnedPrivateCurve624 mark e (fun _ => z₀) 0
    let F₀ := higherPrivateNormalize579 V₀ P
    ∀ R : D →ₗ[ℂ] (((ReserveNonmark192 mark s × Fin E) → ℂ) ×
      range (fanPrivateProject344 F₀ P)),
    (∀ᶠ t in 𝓝 (0:ℂ), ∀ i, IsUnit (P i*V t i).det) →
    (∀ i, HasDerivAt (fun t => S t i) ((R v).1 i) 0) →
    (∀ i o j, HasDerivAt (fun t => (higherPhysicalGraph431 F (V t) P).val i o j)
      ((R v).2.val i o j) 0) →
    (∀ᶠ t in 𝓝 (0:ℂ), HigherPinned571 mark sel (z t) ∧
      ∀ i j, (dotProductEquiv ℂ (Fin a × Fin b)).symm ((N t).dualMap (dotProductEquiv ℂ (Fin E) ((H i t).col j)))∈
          actualCoefficient460 Sum.inl word (Y t) {sel i}) →
    ∀ (cell : PhysicalMixedCell387 mark s (d+1)) j,
      physicalMixedRestoreDerivative388 mark F₀ P R (v,G) cell ⬝ᵥ (Z₀*B₀ (higherCellOwner574 cell)).col j +
      pinnedHigherArcCells583 mark e z₀ (fun i => (P i*V₀ i)⁻¹) cell ⬝ᵥ (dH (higherCellOwner574 cell)).col j=0 := by
  classical
  dsimp only
  intro J hPriv hS hGraph hFlag cell j
  let V₀ := pinnedPrivateCurve624 mark e (fun _ => z₀) 0
  let V := pinnedPrivateCurve624 mark e z
  have hV : V 0=V₀ := by
    funext i q j
    unfold V V₀ pinnedPrivateCurve624
    rw [h₀]
  let eRange := LinearEquiv.ofEq
    (range (fanPrivateProject344 (higherPrivateNormalize579 V₀ P) P))
    (range (fanPrivateProject344 (higherPrivateNormalize579 (V 0) P) P))
    (by rw [hV])
  let J' := ((LinearEquiv.refl ℂ ((ReserveNonmark192 mark s × Fin E) → ℂ)).prodCongr eRange).toLinearMap.comp J
  have hf : higherPrivateNormalize579 (V 0) P=higherPrivateNormalize579 V₀ P := congrArg
    (fun v => higherPrivateNormalize579 v P) hV
  have hTransport := physical_restore_frame_transport_scratch mark
    (higherPrivateNormalize579 V₀ P) (higherPrivateNormalize579 (V 0) P) P hf.symm J
  have hJe : (J' v).2.val=(J v).2.val := hTransport.1 v
  have hS' (i : ReserveNonmark192 mark s × Fin E) :
      HasDerivAt (fun t => pinnedScalarCurve624 mark e z t i) ((J' v).1 i) 0 := hS i
  have hGraph' (i : Fin k) (o : Fin E) (g : Fin (d+1)) :
      HasDerivAt (fun t => (higherPhysicalGraph431 F (V t) P).val i o g)
        ((J' v).2.val i o g) 0 := hGraph i o g
  have h := actual_real_cancellation624 e₁ e₂ e A₁ A₂ ha hb mark sel T z word
    F P v G H dH hH J' hPriv hS' hGraph' hFlag cell j
  change physicalMixedRestoreDerivative388 mark (higherPrivateNormalize579 (V 0) P) P J'
      (v,G) cell ⬝ᵥ (H (higherCellOwner574 cell) 0).col j +
    pinnedHigherArcCells583 mark e (z 0) (fun i => (P i*V 0 i)⁻¹ * (1+(0:ℂ) • G i)) cell ⬝ᵥ
      (dH (higherCellOwner574 cell)).col j=0 at h
  have hVel : physicalMixedRestoreDerivative388 mark (higherPrivateNormalize579 (V 0) P) P J' (v,G) cell =
      physicalMixedRestoreDerivative388 mark (higherPrivateNormalize579 V₀ P) P J (v,G) cell :=
    congrArg (fun L => L (v,G) cell) hTransport.2
  have hG : (fun i => (P i*V 0 i)⁻¹ * (1+(0:ℂ) • G i)) = (fun i => (P i*V₀ i)⁻¹) := by
    funext i
    rw [zero_smul,add_zero,Matrix.mul_one,hV]
  rw [hVel,hG,h₀,hH₀] at h
  exact h

#print axioms physical_restore_frame_transport_scratch
#print axioms actual_624_common_base_cancellation_scratch
end
end RectangularH3.FortyEight.SmallWide
