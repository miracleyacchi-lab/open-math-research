import CoreFanMovingOwnerTests623
import CoreFanPinnedPhysicalCancellation588

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial Filter
open scoped Topology Matrix
noncomputable section

def pinnedScalarCurve624 {p s k d r E : ℕ} (mark : Fin k ↪ Fin p)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (z : ℂ → HigherPinnedAmbient571 p s k d r E → ℂ) :
    ℂ → (ReserveNonmark192 mark s × Fin E) → ℂ :=
  fun t i => fanQuotientTail348
    ((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval (z t)))⁻¹
      i.2 (e.symm (higherOwnedCell574 mark (.inl i.1 : PhysicalMixedCell387 mark s (d+1))))

def pinnedPrivateCurve624 {p s k d r E : ℕ} (mark : Fin k ↪ Fin p)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (z : ℂ → HigherPinnedAmbient571 p s k d r E → ℂ) :
    ℂ → FanPrivate344 (Fin k) (Fin E) (Fin (d+1)) :=
  fun t i o j => fanQuotientTail348
    ((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval (z t)))⁻¹
      o (e.symm (.inl (mark i),.inr j))

set_option maxHeartbeats 700000 in
/-- The real-direction cancellation required by the high rank test, with
the genuine transported singleton sections. The tracked scalar and
private derivative is exactly the one of the physical record. -/
theorem actual_real_cancellation624 {a b c p s k d r E g : ℕ} {J : Type*} {D : Type}
    [AddCommGroup D] [Module ℂ D]
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (ha : IsUnit A₁.det) (hb : IsUnit A₂.det)
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (T : ℂ → HigherGramExtra565 J c r → ℂ) (z : ℂ → HigherPinnedAmbient571 p s k d r E → ℂ)
    (word : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (F : FanPrivate344 (Fin k) (Fin E) (Fin (d+1)))
    (P : Fin k → Matrix (Fin (d+1)) (Fin E) ℂ)
    (v : D) (G : PhysicalPrivateGen388 k (d+1))
    (H : Fin k → ℂ → Matrix (Fin E) (Fin g) ℂ)
    (dH : Fin k → Matrix (Fin E) (Fin g) ℂ)
    (hH : ∀ i q j, HasDerivAt (fun t => H i t q j) (dH i q j) 0) :
    let Y (t : ℂ) := higherGramExtension565 e₁ e₂ (T t) (pinnedFrameAction584 A₁ A₂ (z t))
    let M (t : ℂ) := pinnedHigherQuotient583 e₁ e₂ e (z t)
    let E₀ := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
      (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
    let N (t : ℂ) := (M t).comp E₀.symm.toLinearMap
    let V := pinnedPrivateCurve624 mark e z
    let S := pinnedScalarCurve624 mark e z
    let B (t : ℂ) (i : Fin k) := (P i*V t i)⁻¹ * (1+t • G i)
    let F₀ := higherPrivateNormalize579 (V 0) P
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
      physicalMixedRestoreDerivative388 mark F₀ P R (v,G) cell ⬝ᵥ (H (higherCellOwner574 cell) 0).col j +
      pinnedHigherArcCells583 mark e (z 0) (B 0) cell ⬝ᵥ (dH (higherCellOwner574 cell)).col j=0 := by
  classical
  dsimp only
  intro R hPriv hS hGraph hFlag cell j
  let l := fun t i => (H i t).col j
  have hGood : ∀ᶠ t in 𝓝 (0:ℂ), HigherPinned571 mark sel (z t) ∧
      ∀ i, (dotProductEquiv ℂ (Fin E) (l t i)).comp (pinnedHigherQuotient583 e₁ e₂ e (z t)) ∈
        (range (literalPairMatrix362 (literalMarkOf294
          (higherGramExtension565 e₁ e₂ (T t) (z t) ∘ Sum.inl)) (sel i)).mulVecLin).dualAnnihilator := by
    filter_upwards [hFlag] with t ⟨hp,hc⟩
    exact ⟨hp,fun i => moving_owner_pullback623 e₁ e₂ A₁ A₂ ha hb e (T t) (z t) word (sel i)
      (dotProductEquiv ℂ (Fin E) (l t i)) (hc i j)⟩
  have h := pinned_physical_cancellation588 e₁ e₂ e mark sel T z F P v G l cell
    ((dH (higherCellOwner574 cell)).col j) (fun q => hH _ q j) R hPriv hS hGraph hGood
  unfold pinnedPrivateCurve624
  simpa only [dotProduct,Finset.sum_add_distrib,l] using h

#print axioms actual_real_cancellation624
end
end RectangularH3.FortyEight.SmallWide
