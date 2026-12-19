import CoreFanPinnedRestoredReadback587

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial Filter
open scoped Topology Matrix
noncomputable section

/-- At every owned cell, the actual record contribution of the derivative
used in the physical rank test cancels the true covector contribution
along the same pinned Gram configuration. -/
theorem pinned_physical_cancellation588 {a b c p s k d r E : ℕ} {J : Type*} {D : Type}
    [AddCommGroup D] [Module ℂ D]
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (T : ℂ → HigherGramExtra565 J c r → ℂ)
    (z : ℂ → HigherPinnedAmbient571 p s k d r E → ℂ)
    (F : FanPrivate344 (Fin k) (Fin E) (Fin (d+1)))
    (P : Fin k → Matrix (Fin (d+1)) (Fin E) ℂ)
    (v : D) (G : PhysicalPrivateGen388 k (d+1))
    (l : ℂ → Fin k → Fin E → ℂ)
    (cell : PhysicalMixedCell387 mark s (d+1)) (dl : Fin E → ℂ)
    (hL : ∀ q, HasDerivAt (fun t => l t (higherCellOwner574 cell) q) (dl q) 0) :
    let M (t : ℂ) := fanQuotientTail348 ((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval (z t)))⁻¹
    let S (t : ℂ) (i : ReserveNonmark192 mark s × Fin E) :=
      M t i.2 (e.symm (higherOwnedCell574 mark (.inl i.1 : PhysicalMixedCell387 mark s (d+1))))
    let V (t : ℂ) : FanPrivate344 (Fin k) (Fin E) (Fin (d+1)) :=
      fun i o j => M t o (e.symm (.inl (mark i),.inr j))
    let B (t : ℂ) (i : Fin k) := (P i*V t i)⁻¹ * (1+t • G i)
    let F₀ := higherPrivateNormalize579 (V 0) P
    ∀ R : D →ₗ[ℂ] (((ReserveNonmark192 mark s × Fin E) → ℂ) ×
      range (fanPrivateProject344 F₀ P)),
    (∀ᶠ t in 𝓝 (0:ℂ), ∀ i, IsUnit (P i*V t i).det) →
    (∀ i, HasDerivAt (fun t => S t i) ((R v).1 i) 0) →
    (∀ i o j, HasDerivAt (fun t => (higherPhysicalGraph431 F (V t) P).val i o j)
      ((R v).2.val i o j) 0) →
    (∀ᶠ t in 𝓝 (0:ℂ), HigherPinned571 mark sel (z t) ∧
      ∀ i, (dotProductEquiv ℂ (Fin E) (l t i)).comp (pinnedHigherQuotient583 e₁ e₂ e (z t)) ∈
        (range (literalPairMatrix362 (literalMarkOf294
          (higherGramExtension565 e₁ e₂ (T t) (z t) ∘ Sum.inl)) (sel i)).mulVecLin).dualAnnihilator) →
    (∑ q, (physicalMixedRestoreDerivative388 mark F₀ P R (v,G) cell q *
      l 0 (higherCellOwner574 cell) q + pinnedHigherArcCells583 mark e (z 0) (B 0) cell q * dl q))=0 := by
  dsimp only
  intro R hPriv hS hGraph hFlag
  let M (t : ℂ) := fanQuotientTail348 ((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval (z t)))⁻¹
  let S (t : ℂ) (i : ReserveNonmark192 mark s × Fin E) :=
    M t i.2 (e.symm (higherOwnedCell574 mark (.inl i.1 : PhysicalMixedCell387 mark s (d+1))))
  let V (t : ℂ) : FanPrivate344 (Fin k) (Fin E) (Fin (d+1)) :=
    fun i o j => M t o (e.symm (.inl (mark i),.inr j))
  let B (t : ℂ) (i : Fin k) := (P i*V t i)⁻¹*(1+t • G i)
  let dp := physicalMixedRestoreDerivative388 mark (higherPrivateNormalize579 (V 0) P) P R (v,G) cell
  have hD (q : Fin E) : HasDerivAt (fun t => pinnedHigherArcCells583 mark e (z t) (B t) cell q) (dp q) 0 := by
    have h := pinned_restore_curve_derivative582 mark S V F P R v G hPriv hS hGraph cell q
    have he : (fun t => pinnedHigherArcCells583 mark e (z t) (B t) cell q)=
        fun t => pinnedRestoreCurve582 mark S V P G t cell q := by
      funext t
      exact congrFun (congrFun (pinned_restored_readback587 mark e z P G t) cell) q
    rwa [he]
  exact pinned_direct_jet583 e₁ e₂ e mark sel T z B l cell dp dl hD hL hFlag

#print axioms pinned_physical_cancellation588
end
end RectangularH3.FortyEight.SmallWide
