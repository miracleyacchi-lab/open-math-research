import CoreFanMovingOwnerTests623
import CoreFanFoldedDerivative354

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial Filter
open scoped Topology
noncomputable section

/-- Freeze the actual physical record. An owned coefficient section on
the original moving Gram configuration then has zero derivative on that
same original cell. No independent surrogate for the cell is used. -/
theorem fixed_physical_owner_jet626 {a b c p s k d r E g : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (ha : IsUnit A₁.det) (hb : IsUnit A₂.det)
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ) (hz : HigherPinned571 mark sel z)
    (hA : IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z)).det))
    (u : ℂ → HigherGramExtra565 J c r → ℂ)
    (word : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (H : Fin k → ℂ → Matrix (Fin E) (Fin g) ℂ)
    (dH : Fin k → Matrix (Fin E) (Fin g) ℂ)
    (hH : ∀ i q j, HasDerivAt (fun t => H i t q j) (dH i q j) 0) :
    let Y (t : ℂ) := higherGramExtension565 e₁ e₂ (u t) (pinnedFrameAction584 A₁ A₂ z)
    let M := pinnedHigherQuotient583 e₁ e₂ e z
    let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
      (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
    let N := M.comp G.symm.toLinearMap
    let P := fanQuotientTail348 ((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z))⁻¹
    (∀ᶠ t in 𝓝 (0:ℂ), ∀ i j,
      (dotProductEquiv ℂ (Fin a × Fin b)).symm
        (N.dualMap (dotProductEquiv ℂ (Fin E) ((H i t).col j)))∈
          actualCoefficient460 Sum.inl word (Y t) {sel i}) →
    ∀ (cell : PhysicalMixedCell387 mark s (d+1)) j,
      P.col (e.symm (higherOwnedCell574 mark cell)) ⬝ᵥ (dH (higherCellOwner574 cell)).col j=0 := by
  classical
  dsimp only
  intro hFlag cell j
  let p := (fanQuotientTail348 ((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z))⁻¹).col
    (e.symm (higherOwnedCell574 mark cell))
  let i := higherCellOwner574 cell
  have hZero : ∀ᶠ t in 𝓝 (0:ℂ), ∑ q, p q * (H i t).col j q=0 := by
    filter_upwards [hFlag] with t ht
    have hh := transported_base_test_zero611 e₁ e₂ A₁ A₂ ha hb e mark sel (u t) z hz hA word cell
      (dotProductEquiv ℂ (Fin E) ((H i t).col j)) (ht i j)
    change (H i t).col j ⬝ᵥ p=0 at hh
    rw [dotProduct_comm] at hh
    exact hh
  have h := fan_covector_pair_derivative354 (fun _ => p) (fun t => (H i t).col j)
    0 ((dH i).col j) (fun q => hasDerivAt_const (0:ℂ) (p q)) (fun q => hH i q j) hZero
  simpa only [Pi.zero_apply,zero_mul,zero_add,dotProduct] using h

#print axioms fixed_physical_owner_jet626
end
end RectangularH3.FortyEight.SmallWide
