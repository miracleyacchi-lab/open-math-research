import CoreFanPinnedGaugeIncidence577
import CoreFanFoldedDerivative354

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial Filter
open scoped Topology
noncomputable section

def pinnedHigherArcCells583 {p s k d r E : ℕ}
    (mark : Fin k ↪ Fin p)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ)
    (B : Fin k → Matrix (Fin (d+1)) (Fin (d+1)) ℂ) :
    PhysicalMixedCell387 mark s (d+1) → Fin E → ℂ :=
  pinnedHigherCellValue577 mark
    ((fanQuotientTail348 ((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z))⁻¹).submatrix _root_.id e.symm) B

def pinnedHigherQuotient583 {a b p s k d r E : ℕ}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ) :
    (Fin a × Fin b → ℂ) →ₗ[ℂ] (Fin E → ℂ) :=
  (fanQuotientTail348 ((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z))⁻¹).mulVecLin.comp
    (LinearEquiv.funCongrLeft ℂ ℂ (e.trans (e₁.prodCongr e₂).symm)).toLinearMap

/-- The two terms in the actual differentiated identity cancel: the
record-column velocity and the owner's moving covector velocity.
No abstract equation of cancellation is needed as a hypothesis. -/
theorem pinned_direct_jet583 {a b c p s k d r E : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (T : ℂ → HigherGramExtra565 J c r → ℂ)
    (z : ℂ → HigherPinnedAmbient571 p s k d r E → ℂ)
    (B : ℂ → Fin k → Matrix (Fin (d+1)) (Fin (d+1)) ℂ)
    (l : ℂ → Fin k → Fin E → ℂ)
    (cell : PhysicalMixedCell387 mark s (d+1))
    (dp dl : Fin E → ℂ)
    (hP : ∀ q, HasDerivAt (fun t => pinnedHigherArcCells583 mark e (z t) (B t) cell q) (dp q) 0)
    (hL : ∀ q, HasDerivAt (fun t => l t (higherCellOwner574 cell) q) (dl q) 0)
    (hActual : ∀ᶠ t in 𝓝 (0:ℂ), HigherPinned571 mark sel (z t) ∧
      ∀ i, (dotProductEquiv ℂ (Fin E) (l t i)).comp (pinnedHigherQuotient583 e₁ e₂ e (z t)) ∈
        (range (literalPairMatrix362 (literalMarkOf294
          (higherGramExtension565 e₁ e₂ (T t) (z t) ∘ Sum.inl)) (sel i)).mulVecLin).dualAnnihilator) :
    (∑ q, (dp q * l 0 (higherCellOwner574 cell) q +
      pinnedHigherArcCells583 mark e (z 0) (B 0) cell q * dl q))=0 := by
  refine fan_covector_pair_derivative354
    (fun t => pinnedHigherArcCells583 mark e (z t) (B t) cell)
    (fun t => l t (higherCellOwner574 cell)) dp dl hP hL ?_
  filter_upwards [hActual] with t ⟨hPin,hFlag⟩
  have hz := pinned_higher_gauge_incidence577 e₁ e₂ e mark sel (T t) (z t) hPin (B t)
    (fun i => dotProductEquiv ℂ (Fin E) (l t i)) hFlag cell
  have hp : (dotProductEquiv ℂ (Fin E) (l t (higherCellOwner574 cell)))
      (pinnedHigherArcCells583 mark e (z t) (B t) cell)=0 := hz
  have he : l t (higherCellOwner574 cell) ⬝ᵥ pinnedHigherArcCells583 mark e (z t) (B t) cell=0 := hp
  simpa only [dotProduct,mul_comm] using he

#print axioms pinned_direct_jet583
end
end RectangularH3.FortyEight.SmallWide
