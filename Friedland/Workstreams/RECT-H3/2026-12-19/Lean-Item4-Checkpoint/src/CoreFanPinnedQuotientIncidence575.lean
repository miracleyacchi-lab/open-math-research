import CoreFanPinnedOwnedCell574
import CoreFanHigherGramQuotient567

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial
noncomputable section

/-- On the pinned chart, a genuine annihilator of the owner's pair tangent
kills the precise quotient record column. This is an identity at every
point of the chart, not a statement that the flags and cells vary freely. -/
theorem pinned_quotient_incidence575 {a b c p s k d r E : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (t : HigherGramExtra565 J c r → ℂ)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ) (hz : HigherPinned571 mark sel z)
    (cell : PhysicalMixedCell387 mark s (d+1)) (ℓ : Module.Dual ℂ (Fin E → ℂ)) :
    let x := higherGramExtension565 e₁ e₂ t z
    let m := literalMarkOf294 (x ∘ Sum.inl)
    let β := e.trans (e₁.prodCongr e₂).symm
    let A := (higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z)
    let C : (Fin a × Fin b → ℂ) →ₗ[ℂ] (Fin r ⊕ Fin E → ℂ) :=
      ⟨⟨fun u => u ∘ β,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    let M := fanQuotientTail348 A⁻¹
    let l := ℓ.comp (M.mulVecLin.comp C)
    l ∈ (range (literalPairMatrix362 m (sel (higherCellOwner574 cell))).mulVecLin).dualAnnihilator →
      ℓ (M.col (e.symm (higherOwnedCell574 mark cell)))=0 := by
  classical
  dsimp only
  intro hℓ
  let β := e.trans (e₁.prodCongr e₂).symm
  let q := higherOwnedCell574 mark cell
  have h := higher_owned_cell_annihilation574 e₁ e₂ mark sel t z hz cell _ hℓ
  have hC : (Pi.single (e₁.symm q.1,e₂.symm q.2) (1:ℂ)) ∘ β=Pi.single (e.symm q) 1 := by
    funext j
    simp only [Function.comp_apply,Pi.single_apply]
    have he : β j=(e₁.symm q.1,e₂.symm q.2) ↔ j=e.symm q := by
      change (e₁.prodCongr e₂).symm (e j)=(e₁.prodCongr e₂).symm q ↔ _
      rw [Equiv.apply_eq_iff_eq, ← e.apply_eq_iff_eq, e.apply_symm_apply]
    by_cases hj : j=e.symm q
    · rw [if_pos (he.mpr hj),if_pos hj]
    · rw [if_neg (fun h => hj (he.mp h)),if_neg hj]
  change ℓ (fanQuotientTail348 ((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z))⁻¹ *ᵥ
    ((Pi.single (e₁.symm q.1,e₂.symm q.2) (1:ℂ)) ∘ β))=0 at h
  rw [hC,Matrix.mulVec_single_one] at h
  exact h

#print axioms pinned_quotient_incidence575
end
end RectangularH3.FortyEight.SmallWide
