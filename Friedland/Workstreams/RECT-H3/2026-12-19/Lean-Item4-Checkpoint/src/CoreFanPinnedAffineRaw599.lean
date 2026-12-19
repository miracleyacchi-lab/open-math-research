import CoreFanPinnedForeignGram586
import CoreFanAffineOwnedSections580

namespace RectangularH3.FortyEight.SmallWide
open Matrix
noncomputable section

theorem higher_pin_affine599 {p s k d r E : ℕ} (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (z v : HigherPinnedAmbient571 p s k d r E → ℂ) (t : ℂ) :
    higherPin571 mark sel (z+t • v) =
      higherPin571 mark sel z+t • (higherPin571 mark sel v-higherPin571 mark sel 0) := by
  funext i
  unfold higherPin571
  cases h : higherPinnedValue571 mark sel i <;> simp [h,Pi.add_apply,Pi.smul_apply,Pi.sub_apply]

theorem pinned_frame_affine599 {p s k d r E : ℕ}
    (A : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (B : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (z v : HigherPinnedAmbient571 p s k d r E → ℂ) (t : ℂ) :
    pinnedFrameAction584 A B (z+t • v)=pinnedFrameAction584 A B z+t • pinnedFrameAction584 A B v := by
  funext i
  rcases i with ((⟨i,j⟩|⟨i,j⟩)|i)
  · change (A *ᵥ ((fun l => z (.inl (.inl (i,l))))+t • fun l => v (.inl (.inl (i,l))))) j=_
    rw [Matrix.mulVec_add,Matrix.mulVec_smul]
    rfl
  · change (B *ᵥ ((fun l => z (.inl (.inr (i,l))))+t • fun l => v (.inl (.inr (i,l))))) j=_
    rw [Matrix.mulVec_add,Matrix.mulVec_smul]
    rfl
  · rfl

theorem gram_extension_affine599 {a b c p s k d r E : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (aux : HigherGramExtra565 J c r → ℂ)
    (z v : HigherPinnedAmbient571 p s k d r E → ℂ) (t : ℂ) :
    higherGramExtension565 e₁ e₂ aux (z+t • v)=
      higherGramExtension565 e₁ e₂ aux z+t • higherGramExtension565 e₁ e₂ 0 v := by
  funext i
  unfold higherGramExtension565
  change Sum.elim ((z+t • v) ∘ higherPairEmbedding565 e₁ e₂) aux (higherGramSplit565.symm i) =
    Sum.elim (z ∘ higherPairEmbedding565 e₁ e₂) aux (higherGramSplit565.symm i) +
      t * Sum.elim (v ∘ higherPairEmbedding565 e₁ e₂) 0 (higherGramSplit565.symm i)
  cases higherGramSplit565.symm i <;> simp

/-- Every physical direction through the fixed-frame pinned chart
is exactly an affine line in the whole actual raw Gram variables.
Thus 580 applies to those actual physical directions, with no choice
of a new Gram point or of a different marked-pair perturbation. -/
theorem pinned_raw_affine599 {a b c p s k d r E : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (A : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (B : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (aux : HigherGramExtra565 J c r → ℂ)
    (z v : HigherPinnedAmbient571 p s k d r E → ℂ) :
    ∃ dx : Arm293 a b c r ⊕ J → ℂ, ∀ t : ℂ,
      higherGramExtension565 e₁ e₂ aux (pinnedFrameAction584 A B (higherPin571 mark sel (z+t • v))) =
        higherGramExtension565 e₁ e₂ aux (pinnedFrameAction584 A B (higherPin571 mark sel z))+t • dx := by
  refine ⟨higherGramExtension565 e₁ e₂ 0
    (pinnedFrameAction584 A B (higherPin571 mark sel v-higherPin571 mark sel 0)),fun t => ?_⟩
  rw [higher_pin_affine599,pinned_frame_affine599,gram_extension_affine599]

#print axioms pinned_raw_affine599
end
end RectangularH3.FortyEight.SmallWide
