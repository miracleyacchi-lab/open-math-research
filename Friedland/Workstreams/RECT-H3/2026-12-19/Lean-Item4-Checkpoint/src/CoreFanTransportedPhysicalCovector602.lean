import CoreFanPinnedDirectJet583
import CoreFanPhysicalQuotientCovector576
import CoreFanPinnedFrameTangent585
import CoreFanActualFlagWidth320

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial Module
noncomputable section

def pinnedHigherComplement602 {a b p s k d r E : ℕ}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ) :
    (Fin E → ℂ) →ₗ[ℂ] (Fin a × Fin b → ℂ) :=
  (LinearEquiv.funCongrLeft ℂ ℂ (e.trans (e₁.prodCongr e₂).symm).symm).toLinearMap.comp
    (Matrix.of fun i j => z (.inr (i,j))).mulVecLin

theorem pinned_higher_complement_right602 {a b p s k d r E : ℕ}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ)
    (hA : IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z)).det)) :
    (pinnedHigherQuotient583 e₁ e₂ e z).comp (pinnedHigherComplement602 e₁ e₂ e z)=LinearMap.id := by
  classical
  let A := (higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z)
  let U : Matrix (Fin r ⊕ Fin E) (Fin E) ℂ := Matrix.of fun i j => z (.inr (i,j))
  let β := e.trans (e₁.prodCongr e₂).symm
  have hAU (v : Fin E → ℂ) : U.mulVecLin v=completedRecordLift576 A v := by
    change U *ᵥ v = A *ᵥ Sum.elim 0 v
    unfold A
    rw [higherAmbientPoly_eval412]
    funext i
    simp [U,Matrix.mulVec,dotProduct,fanQuotientBasis348,Fintype.sum_sum_type]
  apply LinearMap.ext
  intro v
  have hR := LinearMap.congr_fun (completed_record_lift_right_inv576 A hA) v
  change (fanQuotientTail348 A⁻¹).mulVecLin (((U.mulVecLin v) ∘ β.symm) ∘ β)=v
  rw [show (U.mulVecLin v ∘ β.symm) ∘ β=U.mulVecLin v from by
    funext i; exact congrArg (U.mulVecLin v) (β.symm_apply_apply i),hAU]
  exact hR

/-- The first two basis changes carry the actual marked radial span
into the radial span of the identical translated configuration. -/
theorem pinned_frame_radial602 {a b c p s k d r E : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (t : HigherGramExtra565 J c r → ℂ) (z : HigherPinnedAmbient571 p s k d r E → ℂ) :
    let x := higherGramExtension565 e₁ e₂ t z
    let y := higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 A₁ A₂ z)
    let G := pairFrameAction585 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
    rawRadialSpan313 (x ∘ Sum.inl) ≤ (rawRadialSpan313 (y ∘ Sum.inl)).comap G := by
  dsimp only
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change pairFrameAction585 _ _ (literalRadial302 _ i)∈rawRadialSpan313 _
  obtain ⟨hx,hy⟩ := pinned_frame_pair_arms585 e₁ e₂ A₁ A₂ t z i
  unfold literalRadial302
  rw [pair_frame_rank_one585,← hx,← hy]
  exact Submodule.subset_span ⟨i,rfl⟩

/-- Read a true raw flag covector on the physical quotient by evaluation
on the literal complementary columns. Its pullback is the same original
covector in normalized coordinates, and every owned annihilation is retained. -/
theorem transported_physical_covector602 {a b c p s k d r E : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (t : HigherGramExtra565 J c r → ℂ) (z : HigherPinnedAmbient571 p s k d r E → ℂ)
    (f : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (hA : IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval z)).det))
    (l : Module.Dual ℂ (Fin a × Fin b → ℂ)) :
    let x := higherGramExtension565 e₁ e₂ t z
    let y := higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 A₁ A₂ z)
    let G := pairFrameAction585 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
    let M := pinnedHigherQuotient583 e₁ e₂ e z
    let L := pinnedHigherComplement602 e₁ e₂ e z
    l∈(extendedContact308 Sum.inl f y).dualAnnihilator →
    M.dualMap ((l.comp G).comp L)=l.comp G ∧
    ∀ i, l∈(range (literalPairMatrix362 (literalMarkOf294 (y ∘ Sum.inl)) i).mulVecLin).dualAnnihilator →
      M.dualMap ((l.comp G).comp L)∈
        (range (literalPairMatrix362 (literalMarkOf294 (x ∘ Sum.inl)) i).mulVecLin).dualAnnihilator := by
  classical
  dsimp only
  intro hl
  let x := higherGramExtension565 e₁ e₂ t z
  let y := higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 A₁ A₂ z)
  let G := pairFrameAction585 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
  let M := pinnedHigherQuotient583 e₁ e₂ e z
  let L := pinnedHigherComplement602 e₁ e₂ e z
  have hk : ker M=rawRadialSpan313 (x ∘ Sum.inl) :=
    (higher_gram_actual_radial_quotient567 e₁ e₂ e t z hA).2
  have hR : l.comp G ∈ (ker M).dualAnnihilator := by
    rw [hk]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv
    exact (Submodule.mem_dualAnnihilator _).mp hl _ ((fan_actual_contact_contains_radial320 Sum.inl f y)
      (pinned_frame_radial602 e₁ e₂ A₁ A₂ t z hv))
  have hD := radial_quotient_covector_read576 M L (pinned_higher_complement_right602 e₁ e₂ e z hA) _ hR
  refine ⟨hD,fun i hi => ?_⟩
  rw [hD]
  exact pinned_frame_pullback_pair585 e₁ e₂ A₁ A₂ t z i l hi

#print axioms transported_physical_covector602
end
end RectangularH3.FortyEight.SmallWide
