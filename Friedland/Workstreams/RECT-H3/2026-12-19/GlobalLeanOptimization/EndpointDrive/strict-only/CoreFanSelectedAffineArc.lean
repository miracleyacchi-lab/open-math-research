import CoreFanPinnedAffineRaw599
import CoreFanPhysicalSectionJet617
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 220000 in
theorem pinned_affine_one_record_scratch {a b c p s k d r E : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (ha : IsUnit A₁.det) (hb : IsUnit A₂.det)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (aux : HigherGramExtra565 J c r → ℂ)
    (z v : HigherPinnedAmbient571 p s k d r E → ℂ)
    (hA : IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map
      (eval (higherPin571 mark sel z))).det)) :
    let Z (t : ℂ) := higherPin571 mark sel (z+t • v)
    let Y (t : ℂ) := higherGramExtension565 e₁ e₂ aux (pinnedFrameAction584 A₁ A₂ (Z t))
    let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
      (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
    let N (t : ℂ) := (pinnedHigherQuotient583 e₁ e₂ e (Z t)).comp G.symm.toLinearMap
    (∃ pZ : HigherPinnedAmbient571 p s k d r E → Polynomial ℂ, ∀ t i, (pZ i).eval t=Z t i) ∧
    (∃ dY : Arm293 a b c r ⊕ J → ℂ, ∀ t, Y t=Y 0+t • dY) ∧
    ContinuousAt Z 0 ∧ ContinuousAt Y 0 ∧
    (∀ t, HigherPinned571 mark sel (Z t)) ∧
    ∀ᶠ t in 𝓝 (0:ℂ), IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map
      (eval (Z t))).det) ∧ Function.Surjective (N t) ∧ ker (N t)=rawRadialSpan313 (Y t ∘ Sum.inl) := by
  classical
  dsimp only
  let Z (t : ℂ) := higherPin571 mark sel (z+t • v)
  let Y (t : ℂ) := higherGramExtension565 e₁ e₂ aux (pinnedFrameAction584 A₁ A₂ (Z t))
  let V := higherPin571 mark sel v-higherPin571 mark sel 0
  have hZ (t : ℂ) : Z t=higherPin571 mark sel z+t • V :=
    higher_pin_affine599 mark sel z v t
  let pZ := fun i => Polynomial.C (higherPin571 mark sel z i)+Polynomial.X*Polynomial.C (V i)
  have hpZ (t : ℂ) (i : HigherPinnedAmbient571 p s k d r E) : (pZ i).eval t=Z t i := by
    rw [hZ]
    simp only [pZ,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  obtain ⟨dY,hY⟩ := pinned_raw_affine599 e₁ e₂ A₁ A₂ mark sel aux z v
  have hY0 : ∀ t, Y t=Y 0+t • dY := by
    intro t
    simpa only [Y,Z,zero_smul,add_zero] using hY t
  have hCZ : ContinuousAt Z 0 := by
    rw [show Z=(fun t : ℂ => higherPin571 mark sel z+t • V) from funext hZ]
    exact (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hCY : ContinuousAt Y 0 := by
    rw [show Y=(fun t : ℂ => Y 0+t • dY) from funext hY0]
    exact (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  refine ⟨⟨pZ,hpZ⟩,⟨dY,hY0⟩,hCZ,hCY,fun t => higher_pin_selected571 mark sel _,?_⟩
  have hDet : ∀ᶠ t in 𝓝 (0:ℂ), IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map
      (eval (Z t))).det) := by
    apply Filter.Eventually.mono (eval_principal_eventually617
      (higherAmbientPoly412 (higherLiteralProductPoly416 e)).det Z hCZ ?_) (fun t ht => ?_)
    · rw [RingHom.map_det,RingHom.mapMatrix_apply]
      simpa only [Z,zero_smul,add_zero] using hA.ne_zero
    · rw [RingHom.map_det,RingHom.mapMatrix_apply] at ht
      exact isUnit_iff_ne_zero.mpr ht
  exact hDet.mono fun t ht =>
    ⟨ht,(transported_pinned_quotient608 e₁ e₂ A₁ A₂ ha hb e aux (Z t) ht).1,
      (transported_pinned_quotient608 e₁ e₂ A₁ A₂ ha hb e aux (Z t) ht).2.1⟩

#print axioms pinned_affine_one_record_scratch
end
end RectangularH3.FortyEight.SmallWide
