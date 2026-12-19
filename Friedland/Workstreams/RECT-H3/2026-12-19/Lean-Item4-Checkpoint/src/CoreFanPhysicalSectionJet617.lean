import CoreFanTransportedCovectorCurve603
import CoreFanTransportedQuotient608
import CoreFanPhysicalSeedGerm413

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial Filter
open RectangularH3.Projective.MotionLift
open scoped Topology
noncomputable section

theorem eval_principal_eventually617 {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℂ) (z : ℂ → σ → ℂ)
    (hz : ContinuousAt z 0) (hp : eval (z 0) p≠0) :
    ∀ᶠ t in 𝓝 (0:ℂ), eval (z t) p≠0 := by
  obtain ⟨D,hD,_,_⟩ := fan_rational_record_strictJac303
    (1 : MvPolynomial σ ℂ) (fun _ : Unit => p) (z 0) (by simp)
  have hC : ContinuousAt (fun y : σ → ℂ => eval y p) (z 0) := by
    have hComp := (continuous_apply ()).continuousAt.comp hD.continuousAt
    simpa only [map_one,div_one,Function.comp_def] using hComp
  exact (hC.comp hz).eventually_ne hp

def readPhysicalSection617 {a b p s k d r E : ℕ}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ)
    (u : Fin a × Fin b → ℂ) : Module.Dual ℂ (Fin E → ℂ) :=
  (((dotProductEquiv ℂ (Fin a × Fin b)) u).comp
    (pairFrameAction585 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂))).comp
      (pinnedHigherComplement602 e₁ e₂ e z)

/-- Read the actual transported polynomial section and its first jet in
the physical quotient. Its initial value is the prescribed physical
covector, and every allowed marked annihilation is preserved. -/
theorem physical_section_jet617 {a b c p s k d r E : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (A₁ : Matrix (HigherFirst432 p s) (HigherFirst432 p s) ℂ)
    (A₂ : Matrix (HigherSecond432 k d) (HigherSecond432 k d) ℂ)
    (ha : IsUnit A₁.det) (hb : IsUnit A₂.det)
    (e : Fin r ⊕ Fin E ≃ HigherFirst432 p s × HigherSecond432 k d)
    (t : HigherGramExtra565 J c r → ℂ) (z : HigherPinnedAmbient571 p s k d r E → Polynomial ℂ)
    (f : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ)) (l : Module.Dual ℂ (Fin E → ℂ)) :
    let zt (s : ℂ) := fun i => (z i).eval s
    let y (s : ℂ) := higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 A₁ A₂ (zt s))
    let M (s : ℂ) := pinnedHigherQuotient583 e₁ e₂ e (zt s)
    let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
      (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
    let φ (s : ℂ) := dotProductEquiv ℂ (Fin a × Fin b) ((atParam V s).col ())
    let L (s : ℂ) := readPhysicalSection617 e₁ e₂ A₁ A₂ e (zt s) ((atParam V s).col ())
    IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval (zt 0))).det) →
    φ 0 = ((M 0).comp G.symm.toLinearMap).dualMap l →
    (∀ᶠ s in 𝓝 (0:ℂ), φ s∈(extendedContact308 Sum.inl f (y s)).dualAnnihilator) →
    L 0=l ∧
      (∀ j, ∃ dl : ℂ, HasDerivAt (fun s => L s (Pi.single j 1)) dl 0) ∧
      (∀ᶠ s in 𝓝 (0:ℂ), (M s).dualMap (L s)=(φ s).comp G.toLinearMap) ∧
      ∀ i, (∀ᶠ s in 𝓝 (0:ℂ), φ s∈
          (range (literalPairMatrix362 (literalMarkOf294 (y s ∘ Sum.inl)) i).mulVecLin).dualAnnihilator) →
        ∀ᶠ s in 𝓝 (0:ℂ), (M s).dualMap (L s)∈
          (range (literalPairMatrix362 (literalMarkOf294
            (higherGramExtension565 e₁ e₂ t (zt s) ∘ Sum.inl)) i).mulVecLin).dualAnnihilator := by
  classical
  dsimp only
  intro hA hBase hOuter
  let zt (s : ℂ) := fun i => (z i).eval s
  let y (s : ℂ) := higherGramExtension565 e₁ e₂ t (pinnedFrameAction584 A₁ A₂ (zt s))
  let M (s : ℂ) := pinnedHigherQuotient583 e₁ e₂ e (zt s)
  let G := pairFrameEquiv608 (A₁.submatrix e₁ e₁) (A₂.submatrix e₂ e₂)
    (by rwa [Matrix.det_submatrix_equiv_self]) (by rwa [Matrix.det_submatrix_equiv_self])
  let φ (s : ℂ) := dotProductEquiv ℂ (Fin a × Fin b) ((atParam V s).col ())
  let L (s : ℂ) := readPhysicalSection617 e₁ e₂ A₁ A₂ e (zt s) ((atParam V s).col ())
  have hDet : ∀ᶠ s in 𝓝 (0:ℂ),
      IsUnit (((higherAmbientPoly412 (higherLiteralProductPoly416 e)).map (eval (zt s))).det) := by
    have hCon : Continuous zt := continuous_pi fun i => continuous_iff_continuousAt.mpr (fun t => ((z i).hasDerivAt t).continuousAt)
    apply Filter.Eventually.mono (eval_principal_eventually617
      (higherAmbientPoly412 (higherLiteralProductPoly416 e)).det zt hCon.continuousAt ?_) (fun s hs => ?_)
    · rw [RingHom.map_det,RingHom.mapMatrix_apply]
      exact hA.ne_zero
    · rw [RingHom.map_det,RingHom.mapMatrix_apply] at hs
      exact isUnit_iff_ne_zero.mpr hs
  have hRead : ∀ᶠ s in 𝓝 (0:ℂ), (M s).dualMap (L s)=(φ s).comp G.toLinearMap := by
    filter_upwards [hDet,hOuter] with s hs hv
    exact (transported_physical_covector602 e₁ e₂ A₁ A₂ e t (zt s) f hs (φ s) hv).1
  refine ⟨?_,fun j => ?_,hRead,fun i hi => ?_⟩
  · have hM := (transported_pinned_quotient608 e₁ e₂ A₁ A₂ ha hb e t (zt 0) hA).2.2
    have hh := hRead.self_of_nhds
    change φ 0=((M 0).comp G.symm.toLinearMap).dualMap l at hBase
    rw [hBase] at hh
    have he : (((M 0).comp G.symm.toLinearMap).dualMap l).comp G.toLinearMap=(M 0).dualMap l :=
      LinearMap.ext fun v => congrArg l (LinearMap.congr_fun hM v)
    rw [he] at hh
    exact (LinearMap.dualMap_injective_of_surjective
      (higher_gram_actual_radial_quotient567 e₁ e₂ e t (zt 0) hA).1) hh
  · obtain ⟨p,_,hp⟩ := transported_covector_curve603 e₁ e₂ A₁ A₂ e z V (Pi.single j 1)
    exact ⟨p.coeff 1,hp⟩
  · filter_upwards [hDet,hOuter,hi] with s hs hv hw
    exact (transported_physical_covector602 e₁ e₂ A₁ A₂ e t (zt s) f hs (φ s) hv).2 i hw

#print axioms physical_section_jet617
end
end RectangularH3.FortyEight.SmallWide
