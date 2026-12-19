import CoreFanFrozenBaseWidth
import CoreFanHVertFixedArcAtBaseProbe
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 220000 in
theorem actual_frozen_sections_to_owner_test_scratch {a b c r k E w g V : ℕ} {J : Type*} [Fintype J]
    (m : Mark293 a b c r)
    (x : ℂ → Arm293 a b c r ⊕ J → ℂ) (x₀ : Arm293 a b c r ⊕ J → ℂ)
    (hx : x 0=x₀) (hC : ContinuousAt x 0)
    (f : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (M : (Fin a × Fin b → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (hM : Function.Surjective M) (hMR : ker M=rawRadialSpan313 (literalMarkPack294 m))
    (hPairs : ∀ᶠ t in 𝓝 (0:ℂ),
          (∀ i j, literalMarkPack294 m (i,.inl j)=(x t ∘ Sum.inl) (i,.inl j)) ∧
          (∀ i j, literalMarkPack294 m (i,.inr (.inl j))=(x t ∘ Sum.inl) (i,.inr (.inl j))))
    (sel : Fin k ↪ Fin r) (F₀ : Matrix (Fin E) (Fin (w+g)) ℂ)
    (B₀ : Fin k → Matrix (Fin (w+g)) (Fin g) ℂ)
    (L₀ : Matrix (Fin (w+g)) (Fin E) ℂ) (π : Matrix (Fin V) (Fin E) ℂ)
    (hL : L₀*F₀=1) (hπ : π*F₀=0) :
    let T := actualQuotientRead618 M
    let Z := (extendedContact308 Sum.inl f x₀).dualAnnihilator
    let Dot := dotProductEquiv ℂ (Fin E)
    ∀ (ω : MvPolynomial (Arm293 a b c r ⊕ J) ℂ),
      eval x₀ ω≠0 →
      (∀ y : Arm293 a b c r ⊕ J → ℂ, eval y ω≠0 →
        let R := rawRadialSpan313 (y ∘ Sum.inl)
        let S := extendedContact308 Sum.inl f y
        finrank ℂ (actualCoefficient460 Sum.inl f y ∅)=w+g ∧
        ∀ i : Fin r, finrank ℂ (range ((S.map R.mkQ).mkQ.comp
          ((rawPairTangent313 (y ∘ Sum.inl) i).map R.mkQ).subtype))=w) →
      range (T.comp F₀.mulVecLin)=actualCoefficient460 Sum.inl f x₀ ∅ →
      (∀ i, range ((T.comp F₀.mulVecLin).comp (B₀ i).mulVecLin)
        =actualCoefficient460 Sum.inl f x₀ {sel i}) →

    ∀ (R : Z → Module.Dual ℂ (Fin E → ℂ) → Prop)
      (Cancel : (Fin k → Matrix (Fin E) (Fin g) ℂ) → Prop),
    (∀ (z : Z) (l : Module.Dual ℂ (Fin E → ℂ)), M.dualMap l=z.val →
      ∀ o : Option (Fin r),
        (∀ i, o=some i → fixedPairMatrix364 m i *ᵥ
          ((dotProductEquiv ℂ (Fin a × Fin b)).symm (M.dualMap l))=0) →
        ∃ (L : ℂ → Module.Dual ℂ (Fin E → ℂ)) (dL : Module.Dual ℂ (Fin E → ℂ))
          (guard : Polynomial ℂ),
          guard.eval 0≠0 ∧ L 0=l ∧
          (∀ y, HasDerivAt (fun t => L t y) (dL y) 0) ∧
          (∀ t, guard.eval t≠0 →
            M.dualMap (L t)∈(extendedContact308 Sum.inl f (x t)).dualAnnihilator ∧
            ∀ i, o=some i → fixedPairMatrix364 m i *ᵥ
              ((dotProductEquiv ℂ (Fin a × Fin b)).symm (M.dualMap (L t)))=0) ∧
          R z dL) →

      (∀ (Hmat : Fin k → ℂ → Matrix (Fin E) (Fin g) ℂ)
        (dH : Fin k → Matrix (Fin E) (Fin g) ℂ),
        (∀ i q j, HasDerivAt (fun t => Hmat i t q j) (dH i q j) 0) →
        (∀ᶠ t in 𝓝 (0:ℂ), ∀ i j, T ((Hmat i t).col j)∈actualCoefficient460 Sum.inl f (x t) {sel i}) →
        Cancel dH) →
      ∃ (dF : Matrix (Fin E) (Fin (w+g)) ℂ) (dH : Fin k → Matrix (Fin E) (Fin g) ℂ),
        (∀ i (z : Z), M.dualMap (Dot (F₀.col i))=z.val → R z (Dot (dF.col i))) ∧
        (∀ i, π*dH i=(π*dF)*B₀ i) ∧ Cancel dH := by
  classical
  intro T Z Dot ω hω hWidth hOuter hInner R Cancel hArc hOwner
  obtain ⟨hDim,hOuter₀,hInner₀⟩ := actual_frozen_base_width_and_seed_scratch m x x₀ hx hC
    f M hM hMR hPairs sel F₀ B₀ ω hω hWidth hOuter hInner
  obtain ⟨F,H,dF,dH,_,_,_,hDH,hMem,hRes,hRel⟩ :=
    actual_fixed_arc_nested_at_base_scratch m x x₀ hx f M hPairs sel F₀ B₀ L₀ π hL hπ R
       hDim hOuter₀ hInner₀ hArc
  exact ⟨dF,dH,hRes,hRel,hOwner H dH hDH (hMem.mono (fun t ht => ht.2))⟩

#print axioms actual_frozen_sections_to_owner_test_scratch
end
end RectangularH3.FortyEight.SmallWide
