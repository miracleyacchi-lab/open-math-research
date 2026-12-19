import CoreFanSelectedFrozenWidth
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 220000 in
theorem actual_frozen_base_width_and_seed_scratch {a b c r k E w g : ℕ} {J : Type*} [Fintype J]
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
    (B₀ : Fin k → Matrix (Fin (w+g)) (Fin g) ℂ) :
    let T := actualQuotientRead618 M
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
      let K (t : ℂ) (o : Finset (Fin r)) := (actualCoefficient460 Sum.inl f (x t) o).comap T
      (∀ᶠ t in 𝓝 (0:ℂ), finrank ℂ (K t ∅)=w+g ∧ ∀ i, K t {sel i}≤K t ∅) ∧
      (∀ i, F₀.col i∈K 0 ∅) ∧ ∀ i j, (F₀*B₀ i).col j∈K 0 {sel i} := by
  classical
  intro T ω hω hWidth hOuter hInner K
  have hDim := fixed_gram_same_width_matrix_jets_scratch m f ω x M sel hC
    (by rwa [hx]) hM hMR hPairs hWidth
  refine ⟨hDim.mono (fun t ht => ⟨ht.1,fun i => (ht.2 i).1⟩),?_,?_⟩
  · intro i
    change T (F₀.col i)∈actualCoefficient460 Sum.inl f (x 0) ∅
    rw [hx,←hOuter]
    refine ⟨Pi.single i 1,?_⟩
    rw [LinearMap.comp_apply,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  · intro i j
    change T ((F₀*B₀ i).col j)∈actualCoefficient460 Sum.inl f (x 0) {sel i}
    rw [hx,←hInner i]
    refine ⟨Pi.single j 1,?_⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec,Matrix.mulVec_single_one]

#print axioms actual_frozen_base_width_and_seed_scratch
end
end RectangularH3.FortyEight.SmallWide
