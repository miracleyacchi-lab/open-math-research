import CoreFanActualQuotientFlagDimensions618
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 220000 in
theorem same_principal_width_matrix_jets_scratch {a b c r E k w g : ℕ}
    {σ : Type*} [Fintype σ]
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (ω : MvPolynomial σ ℂ) (x : ℂ → σ → ℂ)
    (M : ℂ → (Fin a × Fin b → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (sel : Fin k → Fin r)
    (hCont : ContinuousAt x 0) (h₀ : eval (x 0) ω≠0)
    (hQuot : ∀ᶠ t in 𝓝 (0:ℂ), Function.Surjective (M t) ∧
      ker (M t)=rawRadialSpan313 (x t ∘ inc))
    (hWidth : ∀ y : σ → ℂ, eval y ω≠0 →
      let R := rawRadialSpan313 (y ∘ inc)
      let S := extendedContact308 inc f y
      let C₀ := actualCoefficient460 inc f y
      finrank ℂ (C₀ ∅)=w+g ∧
      ∀ i : Fin r, finrank ℂ (range ((S.map R.mkQ).mkQ.comp
        ((rawPairTangent313 (y ∘ inc) i).map R.mkQ).subtype))=w) :
    let K (t : ℂ) (o : Finset (Fin r)) :=
      (actualCoefficient460 inc f (x t) o).comap (actualQuotientRead618 (M t))
    ∀ᶠ t in 𝓝 (0:ℂ), finrank ℂ (K t ∅)=w+g ∧
      ∀ i, K t {sel i}≤K t ∅ ∧ finrank ℂ (K t {sel i})=g := by
  classical
  dsimp only
  filter_upwards [eval_principal_eventually617 ω x hCont h₀,hQuot] with t ht ⟨hM,hR⟩
  obtain ⟨hEmpty,hWidths⟩ := hWidth (x t) ht
  refine ⟨(actual_quotient_coefficient_dim618 inc f (x t) (M t) hM hR ∅).trans hEmpty,?_⟩
  intro i
  constructor
  · intro v hv
    change actualQuotientRead618 (M t) v∈actualCoefficient460 inc f (x t) ∅
    exact ⟨hv.1,(Submodule.mem_iInf _).2 (fun j => (Finset.notMem_empty _ j.property).elim)⟩
  · have h := actual_coefficient_physical_width509 inc f (x t) (sel i)
    dsimp only at h hWidths hEmpty
    rw [hWidths,hEmpty] at h
    have hInner : finrank ℂ (actualCoefficient460 inc f (x t) {sel i})=g := by omega
    exact (actual_quotient_coefficient_dim618 inc f (x t) (M t) hM hR {sel i}).trans hInner

#print axioms same_principal_width_matrix_jets_scratch

set_option maxHeartbeats 160000 in
theorem fixed_gram_same_width_matrix_jets_scratch {a b c r E k w g : ℕ}
    {J : Type*} [Fintype J]
    (m : Mark293 a b c r)
    (f : Fiber293 a b c → MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (ω : MvPolynomial (Arm293 a b c r ⊕ J) ℂ)
    (x : ℂ → Arm293 a b c r ⊕ J → ℂ)
    (M : (Fin a × Fin b → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (sel : Fin k → Fin r)
    (hCont : ContinuousAt x 0) (h₀ : eval (x 0) ω≠0)
    (hM : Function.Surjective M) (hR : ker M=rawRadialSpan313 (literalMarkPack294 m))
    (hPairs : ∀ᶠ t in 𝓝 (0:ℂ),
      (∀ i j, literalMarkPack294 m (i,.inl j)=(x t ∘ Sum.inl) (i,.inl j)) ∧
      (∀ i j, literalMarkPack294 m (i,.inr (.inl j))=(x t ∘ Sum.inl) (i,.inr (.inl j))))
    (hWidth : ∀ y : Arm293 a b c r ⊕ J → ℂ, eval y ω≠0 →
      let R := rawRadialSpan313 (y ∘ Sum.inl)
      let S := extendedContact308 Sum.inl f y
      let C₀ := actualCoefficient460 Sum.inl f y
      finrank ℂ (C₀ ∅)=w+g ∧
      ∀ i : Fin r, finrank ℂ (range ((S.map R.mkQ).mkQ.comp
        ((rawPairTangent313 (y ∘ Sum.inl) i).map R.mkQ).subtype))=w) :
    let K (t : ℂ) (o : Finset (Fin r)) :=
      (actualCoefficient460 Sum.inl f (x t) o).comap (actualQuotientRead618 M)
    ∀ᶠ t in 𝓝 (0:ℂ), finrank ℂ (K t ∅)=w+g ∧
      ∀ i, K t {sel i}≤K t ∅ ∧ finrank ℂ (K t {sel i})=g := by
  classical
  refine same_principal_width_matrix_jets_scratch Sum.inl f ω x (fun _ => M)
    sel hCont h₀ ?_ hWidth
  filter_upwards [hPairs] with t ht
  refine ⟨hM,?_⟩
  rw [hR]
  have hrad : literalRadial302 (literalMarkPack294 m)=literalRadial302 (x t ∘ Sum.inl) := by
    funext i ⟨p,q⟩
    change literalMarkPack294 m (i,.inl p) * literalMarkPack294 m (i,.inr (.inl q)) =
      (x t ∘ Sum.inl) (i,.inl p) * (x t ∘ Sum.inl) (i,.inr (.inl q))
    rw [ht.1,ht.2]
  exact congrArg (fun h : Fin r → Fin a × Fin b → ℂ => Submodule.span ℂ (Set.range h)) hrad

#print axioms fixed_gram_same_width_matrix_jets_scratch
end
end RectangularH3.FortyEight.SmallWide
