import ElevenCombinedProductKernelOpen

namespace RectangularH3.ElevenCore

/-- Agreement on the scalar kernel preserves the combined kernel directly,
without choosing a factorization through the scalar quotient. -/
theorem eleven_combined_kernel_prescription_eq
    {U X V D J : Type*}
    [AddCommGroup U] [Module ℂ U]
    [AddCommGroup X] [Module ℂ X]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup D] [Module ℂ D]
    (A : U →ₗ[ℂ] V) (psi : X →ₗ[ℂ] D)
    (p : J → X)
    (hs : Submodule.span ℂ (Set.range p) = psi.ker)
    (C C₀ : X →ₗ[ℂ] V)
    (he : ∀ j, C (p j) = C₀ (p j)) :
    ((A.coprod C).prod (psi.comp (LinearMap.snd ℂ U X))).ker =
    ((A.coprod C₀).prod (psi.comp (LinearMap.snd ℂ U X))).ker := by
  have hle : Submodule.span ℂ (Set.range p) ≤ (C - C₀).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change C (p j) - C₀ (p j) = 0
    exact sub_eq_zero.mpr (he j)
  have hag : ∀ x ∈ psi.ker, C x = C₀ x := by
    intro x hx
    rw [← hs] at hx
    have hz := hle hx
    change C x - C₀ x = 0 at hz
    exact sub_eq_zero.mp hz
  ext z
  rcases z with ⟨u,x⟩
  change (A u + C x, psi x) = (0,0) ↔
    (A u + C₀ x, psi x) = (0,0)
  constructor
  · intro hz
    have hx : psi x = 0 := congrArg Prod.snd hz
    rw [← hag x hx]
    exact hz
  · intro hz
    have hx : psi x = 0 := congrArg Prod.snd hz
    rw [hag x hx]
    exact hz

end RectangularH3.ElevenCore
