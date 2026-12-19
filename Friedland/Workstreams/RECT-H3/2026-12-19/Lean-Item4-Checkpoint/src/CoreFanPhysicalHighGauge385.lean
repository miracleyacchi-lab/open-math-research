import CoreFanPhysicalRowGauge380

/-! In the high branch the test annihilates an entire actual pair
domain. The private source action preserves that domain, so no extra
flag overhead or test velocity is introduced by the gauge itself. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section

variable {U B I W N : Type*} [DecidableEq U] [DecidableEq B] [DecidableEq I]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup N] [Module ℂ N]

theorem physical_high_incidence_invariant385
    (A : U → (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) (p : U) (i : I)
    (F : (U → B ⊕ I → ℂ) →ₗ[ℂ] W) (test : W →ₗ[ℂ] N) :
    (∀ y ∈ range (literalCrossMap320 p (.inr i : B ⊕ I)), test (F y) = 0) ↔
    (∀ y ∈ range (literalCrossMap320 p (.inr i : B ⊕ I)),
       test (F (physicalRowGauge380 A y)) = 0) := by
  let D := range (literalCrossMap320 p (.inr i : B ⊕ I))
  let E : (U → B ⊕ I → ℂ) ≃ₗ[ℂ] (U → B ⊕ I → ℂ) := physicalRowGauge380 A
  have hE : D.map E.toLinearMap = D :=
    physical_row_gauge_preserves_pair380 A p i
  constructor
  · intro h y hy
    apply h
    change E y ∈ D
    rw [← hE]
    exact ⟨y,hy,rfl⟩
  · intro h y hy
    change y ∈ D at hy
    rw [← hE] at hy
    obtain ⟨v,hv,rfl⟩ := hy
    exact h v hv

#print axioms physical_high_incidence_invariant385
end
end RectangularH3.FortyEight.SmallWide
