import CoreFanPhysicalActualSeed412
import CoreFanPhysicalDominantSeed491

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial RectangularH3.Contact Filter
open scoped Topology
noncomputable section

theorem physical_actual_intrinsic_of_dominance492
    {p s k B : ℕ} {O σ κ : Type} [Fintype O] [DecidableEq O]
    [Fintype σ] [Fintype κ]
    (mark : Fin k ↪ Fin p)
    (F : FanPrivate344 (Fin k) O (Fin B)) (P : Fin k → Matrix (Fin B) O ℂ)
    (E : range (fanPrivateProject344 F P) ≃ₗ[ℂ] (κ → ℂ))
    (den : MvPolynomial σ ℂ)
    (num : κ ⊕ (ReserveNonmark192 mark s × O) → MvPolynomial σ ℂ)
    (actual : (σ → ℂ) → Prop) (hActual : Generic actual)
    (literal : (σ → ℂ) → (κ ⊕ (ReserveNonmark192 mark s × O) → ℂ))
    (hLiteral : ∀ x, actual x → eval x den ≠ 0 →
      (fun y i => eval y (num i) / eval y den) =ᶠ[𝓝 x] literal)
    (hit : ∀ Q : MvPolynomial _ ℂ, Q ≠ 0 → ∃ x,
      eval x den ≠ 0 ∧ eval (fun i => eval x (num i) / eval x den) Q ≠ 0) :
    ∃ x, actual x ∧ eval x den ≠ 0 ∧
      ∃ dj : (σ → ℂ) →L[ℂ] (κ ⊕ (ReserveNonmark192 mark s × O) → ℂ),
      HasStrictFDerivAt literal dj x ∧
      let J := (physicalIntrinsicSplit392 mark F P E).toLinearMap.comp dj.toLinearMap
      Function.Surjective J ∧ ∀ v, J v = 0 ↔ dj v = 0 := by
  exact physical_actual_intrinsic_seed412 mark F P E den num actual hActual literal hLiteral
    (physical_dominant_seed491 den num hit)

#print axioms physical_actual_intrinsic_of_dominance492
end
end RectangularH3.FortyEight.SmallWide
