import CoreFanWeightedFlagMatrix382

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open scoped Matrix
noncomputable section

theorem fan_weighted_stack_split391 {a b c r d : ℕ} {σ K : Type*}
    [CommSemiring K] (e : Arm293 a b c r → σ)
    (B : Matrix (Fin d) (Fin a × Fin b) (MvPolynomial σ ℂ)) (i : Fin r)
    (φ : MvPolynomial σ ℂ →+* K) (g : Fin a × Fin b → K)
    (h : (fanWeightedFlagStack382 e B i).map φ *ᵥ g=0) :
    B.map φ *ᵥ g=0 ∧ (((extendedPair308 e i).map φ).transpose) *ᵥ g=0 := by
  constructor
  · funext k
    exact congrFun h (.inl k)
  · funext k
    exact congrFun h (.inr k)

#print axioms fan_weighted_stack_split391
end
end RectangularH3.FortyEight.SmallWide
