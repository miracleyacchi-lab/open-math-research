import EarlyThirdBalancedSlack104
import EarlyTwoClassRound103

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Use exactly the paper's (Z_g), with the signed third-gap deficit
and balanced distribution of the single excess. The resulting class
margins satisfy the exact integer balance necessary for the Hall plan. -/
theorem third_rounds_of_signed_budget104 {a : ℕ} (ha : 0<a)
    (X : Fin a → ℤ) (σ N₁ N₂ : ℕ)
    (ht : 0<N₁+2*N₂) (hx : ∀ g, 0≤X g)
    (budget : (∑ g, X g)+(σ : ℤ)=((N₁+2*N₂ : ℕ) : ℤ))
    (hpos : ∀ g, 2*(N₁+2*N₂) ≤ N₁*thirdBalancedQuota104 X σ g) :
    let T := N₁+2*N₂
    let Z := thirdBalancedQuota104 X σ
    ∃ Q₁ Q₂ : Fin a→ℕ, (∑ g,Q₁ g)=N₁ ∧ (∑ g,Q₂ g)=N₂ ∧ ∀ g,
      Q₁ g+2*Q₂ g=Z g ∧
      (N₂*Z g)/T ≤ Q₂ g ∧ Q₂ g ≤ (N₂*Z g+T-1)/T ∧
      N₂*Z g < T*(Q₂ g+1) ∧ T*Q₂ g < N₂*Z g+T ∧
      N₁*Z g < T*(Q₁ g+2) ∧ T*Q₁ g < N₁*Z g+2*T :=
  proportional_two_class_rounding103 (thirdBalancedQuota104 X σ) N₁ N₂ _
    ht rfl (third_balanced_quota104 ha X σ _ hx budget).1 hpos

#print axioms third_rounds_of_signed_budget104
end RectangularH3.EarlyTransport46
