import Mathlib

namespace ResearchVerification.Friedland

theorem pathCollisionCostIdentity (k : ℤ) :
    k * (k - 1) = 2 * (k - 1) + (k - 1) * (k - 2) := by
  ring

theorem forestCollisionSlack (capacity supply loss demand deficit negativeCost parityCost slack : ℤ)
    (hbudget : 2 * capacity = slack + deficit)
    (hdemand : 2 * demand = deficit + negativeCost + parityCost)
    (hcost : supply + loss ≤ capacity) (hsupply : demand ≤ supply) :
    2 * loss + negativeCost + parityCost ≤ slack := by
  omega

theorem perfectForestLossZero (loss negativeCost parityCost : ℤ)
    (hl : 0 ≤ loss) (hn : 0 ≤ negativeCost) (hp : 0 ≤ parityCost)
    (h : 2 * loss + negativeCost + parityCost ≤ 0) :
    loss = 0 ∧ negativeCost = 0 ∧ parityCost = 0 := by
  omega

end ResearchVerification.Friedland
