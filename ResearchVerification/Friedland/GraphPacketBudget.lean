import Mathlib

namespace ResearchVerification.Friedland

theorem trianglePacketConservation (p q : ℕ) :
    p + 3 * q = (p + q) + 2 * q := by
  omega

theorem packetSlackIdentity (capacity demand deficit negativeCost parityCost slack : ℤ)
    (hbudget : 2 * capacity = slack + deficit)
    (hdemand : 2 * demand = deficit + negativeCost + parityCost)
    (hsupply : demand ≤ capacity) :
    negativeCost + parityCost ≤ slack := by
  omega

theorem graphPacketCritical119 :
    (119 : ℕ) * 171 * 171 = 7581 * (119 + 2 * 171 - 2) ∧
      7581 = 35 * (171 + 20) + 7 * 128 ∧
      35 * 20 = 7 * (28 + 3 * 24) := by
  norm_num

theorem graphPacketCritical377 :
    (377 : ℕ) * 465 * 465 = 62465 * (377 + 2 * 465 - 2) ∧
      62465 = 117 * (465 + 32) + 13 * 332 ∧
      117 * 32 = 13 * (42 + 3 * 82) := by
  norm_num

end ResearchVerification.Friedland
