import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
namespace RectangularH3.HigherSqrtReserve
theorem half_width_iff (b E : Nat) : 2*E ≤ 3*b ↔ 2*(E-b) ≤ b := by omega

theorem reserve_capacity_scaled {a b p k T : Nat}
    (ha : 3*b ≤ 5*a) (hp : 100*p ≤ 22*b)
    (hk : 100*k ≤ 11*b) (hT : 29*b ≤ 100*T) :
    (a-1)*k ≤ (a-p)*T := by
  have h1 : 19*a ≤ 30*(a-p) := by omega
  have h2 : 551*(a*b) ≤ 3000*((a-p)*T) := calc
    551*(a*b) = (19*a)*(29*b) := by ring
    _ ≤ (30*(a-p))*(100*T) := Nat.mul_le_mul h1 hT
    _ = 3000*((a-p)*T) := by ring
  have h3 : 100*(a*k) ≤ 11*(a*b) := calc
    100*(a*k) = a*(100*k) := by ring
    _ ≤ a*(11*b) := Nat.mul_le_mul_left a hk
    _ = 11*(a*b) := by ring
  have h4 : a*k ≤ (a-p)*T := by omega
  exact (Nat.mul_le_mul_right k (Nat.sub_le a 1)).trans h4

#print axioms half_width_iff
#print axioms reserve_capacity_scaled
end RectangularH3.HigherSqrtReserve
