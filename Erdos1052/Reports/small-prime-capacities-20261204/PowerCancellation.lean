import Std

namespace Erdos1052.PowerCancellation

private theorem oneRemainsOne (x n m : Nat) (hm : 1 < m) (hx : x % m = 1) :
    x^n % m = 1 := by
  rw [Nat.pow_mod, hx, Nat.one_pow, Nat.mod_eq_of_lt hm]

/-- Raising a residue to z preserves the test that it equals one
    whenever z has a multiplicative inverse modulo a period of that residue.
    The modulus can in particular be an arbitrary odd prime power. -/
theorem cancelUnitPower (x m period z k l : Nat) (hm : 1<m)
    (periodic : x^period % m = 1) (inverse : z*k=period*l+1) :
    x^z % m = 1 ↔ x % m = 1 := by
  constructor
  · intro hz
    have left : x^(z*k) % m = 1 := by
      rw [Nat.pow_mul]
      exact oneRemainsOne (x^z) k m hm hz
    have right : x^(period*l) % m = 1 := by
      rw [Nat.pow_mul]
      exact oneRemainsOne (x^period) l m hm periodic
    rw [inverse,Nat.pow_succ,Nat.mul_mod,right,Nat.one_mul,Nat.mod_mod] at left
    exact left
  · exact oneRemainsOne x z m hm

/-- In the padding construction exactly all added dyadic costs are accounted
    for, and more filler bases are available than the costs of the first set. -/
theorem paddingCount (a₀ H z : Nat) (large : 2*(a₀+H) < a₀*z) :
    (a₀+H+(a₀*z-a₀-H)=a₀*z) ∧ H < a₀*z-a₀-H := by omega

#print axioms cancelUnitPower
#print axioms paddingCount
end Erdos1052.PowerCancellation
