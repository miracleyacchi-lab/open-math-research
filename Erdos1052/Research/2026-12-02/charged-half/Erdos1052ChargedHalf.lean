import Mathlib

/-! Elementary arithmetic candidates only; not yet compiled. -/
namespace Erdos1052ChargedHalf

theorem charge_step {z : ℕ} (hz : z % 25 = 19) : 25 ∣ z + 6 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

theorem bad_mod_three (D p x z : ZMod 3)
    (he : D * p + x = z + D) (hp : p = 1) (hx : x = 0) (hz : z ≠ 0) : False := by
  have he' : 0 + D = z + D := by simpa [hp, hx] using he
  exact hz (add_right_cancel he').symm

#print axioms charge_step
#print axioms bad_mod_three
end Erdos1052ChargedHalf
