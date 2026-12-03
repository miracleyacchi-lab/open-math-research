import Mathlib

/-! Arithmetic consequences of the primitive Pluecker-vector argument.
The geometric congruences are hypotheses here. No conjecture is assumed or proved. -/
namespace FriedlandPluckerDivisibility

theorem gcd_dvd_of_degree (n r u delta : ℕ)
    (h : n ∣ r * u + delta) : Nat.gcd n r ∣ delta := by
  have h₁ : Nat.gcd n r ∣ r * u :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_right n r) u
  have h₂ : Nat.gcd n r ∣ r * u + delta :=
    dvd_trans (Nat.gcd_dvd_left n r) h
  have h₃ := Nat.dvd_sub h₂ h₁
  simpa using h₃

theorem lcm_dvd_defect (a b c r u v w delta : ℕ)
    (ha : a ∣ r * u + delta) (hb : b ∣ r * v + delta)
    (hc : c ∣ r * w + delta) :
    Nat.lcm (Nat.lcm (Nat.gcd a r) (Nat.gcd b r)) (Nat.gcd c r) ∣ delta := by
  exact Nat.lcm_dvd (Nat.lcm_dvd (gcd_dvd_of_degree a r u delta ha)
    (gcd_dvd_of_degree b r v delta hb)) (gcd_dvd_of_degree c r w delta hc)

theorem zero_of_dvd_lt (L delta : ℕ) (hd : L ∣ delta) (hlt : delta < L) :
    delta = 0 := by
  by_contra h
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd)

theorem one_transfer_line (c delta : ℕ) (hd : c ∣ delta)
    (h : delta + 1 ≤ c) : delta = 0 := by
  apply zero_of_dvd_lt c delta hd
  omega

theorem one_transfer_pair (c delta : ℕ) (hd : 2*c ∣ delta)
    (h : delta + 1 ≤ 2*c) : delta = 0 := by
  apply zero_of_dvd_lt (2*c) delta hd
  omega

theorem double_group_budget (a b r c : ℤ) (h : r = 2*c) :
    r*(a+b+c-2)-a*b*c = c*(r-(a-2)*(b-2)) := by
  rw [h]
  ring

end FriedlandPluckerDivisibility
