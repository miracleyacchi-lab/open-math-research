import Std

namespace Erdos1052.SelfDispersion

/-- The erased integer is a multiple of J, and the row is one more than
a multiple of J. The first possible strict gap is at least J/2. -/
theorem ordinary_gap (J C v : Nat) (_hJ : 2 ≤ J) (up : J*v+1 < J*C) :
    J ≤ 2*(J*C - (J*v+1)) := by
  have positive : v < C := by
    by_cases bad : C ≤ v
    · have := Nat.mul_le_mul_left J bad
      omega
    · omega
  have step : J*(v+1) ≤ J*C := Nat.mul_le_mul_left J positive
  rw [Nat.mul_succ] at step
  omega

theorem ordinary_power_gap (b s t C : Nat) (hb : 2 ≤ b) (hs : 1 ≤ s) (hst : s ≤ t)
    (up : b^t + 1 < b^s*C) : b^s ≤ 2*(b^s*C-(b^t+1)) := by
  have factor : b^s * b^(t-s) = b^t := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hsPow : 2 ≤ b^s := Nat.le_trans hb (by
    simpa using Nat.pow_le_pow_right (show 0 < b by omega) hs)
  have u : b^s * b^(t-s) + 1 < b^s * C := by simpa only [factor] using up
  simpa only [factor] using ordinary_gap (b^s) C (b^(t-s)) hsPow u

/-- The only overdrawn valuation column is binary. For J=2*x and an input
row x+1 with x≥2, the erased product differs by at least J/4. -/
theorem binary_gap (x C : Nat) (hx : 2 ≤ x) (hC : 0 < C) :
    2*x ≤ 4*((2*x)*C-(x+1)) := by
  have step : (2*x)*1 ≤ (2*x)*C := Nat.mul_le_mul_left _ hC
  simp only [Nat.mul_one] at step
  omega

/-- The bound for the first k charges when every prefix obeys
W_j + w_j ≤ T (a uniform remainder may be included in T). -/
theorem prefix_dispersion (W : Nat → Nat) (T : Nat) (init : W 0 = 0)
    (step : ∀ j, 2*W (j+1) ≤ W j +T) (k : Nat) :
    2^k * W k + T ≤ 2^k * T := by
  induction k with
  | zero => simp [init]
  | succ k ih =>
    have h := Nat.mul_le_mul_left (2^k) (step k)
    have leftScale : 2^k*(2*W (k+1)) = 2^(k+1)*W (k+1) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [leftScale, Nat.mul_add] at h
    have rightScale : 2^(k+1)*T = 2^k*T+2^k*T := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.two_mul, Nat.mul_add]
    rw [rightScale]
    omega

#print axioms ordinary_gap
#print axioms ordinary_power_gap
#print axioms binary_gap
#print axioms prefix_dispersion

end Erdos1052.SelfDispersion
