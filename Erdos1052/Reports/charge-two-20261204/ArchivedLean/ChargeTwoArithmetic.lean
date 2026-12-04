import Mathlib

/-! Arithmetic supplements for the charge-two exclusion.
These are candidate declarations; compilation in the pinned environment is still required.
They do not state or prove the original H2 or the full forest bridge. -/
namespace ResearchVerification.ChargeTwoArithmetic

/-- A weighted bound for the abundance cap of a leaf. -/
theorem leaf_ratio_bound (p h : ℚ) (hp : 1 < p)
    (hh : 594 ≤ h * (p - 1)) :
    (p + 1) / (p - 1) ≤ 1 + h / 297 := by
  apply (div_le_iff₀ (sub_pos.mpr hp)).2
  nlinarith

/-- Bernoulli's inequality in the form needed by the weighted path cap. -/
theorem bernoulli_rat (x : ℚ) (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℚ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    calc
      1 + ((n : ℚ) + 1) * x ≤ (1 + (n : ℚ) * x) * (1 + x) := by
        have h := mul_nonneg (show (0 : ℚ) ≤ (n : ℚ) by positivity) (sq_nonneg x)
        nlinarith
      _ ≤ (1 + x) ^ n * (1 + x) :=
        mul_le_mul_of_nonneg_right ih (by linarith)

theorem charge_six_valuation : (2 : ℕ)^13 < 5^6 ∧ (5 : ℕ)^6 < 2^14 := by
  norm_num

theorem charge_six_leaf_cut : (80128 / 78125 : ℚ) < 38 / 37 := by
  norm_num

theorem charge_six_weighted_gap :
    (298 / 297 : ℚ)^7 < (80128 / 78125 : ℚ) / (1 + 1 / (5 : ℚ)^41) := by
  norm_num

theorem charge_two_packet_high (f : ℚ) (hf : 0 < f) (hf' : f ≤ 63 / 62) :
    (3 / 2 : ℚ) < (25 / 16 : ℚ) / f := by
  apply (lt_div_iff₀ hf).2
  linarith

theorem two_large_packets (x y : ℚ) (hx : (3 / 2 : ℚ) < x)
    (hy : (3 / 2 : ℚ) < y) : 2 < x * y := by
  have h := mul_pos (show 0 < x - 3 / 2 by linarith)
    (show 0 < y - 3 / 2 by linarith)
  nlinarith

theorem odd_packet_three_conflict : (2 : ℚ) < (4 / 3 : ℚ) * (7 / 6 : ℚ)^3 := by
  norm_num

theorem odd_pair_pure_conflict : (2 : ℚ) < (4 / 3 : ℚ) * (7 / 6 : ℚ)^2 * (4 / 3 : ℚ) := by
  norm_num

theorem even_pair_charge_two_conflict : (2 : ℚ) < (16 / 13 : ℚ) * (3 / 2 : ℚ) * (5 / 4 : ℚ) := by
  norm_num

end ResearchVerification.ChargeTwoArithmetic

#print axioms ResearchVerification.ChargeTwoArithmetic.leaf_ratio_bound
#print axioms ResearchVerification.ChargeTwoArithmetic.bernoulli_rat
#print axioms ResearchVerification.ChargeTwoArithmetic.charge_six_valuation
#print axioms ResearchVerification.ChargeTwoArithmetic.charge_six_leaf_cut
#print axioms ResearchVerification.ChargeTwoArithmetic.charge_six_weighted_gap
#print axioms ResearchVerification.ChargeTwoArithmetic.charge_two_packet_high
#print axioms ResearchVerification.ChargeTwoArithmetic.two_large_packets
#print axioms ResearchVerification.ChargeTwoArithmetic.odd_packet_three_conflict
#print axioms ResearchVerification.ChargeTwoArithmetic.odd_pair_pure_conflict
#print axioms ResearchVerification.ChargeTwoArithmetic.even_pair_charge_two_conflict
