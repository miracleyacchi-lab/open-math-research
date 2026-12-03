import Mathlib

/-! Supplementary candidate lemmas for the conditional odd-e 1951 branch.
No claim that this file formalizes the full sieve or the mandatory support.
The pinned Lean kernel has not been run on this file. -/
namespace Erdos1052ModularTail

/-- Any proper divisor rules out a candidate prime. -/
theorem sieve_reject (p r : ℕ) (hr : 1 < r) (hrp : r < p)
    (hd : r ∣ p) : ¬ Nat.Prime p := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · omega
  · omega

/-- Once q appears in the ordinary support, a supplier cannot contain q twice. -/
theorem multiplier_not_dvd (p q k : ℕ)
    (h : p + 1 = 2 * q * k) (hno : ¬ q^2 ∣ p+1) : ¬ q ∣ k := by
  rintro ⟨t, ht⟩
  apply hno
  refine ⟨2*t, ?_⟩
  rw [h, ht]
  ring

/-- The telescoping path contribution is bounded by a reciprocal smooth number. -/
theorem smooth_tail_term_bound (N m : ℚ) (hN : 0 < N) (hm : N+2 ≤ m) :
    2/(m-2) ≤ (2*(N+2)/N)/m := by
  have hm0 : 0 < m := by linarith
  have hm2 : 0 < m-2 := by linarith
  apply (div_le_div_iff₀ hm2 hm0).2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hN).2
  nlinarith

/-- The finite rational number produced by the modular-tail audit is < 1.249e-6.
This only checks the numerical comparison, not the enumeration or infinite sum. -/
theorem recorded_tail_comparison :
    (1757162207556523887815180876876418517096989997552013349701058137 : ℚ) /
    1407374883553280000000000000000000000000000000000000000000000000000000
    < 1249 / 1000000000 := by norm_num

/-- Convert the surviving-core valuation weight into a lower bound on a. -/
theorem vtwo_ge_146_of_weight (a total : ℕ)
    (hmod : a % 4 = 2) (hbal : a+1 = 1+total) (hw : 143 ≤ total) :
    146 ≤ a := by omega

#print axioms sieve_reject
#print axioms multiplier_not_dvd
#print axioms smooth_tail_term_bound
#print axioms recorded_tail_comparison
#print axioms vtwo_ge_146_of_weight
end Erdos1052ModularTail
