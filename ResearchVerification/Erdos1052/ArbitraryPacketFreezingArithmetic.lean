import Mathlib

namespace ResearchVerification.Erdos1052.ArbitraryPacketFreezingArithmetic

/-- Exact matching after freezing a cut: the ordinary boundary and cross charge
    give a denominator lower bound. The forest/valuation hypotheses are supplied
    by the paper argument, not formalized by this arithmetic lemma. -/
theorem transfer_lt_twice_denominator
    (g t c s w v : ℕ) (hg : 0 < g) (hc : 0 < c) (hv : 0 < v)
    (hws : w ≤ s) (hcut : s * c < 2 * t) (hd : g * t ∣ v) :
    g * w < 2 * v := by
  have hsc : s ≤ s * c := by
    calc
      s = s * 1 := by simp
      _ ≤ s * c := Nat.mul_le_mul_left s (by omega)
  have hgt : g * t ≤ v := Nat.le_of_dvd hv hd
  calc
    g * w < g * (2 * t) :=
      mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_trans hws hsc) hcut) hg
    _ = 2 * (g * t) := by ring
    _ ≤ 2 * v := Nat.mul_le_mul_left 2 hgt

#print axioms transfer_lt_twice_denominator

end ResearchVerification.Erdos1052.ArbitraryPacketFreezingArithmetic
