import Mathlib

/-! Auxiliary arithmetic candidates for the cyclotomic packet grouping argument.
These do not declare or prove the original H2. -/
namespace Erdos1052CyclotomicCharge

/-- A separated normalized factor cannot lie below one. -/
theorem normalized_factor_above (delta g : ℚ) (hg : 0 < g)
    (hclose : 1 - g / 4 ≤ delta) (hgap : g ≤ |delta - 1|) :
    1 + g ≤ delta := by
  by_cases h : delta ≤ 1
  · rw [abs_of_nonpos (by linarith : delta - 1 ≤ 0)] at hgap
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ delta - 1)] at hgap
    linarith

/-- Once the normalized numerator is above one, the packet ratio has a
uniform positive gap. The hypotheses on N are furnished by the odd-divisor
cyclotomic normalization in the paper proof. -/
theorem packet_ratio_gap (delta N F g : ℚ) (hg : 0 < g) (hg1 : g < 1)
    (hF : 0 ≤ F) (hN : N * (1 - g / 4) ≤ 1)
    (hdelta : 1 + g ≤ delta) (heq : F * N = delta) :
    1 + g / 2 < F := by
  have hmul : (1 + g) * (1 - g / 4) ≤ delta * (1 - g / 4) :=
    mul_le_mul_of_nonneg_right hdelta (by linarith)
  have hFmul : delta * (1 - g / 4) ≤ F := by
    calc
      delta * (1 - g / 4) = F * (N * (1 - g / 4)) := by rw [← heq]; ring
      _ ≤ F * 1 := mul_le_mul_of_nonneg_left hN hF
      _ = F := mul_one F
  have hstrict : 1 + g / 2 < (1 + g) * (1 - g / 4) := by
    have hpos : 0 < g * (1 - g) := mul_pos hg (by linarith)
    nlinarith
  exact lt_of_lt_of_le hstrict (le_trans hmul hFmul)

/-- Elementary Bernoulli inequality used to bound the number of disjoint
positive-charge groups. -/
theorem bernoulli_nat (c : ℚ) (hc : 0 ≤ c) (n : ℕ) :
    1 + (n : ℚ) * c ≤ (1 + c)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+c by linarith)
    rw [pow_succ]
    push_cast
    have hnonneg : 0 ≤ (n : ℚ) * c * c :=
      mul_nonneg (mul_nonneg (by positivity) hc) hc
    nlinarith

/-- The two groups of packets contribute at most their cardinality times
 their respective caps. -/
theorem combine_group_caps (z lo hi W : ℕ)
    (h : z ≤ W * lo + (2*W)*hi) :
    z ≤ W * (lo + 2*hi) := by
  calc
    z ≤ W*lo + (2*W)*hi := h
    _ = W*(lo+2*hi) := by ring

/-- Pure positive-sign packets above the threshold are incompatible with the
mandatory five-source ratio. This is only the rational final step. -/
theorem positive_packet_conflict (f g N : ℚ) (hN : 0 < N)
    (hNcap : N < 320/313) (hf : 2 ≤ f*N)
    (hg : 320/313 ≤ g) (hbal : f*g < 2) : False := by
  have hfpos : 0 < f := by
    by_contra! hh
    have hnonpos : f*N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hh hN.le
    linarith
  have hgt : N < g := lt_of_lt_of_le hNcap hg
  have hm := mul_lt_mul_of_pos_left hgt hfpos
  linarith

/-- The elementary last step of the exponent cap after the Euler-phi bound
and the packet degree estimate have been established. -/
theorem degree_square_cap (a D H W : ℕ) (ha : a ≤ D^2)
    (hD : D ≤ H+3*W+2) : a ≤ (H+3*W+2)^2 := by
  exact ha.trans (by simpa [pow_two] using Nat.mul_le_mul hD hD)

#print axioms normalized_factor_above
#print axioms packet_ratio_gap
#print axioms bernoulli_nat
#print axioms combine_group_caps
#print axioms positive_packet_conflict
#print axioms degree_square_cap
end Erdos1052CyclotomicCharge
