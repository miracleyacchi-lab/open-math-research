import Mathlib

/-! Auxiliary arithmetic for the pruning-block reduction.
This file is a candidate, not the official H2 proof. -/

namespace Erdos1052PruningBlock

open scoped BigOperators

/-- The top term has a margin greater than two over the other forest terms. -/
theorem top_margin (z F T S : ℚ)
    (hz : 0 < z) (hF : 1 ≤ F) (hT : T = (z + 1) * F)
    (hbound : (z + 1) * F < 2 * z)
    (hS : S ≤ T * (F - 1)) : 2 < T - S := by
  have hgap : 2 < (z + 1) * (2 - F) := by nlinarith
  have hmul : 0 ≤ ((z + 1) * (2 - F)) * (F - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have haux : (z + 1) * (2 - F) ≤ T * (2 - F) := by
    rw [hT]
    nlinarith only [hmul]
  linarith [show T * (2 - F) = T - T * (F - 1) by ring]

/-- A zero-sum block containing a dominant term must contain the excluded source term. -/
theorem dominant_inclusion {ι : Type*} [DecidableEq ι]
    (B R : Finset ι) (f : ι → ℚ) (top source : ι)
    (htop : top ∈ B)
    (hcover : source ∉ B → B.erase top ⊆ R)
    (hz : ∑ i ∈ B, f i = 0)
    (hdom : ∑ i ∈ R, |f i| < f top) : source ∈ B := by
  by_contra hs
  have hlow : (∑ i ∈ B.erase top, -|f i|) ≤ ∑ i ∈ B.erase top, f i :=
    Finset.sum_le_sum (fun i _ => neg_abs_le (f i))
  rw [Finset.sum_neg_distrib] at hlow
  have hsub : (∑ i ∈ B.erase top, |f i|) ≤ ∑ i ∈ R, |f i| :=
    Finset.sum_le_sum_of_subset_of_nonneg (hcover hs) (fun i _ _ => abs_nonneg (f i))
  have hsplit : (∑ i ∈ B.erase top, f i) + f top = ∑ i ∈ B, f i :=
    Finset.sum_erase_add _ _ htop
  linarith

/-- If the forest terms share a divisor absent from the exponential term,
its block cannot omit the constant term. -/
theorem constant_forced (m z s eps : ℤ)
    (hbit : eps = 0 ∨ eps = 1) (hm : m ∣ s)
    (hnot : ¬ m ∣ z) (heq : s = z + eps) : eps = 1 := by
  rcases hbit with h | h
  · exfalso
    apply hnot
    have hs : s = z := by omega
    rwa [hs] at hm
  · exact h

/-- The elementary quantitative implication used for the retained-3 anchor. -/
theorem omitted_mass_bound (r M d : ℚ)
    (hr : r ≤ M) (hM : 0 < M) (hd : 0 < d)
    (hratio : d ≤ 1 / M) : d * r ≤ 1 := by
  have h1 : d * M ≤ 1 := (le_div_iff₀ hM).mp hratio
  exact le_trans (mul_le_mul_of_nonneg_left hr (le_of_lt hd)) h1

/-- Source factor and exponent cannot occur alone in a divisible sum. -/
theorem finite_sum_constant_forced {ι : Type*}
    (B : Finset ι) (f : ι → ℤ) (m z eps : ℤ)
    (hbit : eps = 0 ∨ eps = 1)
    (hdvd : ∀ i ∈ B, m ∣ f i)
    (hnot : ¬ m ∣ z) (heq : (∑ i ∈ B, f i) = z + eps) : eps = 1 := by
  apply constant_forced m z (∑ i ∈ B, f i) eps hbit _ hnot heq
  exact Finset.dvd_sum hdvd

end Erdos1052PruningBlock

#print axioms Erdos1052PruningBlock.top_margin
#print axioms Erdos1052PruningBlock.dominant_inclusion
#print axioms Erdos1052PruningBlock.constant_forced
#print axioms Erdos1052PruningBlock.omitted_mass_bound
#print axioms Erdos1052PruningBlock.finite_sum_constant_forced
