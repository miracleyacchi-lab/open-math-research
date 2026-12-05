import Mathlib

open scoped BigOperators

namespace ResearchVerification.Friedland

/-- Subtract the two primitive-degree center congruences. -/
theorem mixedLatticeBudgetCongruence (n t D E delta D' E' delta' : ℤ)
    (h0 : n ∣ t * D + E + delta)
    (h1 : n ∣ t * D' + E' + delta') :
    n ∣ t * (D - D') + (E - E') + (delta - delta') := by
  obtain ⟨k, hk⟩ := h0
  obtain ⟨l, hl⟩ := h1
  refine ⟨k - l, ?_⟩
  calc
    t * (D - D') + (E - E') + (delta - delta') =
        (t * D + E + delta) - (t * D' + E' + delta') := by ring
    _ = n * k - n * l := by rw [hk, hl]
    _ = n * (k - l) := by ring

/-- Every valid linear support inequality for individual costs passes to the total budget. -/
theorem mixedLatticeBudgetWeightedSum {ι : Type*} (s : Finset ι)
    (gain oldCost newCost : ι → ℤ) (A B C D E : ℤ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hstep : ∀ i ∈ s, C * gain i ≤ A * oldCost i + B * newCost i)
    (hOld : (∑ i ∈ s, oldCost i) ≤ D)
    (hNew : (∑ i ∈ s, newCost i) ≤ E) :
    C * (∑ i ∈ s, gain i) ≤ A * D + B * E := by
  calc
    C * (∑ i ∈ s, gain i) = ∑ i ∈ s, C * gain i := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ s, (A * oldCost i + B * newCost i) := Finset.sum_le_sum hstep
    _ = A * (∑ i ∈ s, oldCost i) + B * (∑ i ∈ s, newCost i) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ A * D + B * E := add_le_add (mul_le_mul_of_nonneg_left hOld hA)
        (mul_le_mul_of_nonneg_left hNew hB)

end ResearchVerification.Friedland
