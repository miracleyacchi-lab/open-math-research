import Mathlib

namespace ResearchVerification.Friedland

/-- Arithmetic consequence of the geometric mixed-slice transfer and degree cap. -/
theorem mixedSlicePairBudget (n delta0 g lambda E : ℤ)
    (hn : 2 ≤ n) (hE : E ≤ g - lambda)
    (hcap : delta0 - g ≤ (n - 2) * E) :
    delta0 ≤ (n - 1) * g - (n - 2) * lambda := by
  have hh := mul_le_mul_of_nonneg_left hE (sub_nonneg.mpr hn)
  calc
    delta0 = (delta0 - g) + g := by ring
    _ ≤ (n - 2) * E + g := by simpa [add_comm] using (add_le_add_right hcap g)
    _ ≤ (n - 2) * (g - lambda) + g := by simpa [add_comm] using (add_le_add_right hh g)
    _ = (n - 1) * g - (n - 2) * lambda := by ring

/-- Difference of the old and mixed primitive exterior center congruences. -/
theorem mixedSliceDegreeDifference (t old current extra delta gain n : ℤ)
    (h1 : n ∣ t * old + delta)
    (h2 : n ∣ t * current + extra + delta - gain) :
    n ∣ extra - gain - t * (old - current) := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  refine ⟨l - k, ?_⟩
  calc
    extra - gain - t * (old - current) =
        (t * current + extra + delta - gain) - (t * old + delta) := by ring
    _ = n * l - n * k := by rw [hl, hk]
    _ = n * (l - k) := by ring

end ResearchVerification.Friedland
