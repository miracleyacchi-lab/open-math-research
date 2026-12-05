import Mathlib

namespace ResearchVerification.Erdos1052

/-- Local signed-carry triangle inequality. -/
theorem carryWidth_local (b c u v : ℤ) (hb : 0 ≤ b)
    (h : c + u = b * v) : b * |v| ≤ |c| + |u| := by
  have hh := abs_add_le c u
  rw [h, abs_mul, abs_of_nonneg hb] at hh
  exact hh

/-- The signed-carry budget telescopes, without any sign condition on the carries. -/
theorem carryWidth_chain (b c t : ℕ → ℤ) (m : ℕ)
    (hb : ∀ i < m, 0 ≤ b i)
    (hc : ∀ i < m, c i + t i = b i * t (i+1)) :
    (∑ i ∈ Finset.range m, (b i - 1) * |t (i+1)|) + |t m|
      ≤ (∑ i ∈ Finset.range m, |c i|) + |t 0| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp := ih (fun i hi => hb i (by omega)) (fun i hi => hc i (by omega))
    have hs := carryWidth_local (b m) (c m) (t m) (t (m+1))
      (hb m (by omega)) (hc m (by omega))
    simp only [Finset.sum_range_succ]
    have hm : (b m - 1) * |t (m+1)| = b m * |t (m+1)| - |t (m+1)| := by ring
    rw [hm]
    linarith

end ResearchVerification.Erdos1052
