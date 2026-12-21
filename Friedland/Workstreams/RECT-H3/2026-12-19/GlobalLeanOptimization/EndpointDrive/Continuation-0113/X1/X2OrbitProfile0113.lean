import Mathlib.Data.Nat.Basic

namespace RectangularH3.X1

/-- Counting labels is sound only after transport on the same parameter
space and simultaneous attainment on one point; this is the exact logical
interface for the permutation/nonzero-minor step in V24 X.2. -/
theorem rank_eq_of_same_counts_at_common_max0113 {P S C : Type*}
    (r : P → S → ℕ) (counts : S → C) (p₀ : P)
    (hmax : ∀ p s, r p s ≤ r p₀ s)
    (htransport : ∀ s t, counts s = counts t → ∀ p, ∃ q, r q t = r p s)
    {s t : S} (h : counts s = counts t) : r p₀ s = r p₀ t := by
  apply Nat.le_antisymm
  · obtain ⟨q,hq⟩ := htransport s t h p₀
    rw [← hq]
    exact hmax q t
  · obtain ⟨q,hq⟩ := htransport t s h.symm p₀
    rw [← hq]
    exact hmax q s

/-- A bounded family of basic labels inherits the Hall/Rado dimension
inequality from the low envelope, including the δ-point restriction case. -/
theorem hall_rank_from_envelope0113 (δ n r : ℕ)
    (hsize : n ≤ δ) (hrank : min δ n ≤ r) : n ≤ r := by
  rwa [min_eq_right hsize] at hrank

end RectangularH3.X1
#print axioms RectangularH3.X1.rank_eq_of_same_counts_at_common_max0113
#print axioms RectangularH3.X1.hall_rank_from_envelope0113
