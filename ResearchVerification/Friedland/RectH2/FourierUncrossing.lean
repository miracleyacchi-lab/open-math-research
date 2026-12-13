import Mathlib

/-! Canonical paper 2c864453 §2(a), pinned cdf0c916 §2.
Local arithmetic used by the finite cyclic-order argument.
The integer-indexed shift draft is preserved in the earlier archive. -/
namespace ResearchVerification.Friedland.RectH2.FourierUncrossing

/-- Two crossing lifted edges may be uncrossed without leaving the
original displacement interval. The total displacement is unchanged
and the squared displacement strictly decreases. -/
theorem uncross (x x' y y' m : ℤ)
    (hx : x < x') (hy : y' < y)
    (_h₁ : 0 ≤ y - x) (h₂ : y - x ≤ m)
    (h₃ : 0 ≤ y' - x') (_h₄ : y' - x' ≤ m) :
    (0 ≤ y' - x ∧ y' - x ≤ m) ∧
    (0 ≤ y - x' ∧ y - x' ≤ m) ∧
    (y' - x) + (y - x') = (y - x) + (y' - x') ∧
    (y' - x)^2 + (y - x')^2 < (y - x)^2 + (y' - x')^2 := by
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by ring, ?_⟩
  have hp : 0 < (x' - x) * (y - y') :=
    mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)
  nlinarith only [hp]

/-- Large linear weight encodes the original lexicographic cost,
when the squared costs lie in the prescribed finite bound. -/
theorem weighted_cost_lt (s s' q q' M V : ℤ)
    (hV : M < V) (hq : 0 ≤ q) (hqM : q ≤ M)
    (hq' : 0 ≤ q')
    (h : s < s' ∨ (s = s' ∧ q < q')) :
    V*s + q < V*s' + q' := by
  rcases h with hs | ⟨hs, hqq⟩
  · have hnon : 0 ≤ V := by omega
    have hdiff : 0 ≤ s' - s - 1 := by omega
    have hp : 0 ≤ V * (s' - s - 1) := mul_nonneg hnon hdiff
    nlinarith only [hp, hV, hqM, hq']
  · rw [hs]
    exact add_lt_add_left hqq _

#print axioms uncross
#print axioms weighted_cost_lt
end ResearchVerification.Friedland.RectH2.FourierUncrossing
