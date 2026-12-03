import Mathlib

namespace ResearchVerification

open scoped BigOperators

/-- Two lanes without a full unit cannot both use a strict majority of a group. -/
theorem mixedMarkTwoLanes (m k x y : ℕ)
    (hbig : 2 * k < m) (hx : m ≤ x + k) (hy : m ≤ y + k)
    (hdisjoint : x + y ≤ m) : False := by
  omega

/-- Lower bound on outgoing dummy counts contradicts the source budget. -/
theorem mixedMarkBudgetObstruction (H s a b m h D : ℤ)
    (hs : s = a + b - 2) (hlarge : s < H)
    (hneed : H - h - (a - 2) - m ≤ D)
    (hbudget : D ≤ b - m - h) : False := by
  linarith

/-- Summation of individual group bounds. -/
theorem mixedMarkTotalBound {ι : Type*} (I : Finset ι) (m : ι → ℕ) (k : ℕ)
    (h : ∀ i ∈ I, m i ≤ 2 * k) :
    (∑ i ∈ I, m i) ≤ I.card * (2 * k) := by
  classical
  calc
    (∑ i ∈ I, m i) ≤ ∑ _i ∈ I, 2 * k := Finset.sum_le_sum h
    _ = I.card * (2 * k) := by simp

/-- The mixed group's outgoing budget equals the number of dummies. -/
theorem mixedMarkOutgoing (a p L m h : ℤ) :
    p * L - h - m - (a - 2) - L =
      ((p - 1) * L - a + 2) - m - h := by
  ring

/-- Exact global dimension budget for the mixed family. -/
theorem mixedMarkFamilyPerfect (a : ℤ) :
    a * (2 * a + 2) * (a * (2 * a - 3)) =
      ((a + 1) * (2 * a - 3)) *
        (a + (2 * a + 2) + a * (2 * a - 3) - 2) := by
  ring

/-- Critical boundary difference for that family. -/
theorem mixedMarkFamilyCritical (a : ℤ) :
    (a - 1) * (2 * a + 1) - a * (2 * a - 3) = 2 * a - 1 := by
  ring

end ResearchVerification
