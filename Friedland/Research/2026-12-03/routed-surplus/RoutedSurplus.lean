import Mathlib

/-! Uncompiled helper candidates for the routed-surplus mathematical proof.
No geometric or generic-rank theorem is asserted here. -/

namespace RoutedSurplus

open scoped BigOperators

variable {K : Type*} [Field K]

/-- Exact compatibility equation for a mask row with two marked cells,
allowing any finite number of target groups. -/
theorem weighted_pair {ι : Type*} [Fintype ι]
    (u v H₁ H₂ : ι → K) (G₁ G₂ : K)
    (hH : ∀ i, H₂ i = -H₁ i)
    (hG₁ : G₁ = -(∑ i, u i * H₁ i))
    (hG₂ : G₂ = -(∑ i, v i * H₂ i)) :
    G₁ + G₂ = 0 ↔ (∑ i, (u i - v i) * H₁ i) = 0 := by
  have hh : (∑ i, v i * H₂ i) = -(∑ i, v i * H₁ i) := by
    simp only [hH, mul_neg, Finset.sum_neg_distrib]
  have hformula : G₁ + G₂ = -(∑ i, (u i - v i) * H₁ i) := by
    rw [hG₁, hG₂, hh, neg_neg]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hformula, neg_eq_zero]

/-- The leading-endpoint row is obtained by exact polynomial factorization. -/
theorem normalize_pair (t A B : K) (i j : ℕ) (hij : i ≤ j) :
    t ^ i * A - t ^ j * B = t ^ i * (A - t ^ (j - i) * B) := by
  have hs : i + (j - i) = j := by omega
  have hp : t ^ j = t ^ i * t ^ (j - i) := by
    rw [← pow_add, hs]
  rw [hp]
  ring

theorem specialize_pair (A B : K) (i j : ℕ) (hij : i < j) :
    A - (0 : K) ^ (j - i) * B = A := by
  have hne : j - i ≠ 0 := by omega
  simp [zero_pow hne]

/-- Integer form of the two- and three-point deficit calculations. -/
def raw (a b r m : ℤ) : ℤ := (a - m) * (b - m) - (r - m)

theorem family_raw (a b u L : ℤ)
    (hs : a + b - 2 = 3 * u) (hab : a * b = 7 * (L + u)) :
    raw a b (7 * L) 2 = u + 2 ∧ raw a b (7 * L) 3 = 6 - 2 * u := by
  constructor <;> unfold raw <;> nlinarith [hs, hab]

theorem family_perfect (a b u L : ℤ)
    (hs : a + b - 2 = 3 * u) (hab : a * b = 7 * (L + u)) :
    (7 * L) * (a + b + 3 * L - 2) = a * b * (3 * L) := by
  have hs' : a + b + 3 * L - 2 = 3 * u + 3 * L := by linarith
  rw [hs', hab]
  ring

theorem family_mask_capacity (a b u : ℤ)
    (hs : a + b - 2 = 3 * u) (hu : 6 ≤ u) :
    0 ≤ u - 4 ∧ 0 ≤ u - 2 ∧
    (u - 4) + (u - 2) = 2 * u - 6 ∧
    2 * u - 6 ≤ a + b - 14 := by
  omega

/-- If every block has nonnegative surplus, and total surplus is zero,
then each block has exact budget. -/
theorem closed_budget {ι : Type*} [Fintype ι] (s D : ℕ)
    (M k : ι → ℕ) (hle : ∀ i, k i * D ≤ M i * s)
    (htotal : (∑ i, k i) * D = (∑ i, M i) * s) :
    ∀ i, k i * D = M i * s := by
  classical
  have hsum : (∑ i, k i * D) = (∑ i, M i * s) := by
    simpa only [Finset.sum_mul] using htotal
  intro i
  apply le_antisymm (hle i)
  by_contra! hlt
  have hstrict : (∑ j, k j * D) < (∑ j, M j * s) :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
  exact (ne_of_lt hstrict) hsum

/-- Bezout witnesses for a reduced ratio force the size of a closed block
to be a multiple of the numerator. -/
theorem block_divisible (p q M k u v : ℤ)
    (hbez : p * u + q * v = 1) (hbudget : M * q = k * p) : p ∣ M := by
  refine ⟨M * u + k * v, ?_⟩
  calc
    M = M * 1 := by ring
    _ = M * (p * u + q * v) := by rw [hbez]
    _ = p * (M * u) + (M * q) * v := by ring
    _ = p * (M * u + k * v) := by rw [hbudget]; ring

theorem no_small_block_eleven (M k : ℤ) (hM : 0 < M) (hle : M ≤ 7)
    (hbudget : M * 4 = k * 11) : False := by
  obtain ⟨w, hw⟩ := block_divisible 11 4 M k (-1) 3 (by norm_num) hbudget
  omega

end RoutedSurplus

#print axioms RoutedSurplus.weighted_pair
#print axioms RoutedSurplus.normalize_pair
#print axioms RoutedSurplus.specialize_pair
#print axioms RoutedSurplus.family_raw
#print axioms RoutedSurplus.family_perfect
#print axioms RoutedSurplus.family_mask_capacity
#print axioms RoutedSurplus.closed_budget
#print axioms RoutedSurplus.block_divisible
#print axioms RoutedSurplus.no_small_block_eleven
