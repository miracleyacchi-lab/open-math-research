import Mathlib

namespace Erdos1052ValuationSkeleton

/-- A list of exponents consumed by the threshold scan. -/
def scanOK (L s : ℕ) : List ℕ → Prop
  | [] => True
  | x :: xs => x < s + L ∧ scanOK L (s + x) xs

/-- Every consumed exponent can at most double the threshold. -/
theorem scan_bound (L s : ℕ) (xs : List ℕ)
    (h : scanOK L s xs) : s + xs.sum + L ≤ 2 ^ xs.length * (s + L) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
      change x < s + L ∧ scanOK L (s + x) xs at h
      have hb : s + x + L ≤ 2 * (s + L) := by omega
      calc
        s + (x :: xs).sum + L = (s + x) + xs.sum + L := by
          simp [Nat.add_assoc]
        _ ≤ 2 ^ xs.length * ((s + x) + L) := ih (s + x) h.2
        _ ≤ 2 ^ xs.length * (2 * (s + L)) := Nat.mul_le_mul_left _ hb
        _ = 2 ^ (x :: xs).length * (s + L) := by
          simp [pow_succ, Nat.mul_assoc]

/-- The scan stops at a first gap, or consumes the whole list. -/
theorem scan_cut (L s : ℕ) (xs : List ℕ) :
    ∃ pre rest : List ℕ, xs = pre ++ rest ∧ scanOK L s pre ∧
      (rest = [] ∨ ∃ x tail, rest = x :: tail ∧ s + pre.sum + L ≤ x) := by
  induction xs generalizing s with
  | nil => exact ⟨[], [], rfl, trivial, Or.inl rfl⟩
  | cons x xs ih =>
      by_cases hx : x < s + L
      · obtain ⟨pre, rest, he, hp, hr⟩ := ih (s + x)
        refine ⟨x :: pre, rest, ?_, ?_, ?_⟩
        · simp only [List.cons_append]; rw [he]
        · exact ⟨hx, hp⟩
        · rcases hr with hr | ⟨y, tail, hr, hgap⟩
          · exact Or.inl hr
          · refine Or.inr ⟨y, tail, hr, ?_⟩
            simpa [Nat.add_assoc] using hgap
      · refine ⟨[], x :: xs, rfl, trivial, Or.inr ⟨x, xs, rfl, ?_⟩⟩
        simp only [List.sum_nil, Nat.add_zero]
        omega

/-- A multiple of a positive modulus strictly between its negative and positive
values must be zero. This is the arithmetic step in the truncation argument. -/
theorem small_multiple_zero (m z : ℤ) (hm : 0 < m) (hd : m ∣ z)
    (hlo : -m < z) (hhi : z < m) : z = 0 := by
  obtain ⟨q, hq⟩ := hd
  by_cases hz : q = 0
  · simp [hq, hz]
  · have hs : q ≤ -1 ∨ 1 ≤ q := by omega
    rcases hs with hn | hp
    · have hmul : m * q ≤ m * (-1) := mul_le_mul_of_nonneg_left hn (le_of_lt hm)
      rw [hq] at hlo
      linarith
    · have hmul : m * 1 ≤ m * q := mul_le_mul_of_nonneg_left hp (le_of_lt hm)
      rw [hq] at hhi
      linarith

/-- Exact child 3 prevents a collapsed root from equalling +1. -/
theorem anchor_three (m : ℤ) : 6 * m - 1 ≠ 1 := by omega

/-- An arbitrary collapsed ordinary root that evaluates to +1 has
multiplier 2 whenever its child product is a nonzero odd integer. The
power-factor and forest integration are not part of this declaration. -/
theorem collapsed_multiplier (m z : ℤ) (hm : 2 ≤ m)
    (he : m * z - 1 = 1) : m = 2 ∧ z = 1 := by
  have hz : 0 < z := by
    by_contra h
    have hz' : z ≤ 0 := le_of_not_gt h
    have hmul : m * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hz'
    linarith
  have hz1 : 1 ≤ z := by omega
  have hmul : m * 1 ≤ m * z := mul_le_mul_of_nonneg_left hz1 (by omega)
  have hm2 : m = 2 := by linarith
  subst m
  constructor
  · rfl
  · omega

#print axioms scan_bound
#print axioms scan_cut
#print axioms small_multiple_zero
#print axioms anchor_three
#print axioms collapsed_multiplier

end Erdos1052ValuationSkeleton
