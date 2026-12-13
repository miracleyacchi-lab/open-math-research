import Mathlib

/-! Arithmetic in cdf0c916 §3: balanced interval counts and the
original gcd threshold. Independent of the cyclic determinant module. -/
namespace ResearchVerification.Friedland.RectH2.FourierDensity
open scoped BigOperators

/-- Ceiling of a nonnegative rational with positive denominator. -/
def ceilCount (x A : ℕ) : ℕ := x / A + if x % A = 0 then 0 else 1

/-- The exact threshold used by the preceding/following interval argument. -/
theorem floor_add_ge_ceil (A u m ell : ℕ) (hA : 0 < A)
    (hm : A - Nat.gcd A u ≤ m * u) :
    ceilCount (ell * u) A ≤ (ell + m) * u / A := by
  let x := ell * u
  let g := Nat.gcd A u
  have hgA : g ∣ A := Nat.gcd_dvd_left A u
  have hgu : g ∣ u := Nat.gcd_dvd_right A u
  have hgx : g ∣ x := dvd_mul_of_dvd_right hgu ell
  have hgq : g ∣ A * (x / A) := dvd_mul_of_dvd_left hgA _
  have hsplit : A * (x / A) + x % A = x := Nat.div_add_mod x A
  have hgr : g ∣ x % A := by
    have h := Nat.dvd_sub hgx hgq
    rwa [show x - A * (x / A) = x % A by omega] at h
  have hg_le : g ≤ A := Nat.le_of_dvd hA hgA
  have hthreshold : A - g ≤ m * u := hm
  change ceilCount x A ≤ (ell + m) * u / A
  apply (Nat.le_div_iff_mul_le hA).2
  have hmul : (ell + m) * u = x + m * u := by
    dsimp [x]
    ring
  unfold ceilCount
  by_cases hr : x % A = 0
  · simp only [hr, if_true, add_zero]
    rw [hmul, mul_comm (x / A) A]
    omega
  · have hg_r : g ≤ x % A := Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hgr
    simp only [hr, if_false]
    rw [hmul, show (x / A + 1) * A = A * (x / A) + A by ring]
    omega

/-- A translated balanced interval contains either the floor or the
ceiling of its length times the density. -/
theorem balanced_interval (A u s ell : ℕ) (hA : 0 < A) :
    ell * u / A ≤ (s + ell) * u / A - s * u / A ∧
    (s + ell) * u / A - s * u / A ≤ ceilCount (ell * u) A := by
  let x := s * u
  let y := ell * u
  have hx : A * (x / A) + x % A = x := Nat.div_add_mod x A
  have hy : A * (y / A) + y % A = y := Nat.div_add_mod y A
  have hxr := Nat.mod_lt x hA
  have hyr := Nat.mod_lt y hA
  have hl : x / A + y / A ≤ (x + y) / A := by
    apply (Nat.le_div_iff_mul_le hA).2
    rw [show (x / A + y / A) * A = A * (x / A) + A * (y / A) by ring]
    omega
  have hh : (x + y) / A ≤ x / A + ceilCount y A := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hA).2
    unfold ceilCount
    by_cases hr : y % A = 0
    · simp only [hr, if_true, add_zero]
      change x + y < (x / A + y / A + 1) * A
      rw [show (x / A + y / A + 1) * A = A * (x / A) + A * (y / A) + A by ring]
      omega
    · simp only [hr, if_false]
      change x + y < (x / A + (y / A + 1) + 1) * A
      rw [show (x / A + (y / A + 1) + 1) * A =
        A * (x / A) + A * (y / A) + A + A by ring]
      omega
  have he : (s + ell) * u = x + y := by
    dsimp [x, y]
    ring
  rw [he]
  change y / A ≤ (x + y) / A - x / A ∧
    (x + y) / A - x / A ≤ ceilCount y A
  omega

/-- The indicator sum telescopes to the interval count; this connects
balanced_interval to the actual discrete vertex set. -/
theorem indicator_sum (A u s ell : ℕ) :
    (∑ i ∈ Finset.range ell,
      (((s + i + 1) * u / A : ℕ) - (s + i) * u / A)) =
      (s + ell) * u / A - s * u / A := by
  induction ell with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    change ((s + n) * u / A - s * u / A) +
      ((s + n + 1) * u / A - (s + n) * u / A) =
      (s + (n + 1)) * u / A - s * u / A
    rw [← Nat.add_assoc s n 1]
    have h₀ : s * u / A ≤ (s + n) * u / A :=
      Nat.div_le_div_right (Nat.mul_le_mul_right u (by omega))
    have h₁ : (s + n) * u / A ≤ (s + n + 1) * u / A :=
      Nat.div_le_div_right (Nat.mul_le_mul_right u (by omega))
    omega

#print axioms floor_add_ge_ceil
#print axioms balanced_interval
#print axioms indicator_sum
end ResearchVerification.Friedland.RectH2.FourierDensity
