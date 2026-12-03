import Mathlib

/-!
Offline auxiliary candidate. No Lean compilation was available in the producing
session. This file is not the original Friedland theorem, and does not formalize
its algebraic-geometric dependencies. Do not report it as kernel accepted.
-/
namespace FriedlandIncrementProjection

/-- Integer budget inequality used in the largest-axis exclusion. -/
theorem largest_axis_budget (a b t : ℤ)
    (ha : 4 ≤ a) (hab : a ≤ b) (ht : 2 ≤ t) (hta : t < a) :
    3*t-1 ≤ (t-1)*(a+b-2-t+1) := by
  by_cases h : t = 2
  · subst t
    nlinarith
  · have ht3 : 3 ≤ t := by omega
    have hs : 2*t ≤ a+b-2 := by omega
    have h1 := mul_nonneg (show 0 ≤ t-1 by omega)
      (show 0 ≤ a+b-2-2*t by omega)
    have h2 := mul_nonneg (show 0 ≤ t by omega) (show 0 ≤ t-3 by omega)
    nlinarith

/-- The critical interior forces the integer ceil surplus to be at least two. -/
theorem interior_surplus (a b c t e : ℤ)
    (ha : 4 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c < (a-1)*(b-1)) (ht : 1 ≤ t)
    (he : e = (a-1)*(b-1)+1-c)
    (hceil : c*e ≤ t*(a+b+c-2)) : 2 ≤ t := by
  have hcpos : 0 < c := by omega
  have hs : a+b-2 < 2*c := by omega
  have he2 : 2 ≤ e := by omega
  by_contra hn
  have ht1 : t = 1 := by omega
  have h1 : c*e ≤ a+b+c-2 := by simpa [ht1] using hceil
  have he_le : e ≤ 2 := by
    by_contra h
    have hn3 : 0 ≤ e-3 := by omega
    have hp := mul_nonneg (le_of_lt hcpos) hn3
    nlinarith
  have he_eq : e = 2 := by omega
  have hc_le : c ≤ a+b-2 := by nlinarith [h1]
  have hp := mul_nonneg (show 0 ≤ a-4 by omega) (show 0 ≤ b-2 by omega)
  have hbnd : 4 ≤ (a-2)*(b-2) := by nlinarith
  nlinarith

/-- Strict upper bound for the remaining integer budget. -/
theorem surplus_lt_three (a b c t e : ℤ)
    (hc : 0 < c) (ht : 0 < t) (hs : a+b-2 < 2*c)
    (hceil : c*e ≤ t*(a+b+c-2)) : e ≤ 3*t-1 := by
  by_contra hn
  have h1 := mul_pos ht (show 0 < 2*c-(a+b-2) by omega)
  have h2 := mul_nonneg (le_of_lt hc) (show 0 ≤ e-3*t by omega)
  nlinarith

/-- The actual scalar inequality excluding the largest-axis rank-one flattening
when the residual quotient dimensions are positive. -/
theorem last_axis_exclusion (a b c t e : ℤ)
    (ha : 4 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c < (a-1)*(b-1)) (ht : 1 ≤ t) (hta : t < a)
    (he : e = (a-1)*(b-1)+1-c)
    (hceil : c*e ≤ t*(a+b+c-2)) : (a-t)*(b-t) ≤ c-1 := by
  have htwo := interior_surplus a b c t e ha hab hbc hc ht he hceil
  have hthree := surplus_lt_three a b c t e (by omega) (by omega) (by omega) hceil
  have hb := largest_axis_budget a b t ha hab htwo hta
  nlinarith

/-- Cross-multiplied monotonicity used to compare the three axes. -/
theorem ratio_comparison (u v w R : ℤ)
    (hu : 2 ≤ u) (huv : u ≤ v) (hR : w+1 ≤ R) :
    (v-1)*max 0 (u+w-R) ≤ (u-1)*max 0 (v+w-R) := by
  by_cases h : u+w-R ≤ 0
  · rw [max_eq_left h, mul_zero]
    exact mul_nonneg (by omega) (le_max_left _ _)
  · have hu' : 0 ≤ u+w-R := by omega
    have hv' : 0 ≤ v+w-R := by omega
    rw [max_eq_right hu', max_eq_right hv']
    have hp := mul_nonneg (show 0 ≤ v-u by omega) (show 0 ≤ R-w-1 by omega)
    nlinarith

/-- Formal arithmetic of a backwards strict-increment tail. -/
def tailSum (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tailSum p n + p n

theorem tail_point_lower (p : ℕ → ℕ) (h1 : 4 ≤ p 1)
    (hs : ∀ i : ℕ, 1 ≤ i → p i + 1 ≤ p (i+1)) :
    ∀ i : ℕ, i+4 ≤ p (i+1) := by
  intro i
  induction i with
  | zero => simpa using h1
  | succ i ih =>
    have hstep := hs (i+1) (by omega)
    omega

/-- Twice the tail bound with h=k+2. The hypotheses are the backwards
increment inequalities, not claims that every tensor satisfies them. -/
theorem tail_lower (p : ℕ → ℕ) (h0 : 1 ≤ p 0) (h1 : 4 ≤ p 1)
    (hs : ∀ i : ℕ, 1 ≤ i → p i + 1 ≤ p (i+1)) (k : ℕ) :
    (k+2)*(k+3)+4*(k+1) ≤ 2*tailSum p (k+2) := by
  induction k with
  | zero => simp [tailSum]; omega
  | succ k ih =>
    have hp := tail_point_lower p h1 hs (k+1)
    have hrec : tailSum p (k+1+2) = tailSum p (k+2)+p (k+2) := by
      change tailSum p ((k+2)+1) = _
      rfl
    change (k+1+2)*(k+1+3)+4*(k+1+1) ≤ 2*tailSum p (k+1+2)
    rw [hrec]
    nlinarith

/-- First two cases of the projection budget under the no-rank-one hypothesis,
recorded as the arithmetic implication used by the geometric proof. -/
theorem last_four_arithmetic (k p : ℕ)
    (hk : 1 ≤ k) (h4 : k ≤ 4) (hpk : p ≤ k) (hp : 1 ≤ p)
    (hsmall : p ≤ 3 → k ≤ p) : p = k := by
  by_contra hne
  have hlt : p < k := by omega
  have hp3 : p ≤ 3 := by omega
  have hle := hsmall hp3
  omega

end FriedlandIncrementProjection
