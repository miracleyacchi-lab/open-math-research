import Mathlib

namespace ResearchVerification

/-- Scalar step for the plane, line and cell marginals of a perfect grid. -/
theorem perfectMarginalUnique (s t k z m : ℚ)
    (hn : s - 2 ≠ 0) (hk : k * (s + t - 2) = 1)
    (hm : (s - 2) * m + k * t * z = z) : m = k * z := by
  have hz : (s - 2) * (m - k * z) = 0 := by
    calc
      (s - 2) * (m - k * z) =
          ((s - 2) * m + k * t * z - z) - z * (k * (s + t - 2) - 1) := by ring
      _ = 0 := by rw [hm, hk]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)

private theorem noPositiveMultipleBetween (h x q : ℤ)
    (hh : 0 < h) (hx : 0 < x) (hxh : x < h) (heq : x = h * q) : False := by
  by_cases hq : q ≤ 0
  · have hz : h * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le hq
    omega
  · have hq1 : 1 ≤ q := by omega
    have hz : h * 1 ≤ h * q := mul_le_mul_of_nonneg_left hq1 hh.le
    simp only [mul_one] at hz
    omega

/-- A slack-one split cannot have both nonnegative block budgets when c < h. -/
theorem slackOneNoProperSplit (h K c s r n e : ℤ)
    (hh : 0 < h) (hs : 0 < s) (hsc : s < c) (hch : c < h)
    (ht : r * h - c * K = 1) (he : n * h - s * K = e)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) : False := by
  have hd : s - c * e = h * (s * r - c * n) := by
    linear_combination -s * ht + c * he
  have hcases : e = 0 ∨ e = 1 := by omega
  rcases hcases with hz | hz
  · have hs' : s = h * (s * r - c * n) := by simpa [hz] using hd
    exact noPositiveMultipleBetween h s (s * r - c * n) hh hs (lt_trans hsc hch) hs'
  · rw [hz, mul_one] at hd
    have hs' : c - s = h * (c * n - s * r) := by
      calc
        c - s = -(s - c) := by ring
        _ = -(h * (s * r - c * n)) := by rw [hd]
        _ = h * (c * n - s * r) := by ring
    exact noPositiveMultipleBetween h (c - s) (c * n - s * r) hh
      (by omega) (by omega) hs'

/-- The split s = h-c has deficit one and the complementary block has surplus two. -/
theorem slackOneMinimalDeficit (h K c r : ℤ) (ht : r * h - c * K = 1) :
    (K-r)*h - (h-c)*K = -1 ∧ (2*r-K)*h - (2*c-h)*K = 2 := by
  constructor
  · linear_combination -ht
  · linear_combination 2 * ht

/-- An infinite square family whose expected budget has slack exactly one. -/
theorem slackOneSquareFamily (k : ℤ) :
    let a := 2*k+1
    let b := 4*k^3-2*k^2-2*k+3
    let r := 4*k^4-4*k^2+2*k+2
    r*(a+2*b-2)-a*b*b=1 := by
  dsimp
  ring

/-- Ordering of the first and second dimensions for k ≥ 2. -/
theorem slackOneSquareOrdering (k : ℤ) (hk : 2 ≤ k) :
    2*k+1 ≤ 4*k^3-2*k^2-2*k+3 := by
  have h1 : 0 ≤ k-1 := by omega
  have h2 : 0 ≤ k+1 := by omega
  have h3 : 0 ≤ 2*k-1 := by omega
  have hz : 0 ≤ 2*(k-1)*(k+1)*(2*k-1) := by positivity
  have hfactor : 4*k^3-2*k^2-2*k+3-(2*k+1) = 2*(k-1)*(k+1)*(2*k-1) := by ring
  linarith

end ResearchVerification

#print axioms ResearchVerification.perfectMarginalUnique
#print axioms ResearchVerification.slackOneNoProperSplit
#print axioms ResearchVerification.slackOneMinimalDeficit
#print axioms ResearchVerification.slackOneSquareFamily
#print axioms ResearchVerification.slackOneSquareOrdering
