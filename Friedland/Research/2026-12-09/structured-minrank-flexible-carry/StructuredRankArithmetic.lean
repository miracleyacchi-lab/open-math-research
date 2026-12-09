import Mathlib

/- Uncompiled arithmetic draft only. The determinantal dimension theorem,
   grouped incidence, and actual tangent surjectivity are not formalized here. -/
namespace ResearchVerification.StructuredRankDraft

theorem fixed_marked_block_bound (k ell d u v : ℚ)
    (hd : 0 ≤ d) (hde : d ≤ ell) (hek : ell ≤ k) :
    d * (u + v) + (ell - d) * (k - d + u + v) - 3 * (ell - d)^2 / 4 ≤
      ell * (k + u + v) - 3 * ell^2 / 4 := by
  have h1 := mul_nonneg hd (sub_nonneg.mpr hek)
  have h2 := mul_nonneg hd (sub_nonneg.mpr hde)
  have h3 := mul_nonneg hd (le_trans hd hde)
  nlinarith

theorem carry_waste_monotone (N N' b b' L v S S' : ℤ)
    (h : S + (b' - b) * v - (N' - N) * L ≤ S') :
    N * L - b * v + S ≤ N' * L - b' * v + S' := by
  linarith

end ResearchVerification.StructuredRankDraft
