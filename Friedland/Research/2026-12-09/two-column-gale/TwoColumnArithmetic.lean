import Mathlib
namespace ResearchVerification
-- Draft only; not compiled or audited.
theorem twoColumn_gapIdentity (a k d : ℤ) :
    d * (a - 2) * (a*k - 1) - (a*d+2) * ((a-4)*k-5) =
      2 * (a*k*(d-1)+2*a*d+d+4*k+5) := by ring

theorem twoColumn_gapPositive (a k d : ℤ) (ha : 0 ≤ a) (hk : 0 ≤ k) (hd : 1 ≤ d) :
    (a*d+2) * ((a-4)*k-5) < d * (a-2) * (a*k-1) := by
  have h1 : 0 ≤ a*k*(d-1) := mul_nonneg (mul_nonneg ha hk) (sub_nonneg.mpr hd)
  have h2 : 0 ≤ 2*a*d := mul_nonneg (mul_nonneg (by norm_num) ha) (by omega)
  have h3 : 0 ≤ 4*k := mul_nonneg (by norm_num) hk
  have he := twoColumn_gapIdentity a k d
  linarith only [he,h1,h2,h3,hd]

theorem twoColumn_residualDimension (a m r : ℤ) :
    r*(a+m-2)-(m-2)*(a*m-r) =
      2*(a*m-r)+(r*(a+2*m-2)-a*m*m) := by ring
end ResearchVerification
