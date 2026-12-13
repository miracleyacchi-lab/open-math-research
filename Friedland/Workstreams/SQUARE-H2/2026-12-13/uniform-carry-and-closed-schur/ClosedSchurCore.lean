import ResearchVerification.Friedland.PairIncidenceArithmetic

/-! Arithmetic core of the exact endpoint bound. Source candidate;
not yet compiled. Use integer-scaled quadratics, not real calculus. -/
namespace ResearchVerification.Friedland.SquareH2.ClosedSchurCore
open PairIncidenceArithmetic

def fourResidual (n u t : ℤ) : ℤ :=
  if t ≤ 2*n then 4*t*(n+2*u)-3*t^2
  else 4*(2*(n+u)*t-t^2-n^2)

theorem residual_general (n u x y z : ℤ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxn : x ≤ n) (hyn : y ≤ n) :
    4*residualCost n u x y z ≤ fourResidual n u (x+y+z) := by
  let t := x+y+z
  let w := x+y
  change 4*residualCost n u x y z ≤ fourResidual n u t
  have hwt : w ≤ t := by dsimp [w,t]; omega
  have hwn : w ≤ 2*n := by dsimp [w]; omega
  by_cases h : t ≤ 2*n
  · rw [fourResidual,if_pos h]
    have hp := mul_nonneg (sub_nonneg.mpr hwt)
      (show 0 ≤ 4*n+t-3*w by omega)
    have he : 4*t*(n+2*u)-3*t^2-4*residualCost n u x y z =
        (t-w)*(4*n+t-3*w)+(x-y)^2 := by
      dsimp [t,w,residualCost]
      ring
    have hn : 0 ≤ 4*t*(n+2*u)-3*t^2-4*residualCost n u x y z := by
      rw [he]
      exact add_nonneg hp (sq_nonneg _)
    linarith
  · rw [fourResidual,if_neg h]
    have hp := mul_nonneg (sub_nonneg.mpr hwn)
      (show 0 ≤ 4*t-2*n-3*w by omega)
    have he : 4*(2*(n+u)*t-t^2-n^2)-4*residualCost n u x y z =
        (2*n-w)*(4*t-2*n-3*w)+(x-y)^2 := by
      dsimp [t,w,residualCost]
      ring
    have hn : 0 ≤ 4*(2*(n+u)*t-t^2-n^2)-4*residualCost n u x y z := by
      rw [he]
      exact add_nonneg hp (sq_nonneg _)
    linarith

theorem first_mono (n u s t : ℤ) (hst : s ≤ t)
    (htn : t ≤ 2*n) (htu : t ≤ 2*u) :
    4*s*(n+2*u)-3*s^2 ≤ 4*t*(n+2*u)-3*t^2 := by
  have hp := mul_nonneg (sub_nonneg.mpr hst)
    (show 0 ≤ 4*(n+2*u)-3*(s+t) by omega)
  nlinarith only [hp]

theorem second_mono (n u s t : ℤ) (hst : s ≤ t) (ht : t ≤ n+u) :
    4*(2*(n+u)*s-s^2-n^2) ≤ 4*(2*(n+u)*t-t^2-n^2) := by
  have hp := mul_nonneg (sub_nonneg.mpr hst)
    (show 0 ≤ 2*(n+u)-s-t by omega)
  nlinarith only [hp]

theorem residual_mono (n u s t : ℤ) (hst : s ≤ t)
    (ht1 : t ≤ n+u) (ht2 : t ≤ 2*u) :
    fourResidual n u s ≤ fourResidual n u t := by
  by_cases hs : s ≤ 2*n
  · by_cases ht : t ≤ 2*n
    · simpa only [fourResidual,if_pos hs,if_pos ht] using
        first_mono n u s t hst ht ht2
    · have h1 := first_mono n u s (2*n) hs le_rfl (by omega)
      have h2 := second_mono n u (2*n) t (by omega) ht1
      have he : 4*(2*n)*(n+2*u)-3*(2*n)^2 =
          4*(2*(n+u)*(2*n)-(2*n)^2-n^2) := by ring
      rw [fourResidual,if_pos hs,fourResidual,if_neg ht]
      rw [he] at h1
      exact h1.trans h2
  · have ht : ¬t ≤ 2*n := by omega
    simpa only [fourResidual,if_neg hs,if_neg ht] using
      second_mono n u s t hst ht1

/-- Convex quadratic maximum at the two endpoints, with no division. -/
theorem quadratic_endpoints (l x r A C : ℤ) (hl : l ≤ x) (hr : x ≤ r) :
    x^2+A*x+C ≤ max (l^2+A*l+C) (r^2+A*r+C) := by
  by_cases h : 0 ≤ A+l+r
  · have hp := mul_nonneg (sub_nonneg.mpr hr)
      (show 0 ≤ A+r+x by omega)
    apply le_trans _ (le_max_right _ _)
    nlinarith only [hp]
  · have hp := mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ -(A+x+l) by omega)
    apply le_trans _ (le_max_left _ _)
    nlinarith only [hp]

def fourAt (k u G H c : ℤ) : ℤ :=
  4*((2*G-1)*c+2*c*u)+fourResidual (k-c) u (min (H-c) (2*u))

/-- Eliminates all three residual ranks at a fixed marked rank.
The endpoint comparison and exact integer rounding are described
in PROOF.md; they are not assumed by this lemma. -/
theorem schur_at (k u G H c x y z : ℤ)
    (hc : 0 ≤ c) (hck : c ≤ k) (hH : H ≤ k+u)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxn : x ≤ k-c) (hyn : y ≤ k-c)
    (hxu : x+z ≤ u) (hyu : y+z ≤ u)
    (hr : c+x+y+z ≤ H) :
    4*schurCost k u G c x y z ≤ fourAt k u G H c := by
  have h1 := residual_general (k-c) u x y z hx hy hz hxn hyn
  have h2 := residual_mono (k-c) u (x+y+z) (min (H-c) (2*u))
    (by omega) (by omega) (by omega)
  unfold schurCost fourAt
  linarith only [h1,h2]

#print axioms residual_general
#print axioms residual_mono
#print axioms quadratic_endpoints
#print axioms schur_at
end ResearchVerification.Friedland.SquareH2.ClosedSchurCore
