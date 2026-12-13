import ResearchVerification.Friedland.PairIncidenceArithmetic

/-! Arithmetic core of the exact endpoint bound. Source candidate;
not yet compiled. Use integer-scaled quadratics, not real calculus. -/
namespace ResearchVerification.Friedland.SquareH2.ClosedSchurCore
open PairIncidenceArithmetic

def fourResidual (n u t : ℤ) : ℤ :=
  if t ≤ 2*n then 4*t*(n+2*u)-3*t^2
  else 4*(2*(n+u)*t-t^2-n^2)

theorem residual_general (n u x y z : ℤ)
    (_hx : 0 ≤ x) (_hy : 0 ≤ y) (hz : 0 ≤ z)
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
    (_hc : 0 ≤ c) (_hck : c ≤ k) (hH : H ≤ k+u)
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

/-- In the saturated low part the cost is linear with positive slope. -/
theorem fourAt_low (k u G H c : ℤ) (hH : H ≤ k+u)
    (hc : c ≤ H-2*u) :
    fourAt k u G H c = 4*(2*G-1)*c+8*u*k+4*u^2 := by
  rw [fourAt,min_eq_right (by omega : 2*u ≤ H-c),
    fourResidual,if_pos (by omega : 2*u ≤ 2*(k-c))]
  ring

/-- The middle piece is a convex quadratic in the marked rank. -/
theorem fourAt_middle (k u G H c : ℤ)
    (hl : H-2*u ≤ c) (hr : c ≤ 2*k-H) :
    fourAt k u G H c =
      c^2+(4*(2*G-1)-4*k+2*H)*c+4*H*(k+2*u)-3*H^2 := by
  rw [fourAt,min_eq_left (by omega : H-c ≤ 2*u),
    fourResidual,if_pos (by omega : H-c ≤ 2*(k-c))]
  ring

/-- In the high piece the residual strips are saturated. -/
theorem fourAt_high (k u G H c : ℤ)
    (hl : H-2*u ≤ c) (hr : 2*k-H ≤ c) :
    fourAt k u G H c = 4*((2*G-1)*c+2*(k+u)*H-H^2-k^2) := by
  by_cases he : c=2*k-H
  · subst c
    rw [fourAt,min_eq_left (by omega : H-(2*k-H) ≤ 2*u),
      fourResidual,if_pos (by omega : H-(2*k-H) ≤ 2*(k-(2*k-H)))]
    ring
  · rw [fourAt,min_eq_left (by omega : H-c ≤ 2*u),
      fourResidual,if_neg (by omega : ¬ H-c ≤ 2*(k-c))]
    ring

/-- The old four-rank cost is bounded by two explicitly computed
endpoints. This direction is all that the geometric chart exclusion
needs. No finite enumeration of c,x,y,z is used. -/
theorem fourAt_endpoints (k u G H c : ℤ)
    (hk : 0 ≤ k) (hu : 0 ≤ u) (hG : 1 ≤ G) (hH0 : 0 ≤ H)
    (hH : H ≤ k+u) (hc0 : 0 ≤ c) (hck : c ≤ k) (hcH : c ≤ H) :
    fourAt k u G H c ≤
      max (fourAt k u G H (max 0 (H-2*u)))
        (fourAt k u G H (min k H)) := by
  let l := max 0 (H-2*u)
  let r := min k H
  let b := 2*k-H
  change fourAt k u G H c ≤ max (fourAt k u G H l) (fourAt k u G H r)
  have hl0 : 0 ≤ l := le_max_left _ _
  have hl2 : H-2*u ≤ l := le_max_right _ _
  have hlr : l ≤ r := by
    dsimp [l,r]
    apply max_le <;> apply le_min <;> omega
  have hcr : c ≤ r := le_min hck hcH
  have hcoef : 0 ≤ 4*(2*G-1) := by omega
  have high_mono (s t : ℤ) (hs : l ≤ s) (hb : b ≤ s)
      (hst : s ≤ t) : fourAt k u G H s ≤ fourAt k u G H t := by
    rw [fourAt_high k u G H s (hl2.trans hs) (by exact hb),
      fourAt_high k u G H t (hl2.trans (hs.trans hst)) (by exact hb.trans hst)]
    have hp := mul_nonneg hcoef (sub_nonneg.mpr hst)
    nlinarith only [hp]
  by_cases hcl : c ≤ l
  · apply le_trans _ (le_max_left _ _)
    by_cases hL : l=0
    · have he : c=l := by omega
      rw [he]
    · have hle : l=H-2*u := by
        dsimp [l] at hL ⊢
        omega
      rw [fourAt_low k u G H c hH (hcl.trans (by omega)),
        fourAt_low k u G H l hH (by omega)]
      have hp := mul_nonneg hcoef (sub_nonneg.mpr hcl)
      nlinarith only [hp]
  · have hlc : l ≤ c := by omega
    by_cases hcb : c ≤ b
    · let d := min r b
      have hcd : c ≤ d := le_min hcr hcb
      have hld : l ≤ d := hlc.trans hcd
      have hdb : d ≤ b := min_le_right _ _
      have hdr : d ≤ r := min_le_left _ _
      have hmid : fourAt k u G H c ≤
          max (fourAt k u G H l) (fourAt k u G H d) := by
        rw [fourAt_middle k u G H c (hl2.trans hlc) hcb,
          fourAt_middle k u G H l hl2 (hlc.trans hcb),
          fourAt_middle k u G H d (hl2.trans hld) hdb]
        have hh := quadratic_endpoints l c d
          (4*(2*G-1)-4*k+2*H) (4*H*(k+2*u)-3*H^2) hlc hcd
        simpa only [sub_eq_add_neg, add_assoc] using hh
      have hright : fourAt k u G H d ≤ fourAt k u G H r := by
        by_cases hrb : r ≤ b
        · have hd : d=r := min_eq_left hrb
          rw [hd]
        · have hd : d=b := min_eq_right (by omega)
          exact high_mono d r hld (by omega) hdr
      exact hmid.trans (max_le (le_max_left _ _)
        (hright.trans (le_max_right _ _)))
    · exact (high_mono c r hlc (by omega) hcr).trans (le_max_right _ _)

/-- Sufficient constant-size integer test for the original chart gate.
When G=1 the actual marked block has rank zero. Otherwise test only
the two endpoints; the +3 implements the exact floor by four. -/
theorem schur_of_endpoints (k u G H E c x y z : ℤ)
    (hk : 0 ≤ k) (hu : 0 ≤ u) (hG : 1 ≤ G)
    (hH0 : 0 ≤ H) (hH : H ≤ k+u)
    (hc : 0 ≤ c) (hck : c ≤ k) (hzero : G=1 → c=0)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxn : x ≤ k-c) (hyn : y ≤ k-c)
    (hxu : x+z ≤ u) (hyu : y+z ≤ u)
    (hr : c+x+y+z ≤ H)
    (hbudget : if G=1 then fourAt k u G H 0 ≤ 4*E+3
      else max (fourAt k u G H (max 0 (H-2*u)))
        (fourAt k u G H (min k H)) ≤ 4*E+3) :
    schurCost k u G c x y z ≤ E := by
  have h := schur_at k u G H c x y z hc hck hH hx hy hz hxn hyn hxu hyu hr
  by_cases he : G=1
  · rw [if_pos he] at hbudget
    have hcZ := hzero he
    subst c
    omega
  · rw [if_neg he] at hbudget
    have hh := fourAt_endpoints k u G H c hk hu hG hH0 hH hc hck (by omega)
    omega

#print axioms schur_of_endpoints

end ResearchVerification.Friedland.SquareH2.ClosedSchurCore
