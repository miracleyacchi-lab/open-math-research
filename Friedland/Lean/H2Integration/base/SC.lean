import SquareNew
-- ResearchVerification.Friedland.PairIncidenceArithmetic
section









/-! Exact integer arithmetic for the two-plane pencil and Schur rank
strata in odd-axis-complete-rank-strata/PROOF.md, sections 3 and 4.
The geometric rational chart bounds are separate proof obligations. -/

namespace ResearchVerification.Friedland.PairIncidenceArithmetic

theorem pencil_codimension
    (g n p h q s : ℤ)
    (hg : 2 ≤ g) (hh : h ≤ g) (hq : 0 ≤ q)
    (hqh : q ≤ h) (hqs : q ≤ s) (hs : s ≤ g)
    (hn : 2*g-1 ≤ n) (hp : g+1 ≤ p) :
    g*(g+1) ≤
      (g-h)*(n-h) + q*(p-h) + (s-q)*(h-q) + g*h + g-s := by
  let d : ℤ := g-h
  have hd : 0 ≤ d := sub_nonneg.mpr hh
  have hdprod : 0 ≤ d*(d-1) := by
    by_cases hz : d=0
    · simp [hz]
    · exact mul_nonneg hd (by omega)
  have hrem : 0 ≤ d*(d-1)+q*d+(s-q)*(h-q-1) := by
    by_cases he : h=q
    · have hsum : d+q=g := by dsimp [d]; omega
      have hlast : 0 ≤ d-(s-q) := by omega
      have H : d*(d-1)+q*d+(s-q)*(h-q-1) =
          d*(g-2)+(d-(s-q)) := by
        rw [he, ← hsum]
        ring
      rw [H]
      exact add_nonneg (mul_nonneg hd (by omega)) hlast
    · have hlast : 0 ≤ h-q-1 := by omega
      exact add_nonneg (add_nonneg hdprod (mul_nonneg hq hd))
        (mul_nonneg (sub_nonneg.mpr hqs) hlast)
  have hnprod := mul_nonneg hd (sub_nonneg.mpr hn)
  have hpprod := mul_nonneg hq (sub_nonneg.mpr hp)
  calc
    g*(g+1) ≤ g*(g+1) + (d*(d-1)+q*d+(s-q)*(h-q-1)) :=
      le_add_of_nonneg_right hrem
    _ = (g-h)*(2*g-1-h)+q*(g+1-h)+(s-q)*(h-q)+g*h+g-s := by
      dsimp [d]
      ring
    _ ≤ (g-h)*(n-h)+q*(p-h)+(s-q)*(h-q)+g*h+g-s := by
      dsimp [d] at hnprod
      nlinarith only [hnprod,hpprod]

def residualCost (n u x y z : ℤ) : ℤ :=
  x*(n+u-x)+y*(n+u-y)+u*(x+y)-x*y+z*(2*u-x-y-z)

def schurCost (k u G c x y z : ℤ) : ℤ :=
  (2*G-1)*c+2*c*u+residualCost (k-c) u x y z

theorem residual_four_bound (n u x y z : ℤ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (htn : x+y+z ≤ n) :
    4*residualCost n u x y z ≤
      4*(x+y+z)*(n+2*u)-3*(x+y+z)^2 := by
  let t := x+y+z
  let w := x+y
  have htw : 0 ≤ t-w := by dsimp [t,w]; omega
  have hnw : 0 ≤ n-w := by dsimp [w]; omega
  have hsum : 0 ≤ t+w := by dsimp [t,w]; omega
  have h1 := mul_nonneg hnw htw
  have h2 := sq_nonneg (x-y)
  have h3 := mul_nonneg htw hsum
  have H : 4*t*(n+2*u)-3*t^2-4*residualCost n u x y z =
      4*(n-w)*(t-w)+(x-y)^2+(t-w)*(t+w) := by
    dsimp [t,w,residualCost]
    ring
  have H' : 0 ≤ 4*t*(n+2*u)-3*t^2-4*residualCost n u x y z := by
    rw [H]
    exact add_nonneg (add_nonneg (by nlinarith only [h1]) h2) h3
  exact sub_nonneg.mp H'

theorem residual_bound_monotone (n u t H : ℤ)
    (ht : 0 ≤ t) (htH : t ≤ H) (hHn : H ≤ n) (hHu : H ≤ 2*u) :
    4*t*(n+2*u)-3*t^2 ≤ 4*H*(n+2*u)-3*H^2 := by
  have hcoef : 0 ≤ 4*(n+2*u)-3*(H+t) := by omega
  have Hprod := mul_nonneg (sub_nonneg.mpr htH) hcoef
  nlinarith only [Hprod]

set_option maxHeartbeats 1000000 in
theorem schur_four_bound (k u G h c x y z : ℤ)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hhk : h ≤ k) (hhu : h ≤ 2*u)
    (hgap : 2*G-1 ≤ k-h) (hr : c+x+y+z ≤ h) :
    4*schurCost k u G c x y z ≤ 4*h*(k+2*u)-3*h^2 := by
  have hfirst := residual_four_bound (k-c) u x y z hx hy hz (by omega)
  have hmono := residual_bound_monotone (k-c) u (x+y+z) (h-c)
    (by omega) (by omega) (by omega) (by omega)
  have hcoef : 0 ≤ 4*(k-(2*G-1))-2*h-c := by omega
  have hcompare := mul_nonneg hc hcoef
  calc
    4*schurCost k u G c x y z =
        4*((2*G-1)*c+2*c*u)+4*residualCost (k-c) u x y z := by
      unfold schurCost
      ring
    _ ≤ 4*((2*G-1)*c+2*c*u)+
        (4*(x+y+z)*((k-c)+2*u)-3*(x+y+z)^2) := add_le_add (le_refl _) hfirst
    _ ≤ 4*((2*G-1)*c+2*c*u)+
        (4*(h-c)*((k-c)+2*u)-3*(h-c)^2) := add_le_add (le_refl _) hmono
    _ ≤ 4*h*(k+2*u)-3*h^2 := by nlinarith only [hcompare]

theorem schur_closed_bound (k u G h c x y z : ℤ)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hhk : h ≤ k) (hhu : h ≤ 2*u)
    (hgap : 2*G-1 ≤ k-h) (hr : c+x+y+z ≤ h) :
    schurCost k u G c x y z ≤ h*(k+2*u)-(3*h^2+3)/4 := by
  have H := schur_four_bound k u G h c x y z hc hx hy hz hhk hhu hgap hr
  rw [mul_assoc 4 h (k+2*u)] at H
  omega

theorem common_factor_budget (k u S : ℤ)
    (hk : 2 ≤ k) (hu : 1 ≤ u) (hS : 0 ≤ S) :
    k+4*u-3 ≤ 2*u^2+2*k*u+S-1 := by
  have hku := mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ 2*u-1 by omega)
  nlinarith only [sq_nonneg (u-1),hku,hS]


end ResearchVerification.Friedland.PairIncidenceArithmetic

end

-- ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionArithmeticBundle
section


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


end ResearchVerification.Friedland.SquareH2.ClosedSchurCore


/-! Compact arithmetic certificate decoder. No search, numerical rank
oracle, or stored full schedule rows. The separate soundness adapter
must check the generated rows against the exact original gates. -/
namespace ResearchVerification.Friedland.SquareH2.CompactCarry

structure Code where
  a : ℕ
  m : ℕ
  mode : ℕ
  shift : ℕ
  capCode : ℕ
  slackCode : ℕ

def rank (a m : ℕ) : ℕ :=
  let D := a+2*m-2
  (a*m*m+D-1)/D

def remainderTable : Array (Array (Array ℕ)) := #[
  #[],
  #[],
  #[#[0,0,0,0,0,0]],
  #[#[0,0,0,0,0,0],#[0,1,0,0,0,0],#[0,2,0,0,0,0]],
  #[#[0,0,0,0,0,0],#[0,1,0,0,0,0],#[0,2,0,0,0,0],#[0,0,1,0,0,0],#[0,1,1,0,0,0],#[0,2,1,0,0,0]],
  #[#[0,0,0,0,0,0],#[0,1,0,0,0,0],#[0,2,0,0,0,0],#[0,0,1,0,0,0],#[0,1,1,0,0,0],#[0,2,1,0,0,0],#[0,0,0,1,0,0],#[0,1,0,1,0,0],#[0,2,0,1,0,0],#[0,0,1,1,0,0]],
  #[#[0,0,0,0,0,0],#[0,1,0,0,0,0],#[0,2,0,0,0,0],#[0,0,1,0,0,0],#[0,1,1,0,0,0],#[0,2,1,0,0,0],#[0,0,0,1,0,0],#[0,1,0,1,0,0],#[0,2,0,1,0,0],#[0,0,1,1,0,0],#[0,0,0,0,1,0],#[0,1,0,0,1,0],#[0,0,0,2,0,0],#[0,0,1,0,1,0],#[0,1,1,0,1,0]]
]

def get (x : Array ℕ) (j : ℕ) : ℕ := x[j]?.getD 0

def packing (S cap : ℕ) : Array ℕ :=
  let t := cap*(cap-1)/2
  let R := ((remainderTable[cap]?.getD #[])[(S/2)%t]?.getD #[])
  Array.ofFn (fun j : Fin 6 => get R j.val +
    if j.val+1=cap then (S/2)/t else 0)

def weight (p : Array ℕ) : ℕ :=
  (List.range 6).foldl (fun s j => s+(j+1)*get p j) 0

def largest (p : Array ℕ) : ℕ :=
  (List.range 6).foldl (fun s j => if get p j=0 then s else max s (j+1)) 1

def L (w : Code) : ℕ := 2*w.m-2
def r (w : Code) : ℕ := rank w.a w.m
def v (w : Code) : ℕ := w.m*w.m-r w
def sigma (w : Code) : ℕ := r w*(w.a+L w)-w.a*w.m*w.m
def eps (w : Code) : ℕ := (w.a*v w)%2
def b (w : Code) (i : ℕ) : ℕ := if i=0 then 0 else 2*i+w.a%2
def slack (w : Code) (i : ℕ) : ℕ :=
  if i=0 then 0 else if i=w.a/2 then sigma w else
    if w.mode=0 then eps w else if w.mode=1 then w.shift else
    if w.mode=2 then eps w+2*((sigma w-eps w)*b w i/(2*w.a))
    else (w.slackCode/(sigma w+1)^i)%(sigma w+1)
def cumulativeCount (w : Code) (i : ℕ) : ℕ :=
  if i=0 then 0 else if i=w.a/2 then r w else
  (b w i*v w+(if w.mode=0 then 0 else slack w i))/L w
def carry (w : Code) (i : ℕ) : ℕ :=
  if i=0 ∨ i=w.a/2 then 0 else b w i*v w+slack w i-cumulativeCount w i*L w
def groups (w : Code) (i : ℕ) : Array ℕ :=
  packing (carry w i) (2+(w.capCode/5^i)%5)
def row (w : Code) (i : ℕ) : Array ℕ :=
  let p := groups w i
  let q := groups w (i+1)
  let k := cumulativeCount w (i+1)-cumulativeCount w i
  let Gin := largest p
  let Gout := largest q
  (Array.ofFn (fun j : Fin 6 => get p j.val+
    if j.val=0 then k-weight p else 0)) ++
      #[Gin,Gout,if w.a%2=1 ∧ i=0 then 2*Gout else max 1 (2*Gout-2)]
def rows (w : Code) : Array (Array ℕ) :=
  Array.ofFn (fun i : Fin (w.a/2) => row w i.val)

/-- Exactly the 495 remaining scheduled formats, in compact form.
The certificate stores six natural numbers per format, not full rows. -/
def codes : Array Code := #[
  ⟨8,8,2,0,0,0⟩,
  ⟨10,11,0,0,0,0⟩,
  ⟨10,12,0,0,0,0⟩,
  ⟨10,13,1,8,0,0⟩,
  ⟨12,13,3,0,0,6022005000⟩,
  ⟨12,15,3,0,0,1758200850⟩,
  ⟨12,18,0,0,0,0⟩,
  ⟨12,20,0,0,0,0⟩,
  ⟨12,21,1,10,0,0⟩,
  ⟨14,27,0,0,15625,0⟩,
  ⟨14,30,0,0,0,0⟩,
  ⟨14,31,1,12,0,0⟩,
  ⟨14,36,0,0,155,0⟩,
  ⟨14,37,0,0,155,0⟩,
  ⟨14,45,0,0,3755,0⟩,
  ⟨14,46,0,0,630,0⟩,
  ⟨14,57,0,0,3255,0⟩,
  ⟨14,58,0,0,3255,0⟩,
  ⟨14,78,0,0,16275,0⟩,
  ⟨14,79,0,0,16275,0⟩,
  ⟨14,120,0,0,15775,0⟩,
  ⟨14,121,0,0,15775,0⟩,
  ⟨14,246,0,0,19375,0⟩,
  ⟨14,247,0,0,19375,0⟩,
  ⟨15,16,3,0,0,843710613090⟩,
  ⟨15,18,3,0,5,7877764035922⟩,
  ⟨15,19,3,0,625,11506938867382⟩,
  ⟨15,20,1,16,0,0⟩,
  ⟨15,21,0,0,0,0⟩,
  ⟨15,22,0,0,5,0⟩,
  ⟨15,23,1,26,5,0⟩,
  ⟨15,24,1,16,30,0⟩,
  ⟨15,25,2,0,155,0⟩,
  ⟨15,29,1,7,630,0⟩,
  ⟨15,30,1,3,3150,0⟩,
  ⟨15,33,1,6,3250,0⟩,
  ⟨15,36,0,1,3255,0⟩,
  ⟨15,39,1,2,3150,0⟩,
  ⟨15,42,1,7,16255,0⟩,
  ⟨15,45,1,6,15750,0⟩,
  ⟨15,50,0,0,15775,0⟩,
  ⟨15,55,1,4,18755,0⟩,
  ⟨15,62,0,1,19375,0⟩,
  ⟨15,69,0,0,19530,0⟩,
  ⟨15,78,0,0,0,0⟩,
  ⟨15,91,0,0,0,0⟩,
  ⟨15,110,0,1,155,0⟩,
  ⟨15,135,1,1,750,0⟩,
  ⟨15,176,0,1,3755,0⟩,
  ⟨15,247,0,0,3150,0⟩,
  ⟨15,416,0,0,3250,0⟩,
  ⟨15,1261,0,0,3255,0⟩,
  ⟨16,16,1,28,0,0⟩,
  ⟨16,17,0,0,0,0⟩,
  ⟨16,18,1,14,0,0⟩,
  ⟨16,19,2,0,0,0⟩,
  ⟨16,21,0,0,18780,0⟩,
  ⟨16,22,0,0,78755,0⟩,
  ⟨16,24,3,0,15755,1751316057614⟩,
  ⟨16,25,0,0,81380,0⟩,
  ⟨16,26,1,6,81380,0⟩,
  ⟨16,27,2,0,81380,0⟩,
  ⟨16,29,0,0,81900,0⟩,
  ⟨16,30,1,8,3155,0⟩,
  ⟨16,33,1,8,93900,0⟩,
  ⟨16,34,1,6,775,0⟩,
  ⟨16,37,0,0,97500,0⟩,
  ⟨16,38,0,0,93750,0⟩,
  ⟨16,42,0,0,0,0⟩,
  ⟨16,43,1,14,0,0⟩,
  ⟨16,49,0,0,780,0⟩,
  ⟨16,50,0,0,155,0⟩,
  ⟨16,59,1,4,18780,0⟩,
  ⟨16,60,0,0,3755,0⟩,
  ⟨16,72,0,0,16380,0⟩,
  ⟨16,73,0,0,15755,0⟩,
  ⟨16,91,0,0,81380,0⟩,
  ⟨16,92,1,6,81380,0⟩,
  ⟨16,124,0,0,81900,0⟩,
  ⟨16,125,0,0,81900,0⟩,
  ⟨16,189,0,0,93900,0⟩,
  ⟨16,190,0,0,95150,0⟩,
  ⟨17,17,3,0,5,129159507053188⟩,
  ⟨17,19,3,1,15755,4925154396⟩,
  ⟨17,20,1,8,16275,0⟩,
  ⟨17,21,1,5,16275,0⟩,
  ⟨17,22,1,12,15760,0⟩,
  ⟨17,23,1,5,15775,0⟩,
  ⟨17,24,1,4,18780,0⟩,
  ⟨17,25,1,17,750,0⟩,
  ⟨17,26,1,6,775,0⟩,
  ⟨17,27,1,13,93760,0⟩,
  ⟨17,28,0,0,93750,0⟩,
  ⟨17,29,0,1,97655,0⟩,
  ⟨17,30,0,0,0,0⟩,
  ⟨17,33,1,28,155,0⟩,
  ⟨17,34,1,9,785,0⟩,
  ⟨17,38,1,2,3755,0⟩,
  ⟨17,41,1,10,3150,0⟩,
  ⟨17,42,1,1,15755,0⟩,
  ⟨17,45,1,1,16260,0⟩,
  ⟨17,48,0,1,16275,0⟩,
  ⟨17,51,1,1,81380,0⟩,
  ⟨17,56,1,2,3275,0⟩,
  ⟨17,59,0,0,81905,0⟩,
  ⟨17,64,0,1,78885,0⟩,
  ⟨17,69,0,0,93900,0⟩,
  ⟨17,76,1,4,96930,0⟩,
  ⟨17,85,0,1,97500,0⟩,
  ⟨17,94,0,0,97655,0⟩,
  ⟨17,105,0,0,0,0⟩,
  ⟨17,120,0,0,0,0⟩,
  ⟨17,141,0,1,155,0⟩,
  ⟨17,168,0,1,3875,0⟩,
  ⟨17,205,0,0,3755,0⟩,
  ⟨17,266,0,1,18775,0⟩,
  ⟨17,375,0,0,15750,0⟩,
  ⟨17,630,0,0,16255,0⟩,
  ⟨17,1905,0,0,16275,0⟩,
  ⟨18,18,3,0,81380,33704389064853900⟩,
  ⟨18,19,0,0,393775,0⟩,
  ⟨18,20,2,0,393775,0⟩,
  ⟨18,22,0,0,487500,0⟩,
  ⟨18,23,0,0,0,0⟩,
  ⟨18,24,0,0,0,0⟩,
  ⟨18,25,1,32,155,0⟩,
  ⟨18,27,1,30,19375,0⟩,
  ⟨18,29,3,0,94405,1519976084812416⟩,
  ⟨18,31,2,0,78755,0⟩,
  ⟨18,32,2,0,78755,0⟩,
  ⟨18,34,0,0,81380,0⟩,
  ⟨18,35,1,16,81380,0⟩,
  ⟨18,37,1,12,406880,0⟩,
  ⟨18,38,3,0,78775,33431526538537500⟩,
  ⟨18,40,0,0,393775,0⟩,
  ⟨18,41,1,16,393780,0⟩,
  ⟨18,45,0,0,391375,0⟩,
  ⟨18,46,1,10,391400,0⟩,
  ⟨18,50,0,0,487500,0⟩,
  ⟨18,51,0,0,484375,0⟩,
  ⟨18,56,0,0,0,0⟩,
  ⟨18,57,0,0,507810,0⟩,
  ⟨18,64,0,0,785,0⟩,
  ⟨18,65,0,0,780,0⟩,
  ⟨18,75,0,0,18780,0⟩,
  ⟨18,76,0,0,18780,0⟩,
  ⟨19,19,1,8,484385,0⟩,
  ⟨19,20,0,0,0,0⟩,
  ⟨19,21,1,14,785,0⟩,
  ⟨19,22,2,1,3910,0⟩,
  ⟨19,24,1,3,469380,0⟩,
  ⟨19,25,1,45,78785,0⟩,
  ⟨19,26,1,29,406910,0⟩,
  ⟨19,27,1,3,81380,0⟩,
  ⟨19,28,1,9,406900,0⟩,
  ⟨19,29,1,13,406385,0⟩,
  ⟨19,30,0,1,409500,0⟩,
  ⟨19,31,1,3,393780,0⟩,
  ⟨19,32,1,5,469510,0⟩,
  ⟨19,33,1,37,394385,0⟩,
  ⟨19,34,1,9,19385,0⟩,
  ⟨19,35,3,1,3875,16703282912791398⟩,
  ⟨19,36,1,15,484385,0⟩,
  ⟨19,37,0,1,487500,0⟩,
  ⟨19,40,0,0,30,0⟩,
  ⟨19,41,0,0,488310,0⟩,
  ⟨19,42,1,10,30,0⟩,
  ⟨19,45,0,1,500155,0⟩,
  ⟨19,46,0,1,785250,0⟩,
  ⟨19,49,0,0,394380,0⟩,
  ⟨19,50,0,0,93900,0⟩,
  ⟨19,53,0,1,110130,0⟩,
  ⟨19,56,0,0,78785,0⟩,
  ⟨19,59,0,1,81425,0⟩,
  ⟨19,62,0,0,550130,0⟩,
  ⟨19,67,0,0,94400,0⟩,
  ⟨19,70,0,1,407630,0⟩,
  ⟨19,75,0,1,409500,0⟩,
  ⟨19,82,0,0,409400,0⟩,
  ⟨19,87,0,0,394380,0⟩,
  ⟨19,94,0,1,470150,0⟩,
  ⟨19,103,0,1,468780,0⟩,
  ⟨19,112,0,1,487500,0⟩,
  ⟨19,123,0,0,488280,0⟩,
  ⟨19,136,0,0,0,0⟩,
  ⟨19,153,0,0,0,0⟩,
  ⟨19,176,0,1,780,0⟩,
  ⟨19,203,0,0,3875,0⟩,
  ⟨19,242,0,1,18755,0⟩,
  ⟨19,297,0,0,93900,0⟩,
  ⟨19,384,0,1,94505,0⟩,
  ⟨19,541,0,1,78780,0⟩,
  ⟨19,908,0,0,81400,0⟩,
  ⟨19,2737,0,0,81380,0⟩,
  ⟨20,22,3,0,406380,13706082661279800000⟩,
  ⟨20,23,0,0,2034505,0⟩,
  ⟨20,24,2,0,2034505,0⟩,
  ⟨20,25,3,0,2031900,1723230962466⟩,
  ⟨20,26,3,0,1968900,43418804804171589228⟩,
  ⟨20,27,3,0,93900,174177221436321188⟩,
  ⟨20,28,2,0,2344500,0⟩,
  ⟨20,29,2,0,2344500,0⟩,
  ⟨20,30,0,0,2437500,0⟩,
  ⟨20,31,0,0,0,0⟩,
  ⟨20,32,1,18,0,0⟩,
  ⟨20,33,1,54,780,0⟩,
  ⟨20,35,1,4,2500160,0⟩,
  ⟨20,36,0,0,93780,0⟩,
  ⟨20,37,0,0,1971905,0⟩,
  ⟨20,39,0,0,469380,0⟩,
  ⟨20,40,0,0,2047755,0⟩,
  ⟨20,42,0,0,412630,0⟩,
  ⟨20,43,0,0,4065755,0⟩,
  ⟨20,45,0,0,2034505,0⟩,
  ⟨20,46,0,0,406930,0⟩,
  ⟨20,49,0,0,2038150,0⟩,
  ⟨20,50,0,0,863150,0⟩,
  ⟨21,21,1,7,2034510,0⟩,
  ⟨21,22,0,0,1968875,0⟩,
  ⟨21,24,3,1,18755,35229764628352032⟩,
  ⟨21,25,1,38,2421885,0⟩,
  ⟨21,27,1,19,0,0⟩,
  ⟨21,28,1,30,3910,0⟩,
  ⟨21,29,2,1,3910,0⟩,
  ⟨21,30,1,48,93910,0⟩,
  ⟨21,31,1,3,469380,0⟩,
  ⟨21,32,0,0,551285,0⟩,
  ⟨21,33,0,1,550180,0⟩,
  ⟨21,34,0,0,407130,0⟩,
  ⟨21,35,0,1,406900,0⟩,
  ⟨21,36,0,0,893880,0⟩,
  ⟨21,37,0,1,2037775,0⟩,
  ⟨21,38,0,0,2125680,0⟩,
  ⟨21,39,0,1,2359500,0⟩,
  ⟨21,40,0,0,4300030,0⟩,
  ⟨21,41,0,1,860135,0⟩,
  ⟨22,22,3,0,11718750,22315842236030153372⟩,
  ⟨22,23,0,0,0,0⟩,
  ⟨22,24,2,0,0,0⟩,
  ⟨22,27,3,0,395005,7145660470715298⟩,
  ⟨22,28,0,0,2047755,0⟩,
  ⟨22,29,0,0,3987630,0⟩,
  ⟨22,30,0,0,10582680,0⟩,
  ⟨22,31,0,0,4313180,0⟩,
  ⟨22,32,0,0,10628775,0⟩,
  ⟨22,33,0,0,4331525,0⟩,
  ⟨22,34,0,0,11890775,0⟩,
  ⟨22,35,0,0,4376400,0⟩,
  ⟨22,36,0,0,11725750,0⟩,
  ⟨22,37,0,0,878750,0⟩,
  ⟨22,38,0,0,12203125,0⟩,
  ⟨22,39,0,0,0,0⟩,
  ⟨22,40,0,0,0,0⟩,
  ⟨22,41,0,0,12207810,0⟩,
  ⟨22,42,0,0,3910,0⟩,
  ⟨22,43,0,0,13672660,0⟩,
  ⟨23,25,1,8,19944005,0⟩,
  ⟨23,27,0,1,21569650,0⟩,
  ⟨23,28,0,1,10631930,0⟩,
  ⟨23,29,0,0,10626385,0⟩,
  ⟨23,30,0,0,4767025,0⟩,
  ⟨23,31,0,0,23906555,0⟩,
  ⟨23,32,0,0,12203125,0⟩,
  ⟨23,33,0,1,24316405,0⟩,
  ⟨23,34,0,1,12304685,0⟩,
  ⟨23,35,0,1,12687500,0⟩,
  ⟨23,36,0,1,12656410,0⟩,
  ⟨23,37,0,1,12504000,0⟩,
  ⟨23,38,0,1,12520005,0⟩,
  ⟨23,39,0,1,11740775,0⟩,
  ⟨23,40,0,1,13782130,0⟩,
  ⟨23,41,0,1,13753785,0⟩,
  ⟨23,42,0,1,10315800,0⟩,
  ⟨23,43,0,1,10172760,0⟩,
  ⟨23,44,0,1,20329400,0⟩,
  ⟨23,45,0,1,2034505,0⟩,
  ⟨24,24,0,0,53141930,0⟩,
  ⟨24,25,0,0,49221900,0⟩,
  ⟨24,26,0,0,59548275,0⟩,
  ⟨24,27,0,0,60585125,0⟩,
  ⟨24,28,0,0,119625000,0⟩,
  ⟨24,29,0,0,0,0⟩,
  ⟨24,30,0,0,488435,0⟩,
  ⟨24,31,0,0,63282035,0⟩,
  ⟨24,32,0,0,98156410,0⟩,
  ⟨24,33,0,0,11737530,0⟩,
  ⟨24,34,0,0,9844380,0⟩,
  ⟨24,35,0,0,51579005,0⟩,
  ⟨24,36,0,0,10178255,0⟩,
  ⟨24,37,0,0,50862630,0⟩,
  ⟨24,38,0,0,10173180,0⟩,
  ⟨24,39,0,0,21569400,0⟩,
  ⟨24,40,0,0,108285025,0⟩,
  ⟨24,41,0,0,53159650,0⟩,
  ⟨24,42,0,0,109547025,0⟩,
  ⟨24,43,0,0,49704525,0⟩,
  ⟨24,44,0,0,21882000,0⟩,
  ⟨24,45,0,0,60585125,0⟩,
  ⟨24,46,0,0,878750,0⟩,
  ⟨24,47,0,0,61015625,0⟩,
  ⟨25,25,1,2,58595305,0⟩,
  ⟨25,26,0,0,0,0⟩,
  ⟨25,27,0,0,63437505,0⟩,
  ⟨25,28,0,1,98162535,0⟩,
  ⟨25,29,0,1,68860175,0⟩,
  ⟨25,30,0,0,2063380,0⟩,
  ⟨25,31,0,0,99719410,0⟩,
  ⟨25,32,0,1,71204425,0⟩,
  ⟨25,33,0,1,71175130,0⟩,
  ⟨25,34,0,0,10628400,0⟩,
  ⟨25,35,0,1,59456930,0⟩,
  ⟨25,36,0,0,53210135,0⟩,
  ⟨25,37,0,0,49703275,0⟩,
  ⟨25,38,0,1,878180,0⟩,
  ⟨25,39,0,0,878750,0⟩,
  ⟨25,40,0,1,4882030,0⟩,
  ⟨25,41,0,0,0,0⟩,
  ⟨25,42,0,1,117187505,0⟩,
  ⟨25,43,0,0,97660160,0⟩,
  ⟨25,44,0,1,97754375,0⟩,
  ⟨25,45,0,0,98140655,0⟩,
  ⟨25,46,0,0,2344500,0⟩,
  ⟨25,47,0,0,2348130,0⟩,
  ⟨25,49,0,0,13782130,0⟩,
  ⟨26,26,0,0,13693785,0⟩,
  ⟨26,27,0,0,68910655,0⟩,
  ⟨26,28,0,0,69163380,0⟩,
  ⟨26,29,0,0,50862630,0⟩,
  ⟨26,30,0,0,539235055,0⟩,
  ⟨26,31,0,0,49221900,0⟩,
  ⟨26,32,0,0,107593900,0⟩,
  ⟨26,33,0,0,21882000,0⟩,
  ⟨26,34,0,0,245097500,0⟩,
  ⟨26,35,0,0,305156250,0⟩,
  ⟨26,36,0,0,0,0⟩,
  ⟨26,37,0,0,97685,0⟩,
  ⟨26,38,0,0,63282035,0⟩,
  ⟨26,39,0,0,342297035,0⟩,
  ⟨26,40,0,0,62521905,0⟩,
  ⟨26,41,0,0,49379380,0⟩,
  ⟨26,42,0,0,502063380,0⟩,
  ⟨26,43,0,0,68772005,0⟩,
  ⟨26,44,0,0,254456380,0⟩,
  ⟨26,45,0,0,50862630,0⟩,
  ⟨26,46,0,0,254313805,0⟩,
  ⟨26,47,0,0,53141305,0⟩,
  ⟨26,48,0,0,255944400,0⟩,
  ⟨26,49,0,0,108285025,0⟩,
  ⟨26,50,0,0,246519025,0⟩,
  ⟨26,51,0,0,11890775,0⟩,
  ⟨27,27,0,1,107845130,0⟩,
  ⟨27,28,0,0,246109500,0⟩,
  ⟨27,29,0,1,109550280,0⟩,
  ⟨27,30,0,0,293925060,0⟩,
  ⟨27,31,0,0,598140625,0⟩,
  ⟨27,32,0,1,305175780,0⟩,
  ⟨27,33,0,1,585957060,0⟩,
  ⟨27,34,0,0,361348375,0⟩,
  ⟨27,35,0,0,13691905,0⟩,
  ⟨27,36,0,1,501975175,0⟩,
  ⟨27,37,0,1,344547005,0⟩,
  ⟨27,38,0,1,71110285,0⟩,
  ⟨27,39,0,0,51676300,0⟩,
  ⟨27,40,0,0,264534505,0⟩,
  ⟨27,41,0,0,254769025,0⟩,
  ⟨27,42,0,1,265703805,0⟩,
  ⟨27,43,0,1,11892010,0⟩,
  ⟨27,44,0,1,109550275,0⟩,
  ⟨27,45,0,1,109410005,0⟩,
  ⟨27,46,0,1,548835125,0⟩,
  ⟨27,47,0,1,549220280,0⟩,
  ⟨27,48,0,1,305171875,0⟩,
  ⟨27,49,0,1,305175780,0⟩,
  ⟨27,50,0,0,0,0⟩,
  ⟨27,51,0,0,5,0⟩,
  ⟨27,52,0,0,19560,0⟩,
  ⟨27,53,0,0,491875,0⟩,
  ⟨28,28,0,0,1221660000,0⟩,
  ⟨28,29,0,0,0,0⟩,
  ⟨28,30,0,0,1826191560,0⟩,
  ⟨28,31,0,0,2443906410,0⟩,
  ⟨28,32,0,0,1721504410,0⟩,
  ⟨28,33,0,0,1722766505,0⟩,
  ⟨28,34,0,0,1728928255,0⟩,
  ⟨28,35,0,0,1271565755,0⟩,
  ⟨28,36,0,0,1273844430,0⟩,
  ⟨28,37,0,0,1328991275,0⟩,
  ⟨28,38,0,0,2707065900,0⟩,
  ⟨28,39,0,0,537985775,0⟩,
  ⟨28,40,0,0,119538250,0⟩,
  ⟨28,41,0,0,1465019375,0⟩,
  ⟨28,42,0,0,1525390625,0⟩,
  ⟨28,43,0,0,0,0⟩,
  ⟨28,44,0,0,305176560,0⟩,
  ⟨28,45,0,0,1709003935,0⟩,
  ⟨28,46,0,0,2453672035,0⟩,
  ⟨28,47,0,0,1563000160,0⟩,
  ⟨28,48,0,0,2503928155,0⟩,
  ⟨28,49,0,0,342348155,0⟩,
  ⟨28,50,0,0,1230547505,0⟩,
  ⟨28,51,0,0,246204005,0⟩,
  ⟨28,52,0,0,1289475130,0⟩,
  ⟨28,53,0,0,254456380,0⟩,
  ⟨28,54,0,0,1271565755,0⟩,
  ⟨28,55,0,0,264485805,0⟩,
  ⟨29,29,0,0,72365655,0⟩,
  ⟨29,30,0,0,344553275,0⟩,
  ⟨29,31,0,1,257972055,0⟩,
  ⟨29,32,0,1,1271565760,0⟩,
  ⟨29,33,0,1,2707894025,0⟩,
  ⟨29,34,0,1,1328991305,0⟩,
  ⟨29,35,0,0,1488678760,0⟩,
  ⟨29,36,0,0,119538900,0⟩,
  ⟨29,37,0,1,1523445305,0⟩,
  ⟨29,38,0,1,0,0⟩,
  ⟨29,39,0,0,1826171880,0⟩,
  ⟨29,40,0,0,1582035185,0⟩,
  ⟨29,41,0,1,62504000,0⟩,
  ⟨29,42,0,1,62521905,0⟩,
  ⟨29,43,0,0,1720725150,0⟩,
  ⟨29,44,0,1,343766505,0⟩,
  ⟨29,45,0,1,257922535,0⟩,
  ⟨29,46,0,0,345784550,0⟩,
  ⟨29,47,0,1,1271565755,0⟩,
  ⟨29,48,0,0,1271663150,0⟩,
  ⟨29,49,0,1,539235680,0⟩,
  ⟨29,50,0,1,1273862650,0⟩,
  ⟨29,51,0,0,49222530,0⟩,
  ⟨29,52,0,1,537969510,0⟩,
  ⟨29,53,0,0,547750150,0⟩,
  ⟨29,54,0,1,547050055,0⟩,
  ⟨29,55,0,0,546913250,0⟩,
  ⟨29,56,0,1,2990626530,0⟩,
  ⟨29,57,0,0,3039546875,0⟩,
  ⟨30,30,0,0,2793391930,0⟩,
  ⟨30,31,0,0,6152737525,0⟩,
  ⟨30,32,0,0,6211109650,0⟩,
  ⟨30,33,0,0,597694500,0⟩,
  ⟨30,34,0,0,14953593750,0⟩,
  ⟨30,35,0,0,0,0⟩,
  ⟨30,36,0,0,15136816560,0⟩,
  ⟨30,37,0,0,8547422035,0⟩,
  ⟨30,38,0,0,8558615660,0⟩,
  ⟨30,39,0,0,8613831880,0⟩,
  ⟨30,40,0,0,6155094630,0⟩,
  ⟨30,41,0,0,6361878255,0⟩,
  ⟨30,42,0,0,12717692055,0⟩,
  ⟨30,43,0,0,1273844430,0⟩,
  ⟨30,44,0,0,2696178775,0⟩,
  ⟨30,45,0,0,6644956525,0⟩,
  ⟨30,46,0,0,7433765775,0⟩,
  ⟨30,47,0,0,7348053875,0⟩,
  ⟨30,48,0,0,2988316375,0⟩,
  ⟨30,49,0,0,6108300625,0⟩,
  ⟨30,50,0,0,13732890625,0⟩,
  ⟨30,51,0,0,0,0⟩,
  ⟨30,52,0,0,7629398435,0⟩,
  ⟨30,53,0,0,12207128935,0⟩,
  ⟨30,54,0,0,307422660,0⟩,
  ⟨30,55,0,0,8547422035,0⟩,
  ⟨30,56,0,0,341906285,0⟩,
  ⟨30,57,0,0,7335956280,0⟩,
  ⟨30,58,0,0,344145030,0⟩,
  ⟨30,59,0,0,1230547505,0⟩,
  ⟨31,31,0,1,15246486560,0⟩,
  ⟨31,32,0,0,0,0⟩,
  ⟨31,33,0,1,61525005,0⟩,
  ⟨31,34,0,0,1563000030,0⟩,
  ⟨31,35,0,1,8617297050,0⟩,
  ⟨31,36,0,0,257922755,0⟩,
  ⟨31,37,0,0,1778141535,0⟩,
  ⟨31,38,0,1,6357828775,0⟩,
  ⟨31,39,0,0,1328532630,0⟩,
  ⟨31,40,0,0,246109500,0⟩,
  ⟨31,41,0,1,14914097155,0⟩,
  ⟨31,42,0,0,7345738135,0⟩,
  ⟨31,43,0,0,2988319500,0⟩,
  ⟨31,44,0,1,13732423430,0⟩,
  ⟨31,45,0,1,0,0⟩,
  ⟨31,46,0,1,15234375030,0⟩,
  ⟨31,47,0,0,9033222660,0⟩,
  ⟨31,48,0,0,1582051500,0⟩,
  ⟨31,49,0,0,12275490655,0⟩,
  ⟨31,50,0,1,12520032050,0⟩,
  ⟨31,51,0,1,8613750880,0⟩,
  ⟨31,52,0,1,1289613785,0⟩,
  ⟨31,53,0,1,1719303305,0⟩,
  ⟨31,54,0,0,1289860285,0⟩,
  ⟨31,55,0,0,1780110650,0⟩,
  ⟨31,56,0,0,12765706380,0⟩,
  ⟨31,57,0,0,6642663150,0⟩,
  ⟨31,58,0,0,6642750680,0⟩,
  ⟨31,59,0,0,6642984500,0⟩,
  ⟨31,60,0,1,6152816280,0⟩,
  ⟨31,61,0,1,6162969510,0⟩
]

end ResearchVerification.Friedland.SquareH2.CompactCarry


/-! Low-overhead Boolean audit of exactly the same arithmetic gates.
All actual group multiplicities are reconstructed; no native_decide,
external rank oracle or geometric certificate is imported here.
The separate adapter transports these gates to Even/OddCountSchedule. -/
namespace ResearchVerification.Friedland.SquareH2.CompactCarryFast

open scoped Nat BigOperators
open CompactCarry (Code codes rows)
open ClosedSchurCore (fourAt)

abbrev Counts (s : ℕ) := Fin s → Fin 6 → ℕ
abbrev Large := {j : Fin 6 // 2 ≤ j.val+1}

def entry (rs : Array (Array ℕ)) (i j : ℕ) : ℕ :=
  (rs[i]?.getD #[])[j]?.getD 0

def counts (s : ℕ) (rs : Array (Array ℕ)) : Counts s :=
  fun i j => entry rs i.val j.val

def expectedCount (a m : ℕ) : ℕ := a*m*m ⌈/⌉ (a+m+m-2)

def marks {s : ℕ} (C : Counts s) (i : Fin s) : ℕ :=
  ∑ j : Fin 6,(j.val+1)*C i j

def incoming {s : ℕ} (C : Counts s) (i : Fin s) : ℕ :=
  ∑ j : Fin 6,(j.val+1)*j.val*C i j

def nextSize {s : ℕ} (C : Counts s) (i : Fin s) : ℕ :=
  if h : i.val+1 < s then
    ∑ j : Large,(j.val.val+1)*C ⟨i.val+1,h⟩ j.val
  else 0

def nextCarry {s : ℕ} (C : Counts s) (i : Fin s) : ℕ :=
  if h : i.val+1 < s then
    ∑ j : Large,(j.val.val+1)*j.val.val*C ⟨i.val+1,h⟩ j.val
  else 0

def inBound {s : ℕ} (C : Counts s) (i : Fin s) (G : ℕ) : Prop :=
  ∀ j : Fin 6,0 < C i j → j.val+1 ≤ G

def outBound {s : ℕ} (C : Counts s) (i : Fin s) (G : ℕ) : Prop :=
  if h : i.val+1 < s then
    ∀ j : Large,0 < C ⟨i.val+1,h⟩ j.val → j.val.val+1 ≤ G
  else True

instance {s : ℕ} (C : Counts s) (i : Fin s) (G : ℕ) :
    Decidable (inBound C i G) := by unfold inBound; infer_instance

instance {s : ℕ} (C : Counts s) (i : Fin s) (G : ℕ) :
    Decidable (outBound C i G) := by
  unfold outBound
  split <;> infer_instance

def endpointTest (k u G H E : ℕ) : Prop :=
  if G=1 then fourAt k u G H 0 ≤ 4*(E:ℤ)+3
  else max (fourAt k u G H (max 0 ((H:ℤ)-2*u)))
    (fourAt k u G H (min (k:ℤ) H)) ≤ 4*(E:ℤ)+3

instance (k u G H E : ℕ) : Decidable (endpointTest k u G H E) := by
  unfold endpointTest
  infer_instance

/-- Exactly the old even/odd pair gate except for its final alternative:
the two-endpoint test implies the old four-rank exactCost gate.
The explicit Gin positivity is used by that implication. -/
def pairGate {s : ℕ} (C : Counts s) (a m : ℕ) (i : Fin s)
    (Gin Gout H : ℕ) : Prop :=
  let k := marks C i
  let B := nextSize C i
  let r := expectedCount a m
  let u := m-k
  let E := r-B-k
  k ≤ m ∧ B ≤ m ∧ inBound C i Gin ∧ outBound C i Gout ∧
    (u+Gin)^2-Gin ≤ E ∧
    2*(m*m-r)+incoming C i ≤ k*(2*m-2)+nextCarry C i ∧
    0 < H ∧ H ≤ m ∧ 2*Gout-1 ≤ H+1 ∧
    (H*(2*m-H) ≤ r-B ∨ (1≤Gin ∧ endpointTest k u Gin H E))

instance {s : ℕ} (C : Counts s) (a m : ℕ) (i : Fin s)
    (Gin Gout H : ℕ) : Decidable (pairGate C a m i Gin Gout H) := by
  unfold pairGate
  infer_instance

def tripleRank (m r0 H : ℕ) : Prop :=
  0 < H ∧ H < m ∧ 3*m+2 ≤ r0 ∧
    (H*(2*m-H) ≤ r0 ∨
      max (H*(2*m-H)+4) (H*(2*(m-1)-H)+2*(m-1)) ≤ 2*(r0-m) ∨
      (4*m-4 ≤ r0 ∧
        max (H*(2*m-H)+4) (H*(2*(m-1)-H)+2*(m-1)) ≤ 3*(r0-m)))

instance (m r0 H : ℕ) : Decidable (tripleRank m r0 H) := by
  unfold tripleRank
  infer_instance

def headGate {s : ℕ} (C : Counts s) (a m : ℕ) (i : Fin s)
    (G H : ℕ) : Prop :=
  let k := marks C i
  let B := nextSize C i
  let r := expectedCount a m
  m ≤ k ∧ 2*k ≤ 3*m-2 ∧ k+B ≤ r ∧ B ≤ m ∧
    inBound C i 1 ∧ outBound C i G ∧
    3*(m*m-r) ≤ k*(2*m-2)+nextCarry C i ∧
    (B=0 ∨ (2*G ≤ H ∧ tripleRank m (r-B) H))

instance {s : ℕ} (C : Counts s) (a m : ℕ) (i : Fin s)
    (G H : ℕ) : Decidable (headGate C a m i G H) := by
  unfold headGate
  infer_instance

def Check (w : Code) : Prop :=
  let s := w.a/2
  let rs := rows w
  let C := counts s rs
  8≤w.a ∧ w.a≤w.m ∧ (∑ i : Fin s,marks C i)=expectedCount w.a w.m ∧
    ∀ i : Fin s,
      let Gin := entry rs i.val 6
      let Gout := entry rs i.val 7
      let H := entry rs i.val 8
      if w.a%2=1 ∧ i.val=0 then headGate C w.a w.m i Gout H
      else pairGate C w.a w.m i Gin Gout H

instance (w : Code) : Decidable (Check w) := by
  unfold Check
  infer_instance

def checkAt (i : ℕ) : Prop := Check (codes[i]?.getD ⟨0,0,0,0,0,0⟩)
instance (i : ℕ) : Decidable (checkAt i) := by unfold checkAt; infer_instance


/-- Fixed six-term arithmetic, avoiding dependent enumeration of Fin 6
and the proof-carrying subtype of nonsingleton groups. -/
def sum6 (f : ℕ → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

theorem sum6_eq (f : Fin 6 → ℕ) :
    (∑ j : Fin 6, f j) =
      f 0+f 1+f 2+f 3+f 4+f 5 := by
  simp [Fin.sum_univ_succ, add_assoc]

theorem sumLarge_eq (f : Fin 6 → ℕ) :
    (∑ j : Large,f j.val)=f 1+f 2+f 3+f 4+f 5 := by
  classical
  have H := Fintype.sum_subtype_add_sum_subtype
    (fun j : Fin 6 => 2 ≤ j.val+1) f
  have hz : (∑ j : {j : Fin 6 // ¬ 2 ≤ j.val+1}, f j.val)=f 0 := by
    let e : {j : Fin 6 // ¬ 2 ≤ j.val+1} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨0, by decide⟩
        left_inv := by
          intro j
          apply Subtype.ext
          apply Fin.ext
          have hp := j.property
          change (0 : ℕ)=j.val.val
          change ¬ 2 ≤ j.val.val+1 at hp
          omega
        right_inv := by intro j; cases j; rfl }
    rw [← e.symm.sum_comp]
    simp [e]
  rw [hz,sum6_eq] at H
  change (∑ j : Large,f j.val)+f 0 = f 0+f 1+f 2+f 3+f 4+f 5 at H
  omega

def ownN (rs : Array (Array ℕ)) (i : ℕ) : ℕ :=
  sum6 (fun j => (j+1)*entry rs i j)

def inN (rs : Array (Array ℕ)) (i : ℕ) : ℕ :=
  sum6 (fun j => (j+1)*j*entry rs i j)

def outN (rs : Array (Array ℕ)) (s i : ℕ) : ℕ :=
  if i+1<s then
    2*entry rs (i+1) 1 + 3*entry rs (i+1) 2 +
    4*entry rs (i+1) 3 + 5*entry rs (i+1) 4 + 6*entry rs (i+1) 5
  else 0

def outCarryN (rs : Array (Array ℕ)) (s i : ℕ) : ℕ :=
  if i+1<s then
    2*entry rs (i+1) 1 + 6*entry rs (i+1) 2 +
    12*entry rs (i+1) 3 + 20*entry rs (i+1) 4 + 30*entry rs (i+1) 5
  else 0

theorem own_eq (s : ℕ) (rs : Array (Array ℕ)) (i : Fin s) :
    marks (counts s rs) i = ownN rs i.val := by
  rw [marks,sum6_eq]
  rfl

theorem incoming_eq (s : ℕ) (rs : Array (Array ℕ)) (i : Fin s) :
    incoming (counts s rs) i = inN rs i.val := by
  rw [incoming,sum6_eq]
  rfl

theorem out_eq (s : ℕ) (rs : Array (Array ℕ)) (i : Fin s) :
    nextSize (counts s rs) i = outN rs s i.val := by
  unfold nextSize outN
  split <;> rename_i h
  · exact sumLarge_eq (fun j : Fin 6 =>
      (j.val+1)*counts s rs ⟨i.val+1,h⟩ j)
  · rfl

theorem outCarry_eq (s : ℕ) (rs : Array (Array ℕ)) (i : Fin s) :
    nextCarry (counts s rs) i = outCarryN rs s i.val := by
  unfold nextCarry outCarryN
  split <;> rename_i h
  · exact sumLarge_eq (fun j : Fin 6 =>
      (j.val+1)*j.val*counts s rs ⟨i.val+1,h⟩ j)
  · rfl

/-- A Boolean implication on each group size. Its truth is
transferred to the original universally quantified group bound. -/
def inB (rs : Array (Array ℕ)) (i G : ℕ) : Bool :=
  (List.range 6).all (fun j => decide (entry rs i j=0 ∨ j+1≤G))

def outB (rs : Array (Array ℕ)) (s i G : ℕ) : Bool :=
  if i+1<s then
    (List.range 5).all (fun j => decide (entry rs (i+1) (j+1)=0 ∨ j+2≤G))
  else true

theorem inB_sound (s : ℕ) (rs : Array (Array ℕ)) (i : Fin s) (G : ℕ)
    (h : inB rs i.val G=true) : inBound (counts s rs) i G := by
  intro j hj
  have H := List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt)
  have D := of_decide_eq_true H
  change entry rs i.val j.val=0 ∨ j.val+1≤G at D
  rcases D with h0|hg
  · change 0<entry rs i.val j.val at hj
    omega
  · exact hg

theorem outB_sound (s : ℕ) (rs : Array (Array ℕ)) (i : Fin s) (G : ℕ)
    (h : outB rs s i.val G=true) : outBound (counts s rs) i G := by
  unfold outBound
  split <;> rename_i hi
  · intro j hj
    have hv := j.val.isLt
    have hp := j.property
    have H : j.val.val-1<5 := by omega
    have hB := h
    unfold outB at hB
    rw [if_pos hi] at hB
    have D := of_decide_eq_true
      (List.all_eq_true.mp hB (j.val.val-1) (List.mem_range.mpr H))
    have he : j.val.val-1+1=j.val.val := by omega
    rw [he] at D
    change 0<entry rs (i.val+1) j.val.val at hj
    rcases D with h0|hg
    · omega
    · omega
  · trivial

def pairB (rs : Array (Array ℕ)) (a m s i Gin Gout H : ℕ) : Bool :=
  let k := ownN rs i
  let B := outN rs s i
  let r := expectedCount a m
  let u := m-k
  let E := r-B-k
  inB rs i Gin && (outB rs s i Gout &&
    decide (k ≤ m ∧ B ≤ m ∧
      (u+Gin)^2-Gin ≤ E ∧
      2*(m*m-r)+inN rs i ≤ k*(2*m-2)+outCarryN rs s i ∧
      0 < H ∧ H ≤ m ∧ 2*Gout-1 ≤ H+1 ∧
      (H*(2*m-H) ≤ r-B ∨ (1 ≤ Gin ∧ endpointTest k u Gin H E))))

def headB (rs : Array (Array ℕ)) (a m s i G H : ℕ) : Bool :=
  let k := ownN rs i
  let B := outN rs s i
  let r := expectedCount a m
  inB rs i 1 && (outB rs s i G &&
    decide (m ≤ k ∧ 2*k ≤ 3*m-2 ∧ k+B ≤ r ∧ B ≤ m ∧
      3*(m*m-r) ≤ k*(2*m-2)+outCarryN rs s i ∧
      (B = 0 ∨ (2*G ≤ H ∧ tripleRank m (r-B) H))))

theorem pairB_sound (s a m : ℕ) (rs : Array (Array ℕ)) (i : Fin s)
    (Gin Gout H : ℕ) (h : pairB rs a m s i.val Gin Gout H=true) :
    pairGate (counts s rs) a m i Gin Gout H := by
  let k := ownN rs i.val
  let B := outN rs s i.val
  let r := expectedCount a m
  let u := m-k
  let E := r-B-k
  change (inB rs i.val Gin && (outB rs s i.val Gout &&
    decide (k ≤ m ∧ B ≤ m ∧
      (u+Gin)^2-Gin ≤ E ∧
      2*(m*m-r)+inN rs i.val ≤ k*(2*m-2)+outCarryN rs s i.val ∧
      0 < H ∧ H ≤ m ∧ 2*Gout-1 ≤ H+1 ∧
      (H*(2*m-H) ≤ r-B ∨ (1 ≤ Gin ∧ endpointTest k u Gin H E)))))=true at h
  obtain ⟨hi,hrest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ho,hnum⟩ := Bool.and_eq_true_iff.mp hrest
  obtain ⟨hk,hB,hc,ht,hpos,hHm,hneed,hg⟩ := of_decide_eq_true hnum
  unfold pairGate
  rw [own_eq,out_eq,incoming_eq,outCarry_eq]
  exact ⟨hk,hB,inB_sound s rs i Gin hi,outB_sound s rs i Gout ho,
    hc,ht,hpos,hHm,hneed,hg⟩

theorem headB_sound (s a m : ℕ) (rs : Array (Array ℕ)) (i : Fin s)
    (G H : ℕ) (h : headB rs a m s i.val G H=true) :
    headGate (counts s rs) a m i G H := by
  let k := ownN rs i.val
  let B := outN rs s i.val
  let r := expectedCount a m
  change (inB rs i.val 1 && (outB rs s i.val G &&
    decide (m ≤ k ∧ 2*k ≤ 3*m-2 ∧ k+B ≤ r ∧ B ≤ m ∧
      3*(m*m-r) ≤ k*(2*m-2)+outCarryN rs s i.val ∧
      (B = 0 ∨ (2*G ≤ H ∧ tripleRank m (r-B) H)))))=true at h
  obtain ⟨hi,hrest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ho,hnum⟩ := Bool.and_eq_true_iff.mp hrest
  obtain ⟨hk,hmax,hfit,hB,hc,hg⟩ := of_decide_eq_true hnum
  unfold headGate
  rw [own_eq,out_eq,outCarry_eq]
  exact ⟨hk,hmax,hfit,hB,inB_sound s rs i 1 hi,outB_sound s rs i G ho,hc,hg⟩

def totalN (rs : Array (Array ℕ)) (s : ℕ) : ℕ :=
  ((List.range s).map (ownN rs)).sum

theorem total_eq (rs : Array (Array ℕ)) (s : ℕ) :
    (∑ i : Fin s, marks (counts s rs) i)=totalN rs s := by
  simp only [own_eq,totalN]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.sum_univ_castSucc,List.range_succ,List.map_append,List.sum_append]
    simp only [Fin.val_castSucc,Fin.val_last,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero]
    rw [ih]

def rowB (w : Code) (rs : Array (Array ℕ)) (i : ℕ) : Bool :=
  let s := w.a/2
  let Gin := entry rs i 6
  let Gout := entry rs i 7
  let H := entry rs i 8
  if w.a%2=1 ∧ i=0 then headB rs w.a w.m s i Gout H
  else pairB rs w.a w.m s i Gin Gout H

def fastCheck (w : Code) : Bool :=
  let rs := rows w
  let s := w.a/2
  decide (8 ≤ w.a ∧ w.a ≤ w.m ∧ totalN rs s = expectedCount w.a w.m) &&
    (List.range s).all (rowB w rs)

theorem fast_sound (w : Code) (h : fastCheck w=true) : Check w := by
  let rs := rows w
  let s := w.a/2
  change (decide (8 ≤ w.a ∧ w.a ≤ w.m ∧ totalN rs s = expectedCount w.a w.m) &&
    (List.range s).all (rowB w rs))=true at h
  obtain ⟨hn,hs⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha,hm,hr⟩ := of_decide_eq_true hn
  refine ⟨ha,hm,?_,?_⟩
  · rw [total_eq]
    exact hr
  · intro i
    have H := List.all_eq_true.mp hs i.val (List.mem_range.mpr i.isLt)
    by_cases hi : w.a%2=1 ∧ i.val=0
    · simp only [rowB,if_pos hi] at H
      dsimp only
      rw [if_pos hi]
      exact headB_sound _ _ _ _ i _ _ H
    · simp only [rowB,if_neg hi] at H
      dsimp only
      rw [if_neg hi]
      exact pairB_sound _ _ _ _ i _ _ _ H

def fastAt (i : ℕ) : Bool := fastCheck (codes[i]?.getD ⟨0,0,0,0,0,0⟩)

/- Boolean computation produces only one equality proof per batch. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_0 :
    ((List.range 15).all (fun j => fastAt (0+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_1 :
    ((List.range 15).all (fun j => fastAt (15+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_2 :
    ((List.range 15).all (fun j => fastAt (30+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_3 :
    ((List.range 15).all (fun j => fastAt (45+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_4 :
    ((List.range 15).all (fun j => fastAt (60+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_5 :
    ((List.range 15).all (fun j => fastAt (75+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_6 :
    ((List.range 15).all (fun j => fastAt (90+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_7 :
    ((List.range 15).all (fun j => fastAt (105+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_8 :
    ((List.range 15).all (fun j => fastAt (120+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_9 :
    ((List.range 15).all (fun j => fastAt (135+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_10 :
    ((List.range 15).all (fun j => fastAt (150+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_11 :
    ((List.range 15).all (fun j => fastAt (165+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_12 :
    ((List.range 15).all (fun j => fastAt (180+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_13 :
    ((List.range 15).all (fun j => fastAt (195+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_14 :
    ((List.range 15).all (fun j => fastAt (210+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_15 :
    ((List.range 15).all (fun j => fastAt (225+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_16 :
    ((List.range 15).all (fun j => fastAt (240+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_17 :
    ((List.range 15).all (fun j => fastAt (255+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_18 :
    ((List.range 15).all (fun j => fastAt (270+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_19 :
    ((List.range 15).all (fun j => fastAt (285+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_20 :
    ((List.range 15).all (fun j => fastAt (300+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_21 :
    ((List.range 15).all (fun j => fastAt (315+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_22 :
    ((List.range 15).all (fun j => fastAt (330+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_23 :
    ((List.range 15).all (fun j => fastAt (345+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_24 :
    ((List.range 15).all (fun j => fastAt (360+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_25 :
    ((List.range 15).all (fun j => fastAt (375+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_26 :
    ((List.range 15).all (fun j => fastAt (390+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_27 :
    ((List.range 15).all (fun j => fastAt (405+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_28 :
    ((List.range 15).all (fun j => fastAt (420+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_29 :
    ((List.range 15).all (fun j => fastAt (435+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_30 :
    ((List.range 15).all (fun j => fastAt (450+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_31 :
    ((List.range 15).all (fun j => fastAt (465+j)))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fast_batch_32 :
    ((List.range 15).all (fun j => fastAt (480+j)))=true := by
  decide +kernel

theorem all_fast (i : Fin 495) : fastAt i.val=true := by
  let n := i.val
  have hn : n<495 := i.isLt
  change fastAt n=true
  by_cases h0 : n<15
  · have H := List.all_eq_true.mp fast_batch_0 (n-0)
        (List.mem_range.mpr (by omega))
    rwa [show 0+(n-0)=n by omega] at H
  by_cases h1 : n<30
  · have H := List.all_eq_true.mp fast_batch_1 (n-15)
        (List.mem_range.mpr (by omega))
    rwa [show 15+(n-15)=n by omega] at H
  by_cases h2 : n<45
  · have H := List.all_eq_true.mp fast_batch_2 (n-30)
        (List.mem_range.mpr (by omega))
    rwa [show 30+(n-30)=n by omega] at H
  by_cases h3 : n<60
  · have H := List.all_eq_true.mp fast_batch_3 (n-45)
        (List.mem_range.mpr (by omega))
    rwa [show 45+(n-45)=n by omega] at H
  by_cases h4 : n<75
  · have H := List.all_eq_true.mp fast_batch_4 (n-60)
        (List.mem_range.mpr (by omega))
    rwa [show 60+(n-60)=n by omega] at H
  by_cases h5 : n<90
  · have H := List.all_eq_true.mp fast_batch_5 (n-75)
        (List.mem_range.mpr (by omega))
    rwa [show 75+(n-75)=n by omega] at H
  by_cases h6 : n<105
  · have H := List.all_eq_true.mp fast_batch_6 (n-90)
        (List.mem_range.mpr (by omega))
    rwa [show 90+(n-90)=n by omega] at H
  by_cases h7 : n<120
  · have H := List.all_eq_true.mp fast_batch_7 (n-105)
        (List.mem_range.mpr (by omega))
    rwa [show 105+(n-105)=n by omega] at H
  by_cases h8 : n<135
  · have H := List.all_eq_true.mp fast_batch_8 (n-120)
        (List.mem_range.mpr (by omega))
    rwa [show 120+(n-120)=n by omega] at H
  by_cases h9 : n<150
  · have H := List.all_eq_true.mp fast_batch_9 (n-135)
        (List.mem_range.mpr (by omega))
    rwa [show 135+(n-135)=n by omega] at H
  by_cases h10 : n<165
  · have H := List.all_eq_true.mp fast_batch_10 (n-150)
        (List.mem_range.mpr (by omega))
    rwa [show 150+(n-150)=n by omega] at H
  by_cases h11 : n<180
  · have H := List.all_eq_true.mp fast_batch_11 (n-165)
        (List.mem_range.mpr (by omega))
    rwa [show 165+(n-165)=n by omega] at H
  by_cases h12 : n<195
  · have H := List.all_eq_true.mp fast_batch_12 (n-180)
        (List.mem_range.mpr (by omega))
    rwa [show 180+(n-180)=n by omega] at H
  by_cases h13 : n<210
  · have H := List.all_eq_true.mp fast_batch_13 (n-195)
        (List.mem_range.mpr (by omega))
    rwa [show 195+(n-195)=n by omega] at H
  by_cases h14 : n<225
  · have H := List.all_eq_true.mp fast_batch_14 (n-210)
        (List.mem_range.mpr (by omega))
    rwa [show 210+(n-210)=n by omega] at H
  by_cases h15 : n<240
  · have H := List.all_eq_true.mp fast_batch_15 (n-225)
        (List.mem_range.mpr (by omega))
    rwa [show 225+(n-225)=n by omega] at H
  by_cases h16 : n<255
  · have H := List.all_eq_true.mp fast_batch_16 (n-240)
        (List.mem_range.mpr (by omega))
    rwa [show 240+(n-240)=n by omega] at H
  by_cases h17 : n<270
  · have H := List.all_eq_true.mp fast_batch_17 (n-255)
        (List.mem_range.mpr (by omega))
    rwa [show 255+(n-255)=n by omega] at H
  by_cases h18 : n<285
  · have H := List.all_eq_true.mp fast_batch_18 (n-270)
        (List.mem_range.mpr (by omega))
    rwa [show 270+(n-270)=n by omega] at H
  by_cases h19 : n<300
  · have H := List.all_eq_true.mp fast_batch_19 (n-285)
        (List.mem_range.mpr (by omega))
    rwa [show 285+(n-285)=n by omega] at H
  by_cases h20 : n<315
  · have H := List.all_eq_true.mp fast_batch_20 (n-300)
        (List.mem_range.mpr (by omega))
    rwa [show 300+(n-300)=n by omega] at H
  by_cases h21 : n<330
  · have H := List.all_eq_true.mp fast_batch_21 (n-315)
        (List.mem_range.mpr (by omega))
    rwa [show 315+(n-315)=n by omega] at H
  by_cases h22 : n<345
  · have H := List.all_eq_true.mp fast_batch_22 (n-330)
        (List.mem_range.mpr (by omega))
    rwa [show 330+(n-330)=n by omega] at H
  by_cases h23 : n<360
  · have H := List.all_eq_true.mp fast_batch_23 (n-345)
        (List.mem_range.mpr (by omega))
    rwa [show 345+(n-345)=n by omega] at H
  by_cases h24 : n<375
  · have H := List.all_eq_true.mp fast_batch_24 (n-360)
        (List.mem_range.mpr (by omega))
    rwa [show 360+(n-360)=n by omega] at H
  by_cases h25 : n<390
  · have H := List.all_eq_true.mp fast_batch_25 (n-375)
        (List.mem_range.mpr (by omega))
    rwa [show 375+(n-375)=n by omega] at H
  by_cases h26 : n<405
  · have H := List.all_eq_true.mp fast_batch_26 (n-390)
        (List.mem_range.mpr (by omega))
    rwa [show 390+(n-390)=n by omega] at H
  by_cases h27 : n<420
  · have H := List.all_eq_true.mp fast_batch_27 (n-405)
        (List.mem_range.mpr (by omega))
    rwa [show 405+(n-405)=n by omega] at H
  by_cases h28 : n<435
  · have H := List.all_eq_true.mp fast_batch_28 (n-420)
        (List.mem_range.mpr (by omega))
    rwa [show 420+(n-420)=n by omega] at H
  by_cases h29 : n<450
  · have H := List.all_eq_true.mp fast_batch_29 (n-435)
        (List.mem_range.mpr (by omega))
    rwa [show 435+(n-435)=n by omega] at H
  by_cases h30 : n<465
  · have H := List.all_eq_true.mp fast_batch_30 (n-450)
        (List.mem_range.mpr (by omega))
    rwa [show 450+(n-450)=n by omega] at H
  by_cases h31 : n<480
  · have H := List.all_eq_true.mp fast_batch_31 (n-465)
        (List.mem_range.mpr (by omega))
    rwa [show 465+(n-465)=n by omega] at H
  have H := List.all_eq_true.mp fast_batch_32 (n-480)
    (List.mem_range.mpr (by omega))
  rwa [show 480+(n-480)=n by omega] at H

theorem all_codes (i : Fin 495) : checkAt i.val := fast_sound _ (all_fast i)


end ResearchVerification.Friedland.SquareH2.CompactCarryFast

end

