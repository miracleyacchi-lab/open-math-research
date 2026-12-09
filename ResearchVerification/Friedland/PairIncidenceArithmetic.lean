import Mathlib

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

#print axioms pencil_codimension
#print axioms residual_four_bound
#print axioms schur_closed_bound
#print axioms common_factor_budget

end ResearchVerification.Friedland.PairIncidenceArithmetic
