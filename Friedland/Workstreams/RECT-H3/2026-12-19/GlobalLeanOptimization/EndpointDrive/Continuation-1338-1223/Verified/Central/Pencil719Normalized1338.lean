import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace RectangularH3.PaperPencil

/-- V24 Lemma 7.19, exact normalized inequality. q=E/L, u=rL/E²,
s=K/q², A=1/E², x=(p-g)/L, y=p/E, D=D0/E².
The constraints here are derived from (33),(40), p≤c≤rL/E.
No geometric assertion is hidden in the arithmetic. -/
theorem pencil719_normalized1338 (q u s A x y D : ℚ)
    (hq : 1<q) (hu : 0<u) (hs : 0<s) (hA : 0<A)
    (_hx0 : 0≤x) (hx1 : x<1) (hy0 : 0<y) (hy1 : y<1)
    (hyu : y≤u) (hg : 0<q*y-x)
    (hs1 : 1≤s*(q-1)) (hs2 : u≤s*(q*u-1))
    (hs3 : u≤s*(q-1)*(q*u-1))
    (hD0 : 0≤D) (hD1 : A+u*(x-y)≤D)
    (hD2 : q*D≤y*(q-1+x-q*y))
    (hbad : D+s*(1-x)*(q*y-x)≤y*(1-y)) : False := by
  by_cases hxy : x≤y
  · have h1 : 0≤s*(q-1)*y := by positivity
    have h2 : y≤s*(q-1)*y := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hs1 hy0.le
    have h3 : s*(q-1)*y≤s*(q*y-x) := by
      have ht : (q-1)*y≤q*y-x := by linarith
      calc
        s*(q-1)*y = s*((q-1)*y) := by ring
        _≤s*(q*y-x) := mul_le_mul_of_nonneg_left ht hs.le
    have h4 : y≤s*(q*y-x) := h2.trans h3
    by_cases hEq : x=y
    · have hDz : 0<D := by rw [hEq, sub_self, mul_zero, add_zero] at hD1; exact hA.trans_le hD1
      have hm := mul_le_mul_of_nonneg_left h4 (show 0≤1-y by linarith)
      rw [hEq] at hbad
      rw [hEq] at hm
      nlinarith only [hm, hbad, hDz] 
    · have hxy' : x<y := lt_of_le_of_ne hxy hEq
      have hm : y*(1-y)<y*(1-x) :=
        mul_lt_mul_of_pos_left (by linarith) hy0
      have hn := mul_le_mul_of_nonneg_right h4 (show 0≤1-x by linarith)
      nlinarith only [hm, hn, hD0, hbad]
  · have hxy' : y<x := lt_of_not_ge hxy
    let B : ℚ := (u-y)*(x-y)+(1-x)*((s*q-1)*y-s*x)
    have hBexpr : B=u*(x-y)+s*(1-x)*(q*y-x)-y*(1-y) := by unfold B; ring
    have hBnonneg : 0≤B := by
      by_cases hyux : u*x≤y
      · have hBrace : 0≤(s*q-1)*y-s*x := by
          have hm := mul_nonneg (sub_nonneg.mpr hs2) hy0.le
          have hn := mul_le_mul_of_nonneg_left hyux hs.le
          have haux : 0≤u*((s*q-1)*y-s*x) := by nlinarith only [hm,hn]
          exact nonneg_of_mul_nonneg_right haux hu
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hyu) (sub_nonneg.mpr hxy'.le))
          (mul_nonneg (by linarith) hBrace)
      · have hux : y<u*x := lt_of_not_ge hyux
        have hm : u*(1-x) ≤ u-y := by linarith
        have hBbound : (1-x)*((s*(q-1)-1)*y+(u-s)*(x-y))≤B := by
          have ht := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hxy'.le)
          unfold B
          nlinarith only [ht]
        apply le_trans _ hBbound
        apply mul_nonneg (by linarith)
        by_cases hus : s≤u
        · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) hy0.le)
            (mul_nonneg (sub_nonneg.mpr hus) (sub_nonneg.mpr hxy'.le))
        · have hus' : u<s := lt_of_not_ge hus
          have hbound : q*u*(x-y)<(q-1)*y := by
            have hqpos : 0<q := by linarith
            have hmul := mul_le_mul_of_nonneg_left hD1 hqpos.le
            have hqa : 0<q*A := mul_pos hqpos hA
            have hgy : 0<y*(q*y-x) := mul_pos hy0 hg
            nlinarith only [hmul,hqa,hD2,hgy]
          have hmul := mul_le_mul_of_nonneg_left hbound.le (sub_nonneg.mpr hus'.le)
          have hpos := mul_nonneg (sub_nonneg.mpr hs3) hy0.le
          have haux : 0≤q*u*((s*(q-1)-1)*y+(u-s)*(x-y)) := by
            nlinarith only [hmul,hpos]
          exact nonneg_of_mul_nonneg_right haux (mul_pos (by linarith) hu)
    linarith only [hBexpr,hBnonneg,hD1,hbad,hA]

#print axioms pencil719_normalized1338
end RectangularH3.PaperPencil
