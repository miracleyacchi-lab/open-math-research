import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace RectangularH3.HigherScalarBoundary

theorem one_large_contact {U W : ℚ} (hU0 : 0 < U) (hU : U ≤ 1) :
    W*((1:ℚ)^2-1) ≤ 1/U-1 := by
  have h : 1 ≤ 1/U := (le_div_iff₀ hU0).mpr (by simpa using hU)
  simpa using (sub_nonneg.mpr h)

theorem one_actual_U_lt_one {a b E U : ℚ} (ha : 9 ≤ a) (hb : 350 ≤ b)
    (hE : E = 2*(a+b-2))
    (hU : U < (E+1)/(a*b-2*(E+1))) : U < 1 := by
  have h : 3*(E+1) < a*b := by
    have hn := mul_nonneg (show 0 ≤ a-9 by linarith) (show 0 ≤ b-6 by linarith)
    nlinarith only [hE,hb,hn]
  have hd : 0 < a*b-2*(E+1) := by linarith
  have hdiv : (E+1)/(a*b-2*(E+1)) < 1 := by
    apply (div_lt_iff₀ hd).mpr
    linarith
  exact hU.trans hdiv

theorem nine_lower {b E : ℚ} (hb : 0 < b) (hz : 3 - 1/b < E/b) :
    2 - 22/(b+7) < E/(b+7)-1 := by
  have hL : 0 < b+7 := by linarith
  have h : 3*b-1 < E := by
    have hh := (lt_div_iff₀ hb).mp hz
    rwa [sub_mul, div_mul_cancel₀ _ hb.ne'] at hh
  have h' : ((2:ℚ)+1-22/(b+7))*(b+7) < E := by
    have he : ((2:ℚ)+1-22/(b+7))*(b+7) = 3*b-1 := by
      rw [sub_mul, div_mul_cancel₀ _ hL.ne']
      ring
    rwa [he]
  linarith only [(lt_div_iff₀ hL).mpr h']

theorem nine_large_contact {b E U : ℚ}
    (hb : 350 ≤ b) (hE : E ≤ 3*b) (hz : 3 - 1/b < E/b)
    (hU : 1 < U) (hU' : U < 1003/1000) :
    let u := E/(b+7)-1
    (11/(b+7))*(u^2-1) ≤ u/U-1 := by
  let u := E/(b+7)-1
  have hb0 : 0 < b := by linarith
  have hL : 0 < b+7 := by linarith
  have h1 : 193/100 < u := by
    have h : 22/(b+7) < (7:ℚ)/100 := by
      apply (div_lt_iff₀ hL).mpr
      linarith
    linarith only [nine_lower hb0 hz,h]
  have h2 : u ≤ 2 := by
    have h : E/(b+7) ≤ 3 := (div_le_iff₀ hL).mpr (by linarith)
    linarith only [h]
  have h3 : 192/100 < u/U := by
    apply (lt_div_iff₀ (by linarith : 0 < U)).mpr
    linarith
  have h4 : u^2-1 ≤ 3 := by
    nlinarith only [mul_nonneg (show 0 ≤ 2-u by linarith) (show 0 ≤ 2+u by linarith)]
  have h5 : 11/(b+7) * (u^2-1) ≤ 11/(b+7)*3 :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 : 11/(b+7)*3 < (92:ℚ)/100 := by
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hL).mpr
    linarith
  change 11/(b+7)*(u^2-1) ≤ u/U-1
  linarith

theorem nine_threshold_from_U {a b E U : ℚ}
    (ha : 9 ≤ a) (haCase : a = 9 ∨ 10 ≤ a)
    (hb : 350 ≤ b) (hE : E ≤ 3*b) (hU : 1 < U)
    (hbound : U < (E+1)/(a*b-2*(E+1))) :
    a = 9 ∧ 3-1/b < E/b := by
  have hb0 : 0 < b := by linarith
  have h9 : 9*b ≤ a*b := mul_le_mul_of_nonneg_right ha hb0.le
  have hd : 0 < a*b-2*(E+1) := by linarith
  have h : a*b < 3*(E+1) := by
    have hh := (lt_div_iff₀ hd).mp (hU.trans hbound)
    linarith
  have ha9 : a = 9 := by
    rcases haCase with he | hle
    · exact he
    · have h10 : 10*b ≤ a*b := mul_le_mul_of_nonneg_right hle hb0.le
      linarith
  refine ⟨ha9, (lt_div_iff₀ hb0).mpr ?_⟩
  have hh : (3-1/b)*b = 3*b-1 := by rw [sub_mul, div_mul_cancel₀ _ hb0.ne']
  rw [hh]
  rw [ha9] at h
  linarith

#print axioms one_large_contact
#print axioms one_actual_U_lt_one
#print axioms nine_lower
#print axioms nine_large_contact
#print axioms nine_threshold_from_U
end RectangularH3.HigherScalarBoundary
