import Mathlib

namespace RectangularH3.ElevenCore

/-- The critical deficit bound in ELEVEN §2, after clearing denominators. -/
theorem upper_height_bound (b E : ℚ) (hb : 70 ≤ b)
    (he : E * (3*(b+9)-5) ≤ 11*b*(b+9)) :
    E ≤ 4*(b-6)+13 := by
  have hpos : 0 < 3*(b+9)-5 := by linarith
  have hpoly : 0 ≤ (b-70)*(b+1) := by positivity
  by_contra hn
  have hh := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hpos
  nlinarith

theorem upper_ratio_bounds (b E : ℚ) (hb : 70 ≤ b)
    (hl : 3*b < E)
    (hh : E * (3*(b+9)-5) ≤ 11*b*(b+9)) :
    8/5 < E/(b+9)-1 ∧ E/(b+9) < 11/3 := by
  have hp : 0 < b+9 := by linarith
  have hd : 0 < 3*(b+9)-5 := by linarith
  constructor
  · have h : 13/5 < E/(b+9) := by
      apply (lt_div_iff₀ hp).2
      linarith
    linarith
  · apply (div_lt_iff₀ hp).2
    by_contra hn
    have h := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) (le_of_lt hd)
    nlinarith

theorem upper_width_ratio (b c : ℚ) (hb : 70 ≤ b)
    (hc : 2*(b+9)-5 ≤ c) :
    (b+9)/(c-(b+9)) ≤ 79/74 := by
  have hp : 0 < c-(b+9) := by linarith
  apply (div_le_iff₀ hp).2
  linarith

theorem upper_charge_transfer (u U L : ℚ)
    (hu : 0 < u) (hu1 : 1 ≤ u)
    (hU : 0 < U) (hUb : U ≤ 79/74)
    (hL : 79 ≤ L)
    (hc : 0 < (74/79)*u-1-(14/79)*(u^2-1)) :
    u/U-1 ≥ (14/L)*(u^2-1) := by
  have hLp : 0 < L := by linarith
  have h1 : (74/79)*u ≤ u/U := by
    apply (le_div_iff₀ hU).2
    have h := mul_nonneg (sub_nonneg.mpr hUb) (le_of_lt hu)
    nlinarith
  have h2 : 14/L ≤ (14/79 : ℚ) := by
    apply (div_le_iff₀ hLp).2
    linarith
  have h3 : 0 ≤ u^2-1 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  linarith

#print axioms upper_height_bound
#print axioms upper_ratio_bounds
#print axioms upper_width_ratio
#print axioms upper_charge_transfer

end RectangularH3.ElevenCore
