import CoreFanHigherContact199

namespace RectangularH3.FortyEight.SmallWide

theorem higher_small_contact_le199 {u U x y : ℝ}
    (hu : 1≤u) (hU : 0<U) (hx : 0≤x) (hX : x<1)
    (hy : 0<y) (hyu : y≤u) (hylo : u/(1+U)≤y)
    (hs : (u-y)/(1-x)≤U) :
    higherContactF199 u U x y ≤ u+2+max U (1/u) := by
  have hu' : 0<u := by linarith
  have hx' : 0<1-x := sub_pos.mpr hX
  have hU' : 0<1+U := by linarith
  by_cases hz : 0≤y-1/U
  · have hg := mul_le_mul_of_nonneg_right hs (div_nonneg hz hy.le)
    have heq : higherContactF199 u U x y =
        (1+y)^2/y + ((u-y)/(1-x))*((y-1/U)/y) := by
      unfold higherContactF199
      field_simp [hU.ne',hx'.ne',hy.ne'] <;> ring
    rw [heq]
    calc
      _ ≤ (1+y)^2/y + U*((y-1/U)/y) := add_le_add_left hg _
      _ = y+2+U := by field_simp [hU.ne',hy.ne'] <;> ring
      _ ≤ u+2+max U (1/u) := by linarith [le_max_left U (1/u)]
  · have hrat : u-y ≤ (u-y)/(1-x) := by
      apply (le_div_iff₀ hx').2
      have h := mul_nonneg (sub_nonneg.mpr hyu) hx
      nlinarith
    have hg := mul_le_mul_of_nonpos_right hrat (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz) hy.le)
    have heq : higherContactF199 u U x y =
        (1+y)^2/y + ((u-y)/(1-x))*((y-1/U)/y) := by
      unfold higherContactF199
      field_simp [hU.ne',hx'.ne',hy.ne'] <;> ring
    rw [heq]
    calc
      _ ≤ (1+y)^2/y + (u-y)*((y-1/U)/y) := add_le_add_left hg _
      _ = u+2+1/U+(1-u/U)/y := by field_simp [hU.ne',hy.ne'] <;> ring
      _ ≤ u+2+max U (1/u) := by
        by_cases hc : 0≤1-u/U
        · have hlow : 0<u/(1+U) := div_pos hu' hU'
          have hd := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hlow hylo) hc
          rw [←div_eq_mul_one_div,←div_eq_mul_one_div] at hd
          have he : u+2+1/U+(1-u/U)/(u/(1+U)) = u+1+(1+U)/u := by
            field_simp [hU.ne',hu'.ne',hU'.ne'] <;> ring
          have hm : (1+U)/u≤1+U := (div_le_iff₀ hu').2 (by
            have h := mul_nonneg (sub_nonneg.mpr hu) hU'.le
            nlinarith)
          linarith [le_max_left U (1/u)]
        · have hd := mul_le_mul_of_nonpos_left (one_div_le_one_div_of_le hy hyu) (le_of_not_ge hc)
          rw [←div_eq_mul_one_div,←div_eq_mul_one_div] at hd
          have he : u+2+1/U+(1-u/U)/u = u+2+1/u := by
            field_simp [hU.ne',hu'.ne'] <;> ring
          linarith [le_max_right U (1/u)]

#print axioms higher_small_contact_le199
end RectangularH3.FortyEight.SmallWide
