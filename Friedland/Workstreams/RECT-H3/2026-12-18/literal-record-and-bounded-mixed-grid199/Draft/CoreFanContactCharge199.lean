import CoreFanSmallContact199

/-! Consume the explicit HIGHER §1 charge, normalized by L*w, at the
two dominance margins. The positive charge is retained in the strict
small-contact conclusion. -/
namespace RectangularH3.FortyEight.SmallWide

noncomputable def higherCharge199 (u U x y k eps : ℝ) : Prop :=
  k*(1-x)*y + max 0 (eps+(1+1/U)*(u-y)) ≤
    (1+y)*(u+1-x*(1+y))

theorem higher_contact_of_charge_lt199 {u U x y k eps : ℝ}
    (hU : 0<U) (hX : x<1) (hy : 0<y) (he : 0<eps)
    (hq : higherCharge199 u U x y k eps) :
    k < higherContactF199 u U x y := by
  have hx' : 0<1-x := sub_pos.mpr hX
  have hpos : 0<(1-x)*y := mul_pos hx' hy
  have hbound := le_max_right (0:ℝ) (eps+(1+1/U)*(u-y))
  have hmul : k*((1-x)*y) <
      (1+y)*(u+1-x*(1+y))-(1+1/U)*(u-y) := by
    unfold higherCharge199 at hq
    linarith
  refine ((lt_div_iff₀ hpos).mpr hmul).trans_eq ?_
  unfold higherContactF199
  field_simp [hU.ne',hx'.ne',hy.ne'] <;> ring

theorem higher_contact_of_charge_le199 {u U x y k eps : ℝ}
    (hu : 0<u) (hx : 0≤x) (hX : x<1) (hyu : u≤y)
    (hq : higherCharge199 u U x y k eps) :
    k ≤ (u+1)^2/u := by
  have hpos : 0<(1-x)*y := mul_pos (sub_pos.mpr hX) (hu.trans_le hyu)
  have hbound := le_max_left (0:ℝ) (eps+(1+1/U)*(u-y))
  have hmul : k*((1-x)*y) ≤ (1+y)*(u+1-x*(1+y)) := by
    unfold higherCharge199 at hq
    linarith
  exact ((le_div_iff₀ hpos).mpr hmul).trans (higher_contact_upper_branch199 hu hx hX hyu)

theorem higher_contact_of_charge_upper_strict199 {u U x y k eps : ℝ}
    (hu : 0<u) (hx : 0≤x) (hX : x<1) (hyu : u≤y) (he : 0<eps)
    (hq : higherCharge199 u U x y k eps) :
    k < (u+1)^2/u := by
  rcases hyu.eq_or_lt with rfl | hyu
  · have hpos : 0<(1-x)*u := mul_pos (sub_pos.mpr hX) hu
    have hm : k*((1-x)*u) < (1+u)*(u+1-x*(1+u)) := by
      unfold higherCharge199 at hq
      simp only [sub_self,mul_zero,add_zero] at hq
      linarith [le_max_right (0:ℝ) eps]
    exact ((lt_div_iff₀ hpos).mpr hm).trans_le (higher_contact_upper_branch199 hu hx hX le_rfl)
  · have hy := hu.trans hyu
    have hx' := sub_pos.mpr hX
    have hpos : 0<(1-x)*y := mul_pos hx' hy
    have hm : k*((1-x)*y) ≤ (1+y)*(u+1-x*(1+y)) := by
      unfold higherCharge199 at hq
      linarith [le_max_left (0:ℝ) (eps+(1+1/U)*(u-y))]
    have hd : (u+1)-x*(1+y) ≤ (1-x)*(u+1) := by
      nlinarith [mul_le_mul_of_nonneg_left hyu.le hx]
    calc
      k ≤ _ := (le_div_iff₀ hpos).mpr hm
      _ ≤ (1+y)*((1-x)*(u+1))/((1-x)*y) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by linarith)) hpos.le
      _ = (u+1)*(1+1/y) := by field_simp [hx'.ne',hy.ne'] <;> ring
      _ < (u+1)*(1+1/u) := mul_lt_mul_of_pos_left
        (add_lt_add_right (one_div_lt_one_div_of_lt hu hyu) 1) (by linarith)
      _ = (u+1)^2/u := by field_simp [hu.ne'] <;> ring

theorem higher_small_charge_impossible199 {u U x y k eps : ℝ}
    (hu : 1≤u) (hU : 0<U) (hx : 0≤x) (hX : x<1) (hy : 0<y)
    (hylo : u/(1+U)≤y) (he : 0<eps)
    (_tight : y<u → (u-y)/(1-x)≤U) (hk : u+2+max U (1/u)≤k)
    (hq : higherCharge199 u U x y k eps) : False := by
  have hu' : 0<u := by linarith
  by_cases h : y<u
  · have hlt := higher_contact_of_charge_lt199 hU hX hy he hq
    have hle := higher_small_contact_le199 hu hU hx hX hy h.le hylo (_tight h)
    linarith
  · have hlt := higher_contact_of_charge_upper_strict199 hu' hx hX (le_of_not_gt h) he hq
    have h0 : (u+1)^2/u=u+2+1/u := by field_simp [hu'.ne'] <;> ring
    linarith [le_max_right U (1/u)]

theorem higher_large_charge_impossible199 {u U x y k eps : ℝ}
    (hu : 0<u) (hU : 0<U) (hx : 0≤x) (hX : x<1) (hy : 0<y)
    (he : 0<eps) (hmargin : x*(u^2-1)≤u/U-1) (hk : (u+1)^2/u<k)
    (hq : higherCharge199 u U x y k eps) : False := by
  by_cases h : y<u
  · have hlt := higher_contact_of_charge_lt199 hU hX hy he hq
    exact (not_lt_of_ge (higher_large_contact_le199 hu hU hx hX hy h.le hmargin))
      (hk.trans hlt)
  · exact (not_lt_of_ge (higher_contact_of_charge_le199 hu hx hX (le_of_not_gt h) hq)) hk

#print axioms higher_small_charge_impossible199
#print axioms higher_large_charge_impossible199
end RectangularH3.FortyEight.SmallWide
