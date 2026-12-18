import CoreFanContactCharge199

/-! The normalized inequalities are obtained from the literal dimensions
H = E-(w+g), p_Z = w+g. The positive one in the movement charge survives
division, including when p_Z is the full support. -/
namespace RectangularH3.FortyEight.SmallWide

theorem higher_normalize_charge199 {l e c r w g f : ℝ}
    (hl : 0<l) (hc : l<c) (hw : 0<w) (hr : c*(e/l)≤r)
    (h : f*(l-w)*g + max 0 (1+r*w-c*(w+g)) ≤ (w+g)*(e-(w+g))) :
    higherCharge199 (e/l-1) (l/(c-l)) (w/l) (g/w) f (1/(l*w)) := by
  have hden : 0<l*w := mul_pos hl hw
  have hcl : 0<c-l := sub_pos.mpr hc
  let D := l*w
  have fdiv : f*(l-w)*g/D = f*(1-w/l)*(g/w) := by
    dsimp [D]
    field_simp [hl.ne',hw.ne'] <;> ring
  have gdiv : (w+g)*(e-(w+g))/D =
      (1+g/w)*((e/l)-w/l*(1+g/w)) := by
    dsimp [D]
    field_simp [hl.ne',hw.ne'] <;> ring
  have hd : 1/(l*w)+(1+1/(l/(c-l)))*(e/l-1-g/w) =
      (1+(c*(e/l))*w-c*(w+g))/D := by
    dsimp [D]
    field_simp [hl.ne',hw.ne',hcl.ne'] <;> ring
  have small_charge : (1+(c*(e/l))*w-c*(w+g))/D ≤ (1+r*w-c*(w+g))/D := by
    apply div_le_div_of_nonneg_right _ hden.le
    linarith [mul_le_mul_of_nonneg_right hr hw.le]
  have hdiv := div_le_div_of_nonneg_right h hden.le
  rw [add_div,fdiv,gdiv] at hdiv
  have hm (v : ℝ) : max 0 v / D = max 0 (v/D) := by
    rcases le_total v 0 with hn | hp
    · rw [max_eq_left hn,max_eq_left (div_nonpos_of_nonpos_of_nonneg hn hden.le),zero_div]
    · rw [max_eq_right hp,max_eq_right (div_nonneg hp hden.le)]
  rw [hm] at hdiv
  unfold higherCharge199
  rw [hd,sub_add_cancel]
  exact (add_le_add_right (max_le_max_left 0 small_charge) _).trans hdiv

#print axioms higher_normalize_charge199
end RectangularH3.FortyEight.SmallWide
