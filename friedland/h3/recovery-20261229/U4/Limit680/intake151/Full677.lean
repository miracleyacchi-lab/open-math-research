import Paper676
namespace RectangularH3.Upper.Ridge
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 128000

/-- Charge the possibly negative coefficient of Δ to the G term in (100). -/
theorem charge677 {l c w p e d D u H G : ℤ}
    (hl : 0<l) (hc : l<c) (en : 0≤e) (hw : 0≤w)
    (hd : 0<d) (hm : d≤l-w) (hu : 0≤u) (hh : 0≤H)
    (z : 0≤e*w-l*p) (h48 : c*(e*w-l*p)<l*D)
    (h49 : D+(p-w)*(l-w)≤w*(e-p)+u*(p-w))
    (h100 : H*(l*d+u*e)≤G*d*(c-l)) :
    H*(e*w-l*p)≤G*(l-w)*w := by
  have edge : (c-l)*(e*w-l*p) ≤ l*w*(l-w)+u*(l*(p-w)) := by
    linarith only [h48,mul_le_mul_of_nonneg_left h49 hl.le]
  have slot : l*(p-w)≤e*w := by linarith only [z,mul_nonneg hl.le hw]
  have extra := mul_le_mul_of_nonneg_left slot (mul_nonneg hu hd.le)
  have slack := mul_le_mul_of_nonneg_left hm (mul_nonneg (mul_nonneg hu en) hw)
  have price : (d*(c-l))*(e*w-l*p) ≤ (l*d+u*e)*(l-w)*w := by
    linarith only [mul_le_mul_of_nonneg_left edge hd.le,extra,slack]
  apply le_of_mul_le_mul_left _ (mul_pos hd (sub_pos.mpr hc))
  have q := mul_le_mul_of_nonneg_right h100 (mul_nonneg (hd.le.trans hm) hw)
  linarith only [mul_le_mul_of_nonneg_left price hh,q]

/-- (99) and (100) together with the δ ≤ k−2 part of (49). -/
theorem full677 {l e c w p D d n B W u H : ℤ}
    (hl : 0<l) (he : 2*l≤e) (hw : 0≤w) (hm : w≤l) (hp : w≤p)
    (hd : 0<d) (low : n*(l-w)≤d*B)
    (gain : d*(e*e)≤n*l*(e-l)) (top : n*l≤2*e*d)
    (cap : n*l*l+2*e*d*W≤d*l*(e+c)+n*l*W+H) (range : w≤W)
    (pos : 0≤D) (h48 : c*(e*w-l*p)<l*D)
    (hc : l<c) (md : d≤l-w) (hu : 0≤u) (hh : 0≤H)
    (h49 : D+(p-w)*(l-w)≤w*(e-p)+u*(p-w))
    (h100 : H*(l*d+u*e)≤(n*l*(e-l)-d*(e*e))*d*(c-l))
    (h99 : D+B*(p-w)≤p*(e-p)) : False := by
  have a : 0<e-l := by omega
  have en : 0≤e := by omega
  have m : 0≤l-w := by omega
  have g : 0≤p-w := by omega
  have pn : 0≤p := by omega
  have spare := mul_nonneg (sub_nonneg.mpr low) g
  by_cases left : e*w-l*p<0
  · have upper := mul_le_mul_of_nonneg_left h99 (mul_nonneg (mul_nonneg a.le hd.le) hl.le)
    have coeff : 0<e*(l-w)+(e-l)*p := by
      by_cases h : p=0
      · subst p; linarith only [left,mul_nonneg en hw]
      exact add_pos_of_nonneg_of_pos (mul_nonneg en m) (mul_pos a (by omega))
    have s := mul_pos hd (mul_pos coeff (neg_pos.mpr left))
    have repair := mul_nonneg (mul_nonneg a.le hl.le) spare
    have base := mul_nonneg (mul_nonneg (mul_nonneg a.le hd.le) hl.le) pos
    have gain' := mul_nonneg (sub_nonneg.mpr gain) (mul_nonneg m g)
    linarith only [upper,s,repair,base,gain']
  have coeff : 0≤d*(c-e)*l+(2*e*d-n*l)*(l-w)+H := by
    linarith only [cap,mul_nonneg (sub_nonneg.mpr top) (sub_nonneg.mpr range)]
  have main := mul_nonneg coeff (le_of_not_gt left)
  have cost := mul_le_mul_of_nonneg_left h99 (mul_nonneg hd.le (mul_nonneg hl.le hl.le))
  have money := mul_lt_mul_of_pos_left h48 (mul_pos hd hl)
  have gain' := charge677 hl hc en hw hd md hu hh (le_of_not_gt left) h48 h49 h100
  have repair := mul_nonneg (mul_nonneg hl.le hl.le) spare
  linarith only [cost,money,repair,gain',main,mul_nonneg hd.le (sq_nonneg (e*w-l*p))]

#print axioms charge677
#print axioms full677
end RectangularH3.Upper.Ridge
