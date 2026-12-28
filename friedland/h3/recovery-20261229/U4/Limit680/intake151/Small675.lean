import Impossible674
namespace RectangularH3.Upper.Ridge
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 128000

/-- Low widths, §8.112, (99)–(100) with H=0. K=n/d. -/
theorem small675 {l e c w p D d n B W : ℤ}
    (hl : 0<l) (he : 2*l≤e) (hw : 0≤w) (hm : w≤l) (hp : w≤p)
    (hd : 0<d) (low : n*(l-w)≤d*B)
    (gain : d*(e*e)≤n*l*(e-l)) (top : n*l≤2*e*d)
    (cap : n*l*l+2*e*d*W≤d*l*(e+c)+n*l*W) (range : w≤W)
    (pos : 0≤D) (h48 : c*(e*w-l*p)<l*D)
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
  have coeff : 0≤d*(c-e)*l+(2*e*d-n*l)*(l-w) := by
    linarith only [cap,mul_nonneg (sub_nonneg.mpr top) (sub_nonneg.mpr range)]
  have main := mul_nonneg coeff (le_of_not_gt left)
  have cost := mul_le_mul_of_nonneg_left h99 (mul_nonneg hd.le (mul_nonneg hl.le hl.le))
  have money := mul_lt_mul_of_pos_left h48 (mul_pos hd hl)
  have gain' := mul_nonneg (sub_nonneg.mpr gain) (mul_nonneg m hw)
  have repair := mul_nonneg (mul_nonneg hl.le hl.le) spare
  linarith only [cost,money,repair,gain',main,mul_nonneg hd.le (sq_nonneg (e*w-l*p))]

#print axioms small675
end RectangularH3.Upper.Ridge
