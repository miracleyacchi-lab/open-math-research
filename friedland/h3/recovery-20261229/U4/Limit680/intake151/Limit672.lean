import Width671
namespace RectangularH3.Upper.Ridge
set_option Elab.async false
set_option maxHeartbeats 27000000
set_option maxRecDepth 128000

/-- V22–V24, Lemma 7.28 and §8.112. All divisions are eliminated.
    For large widths (49) has zero loss δ, and (50) has B₁ = 0.
    These two geometric inputs are explicit hypotheses. -/
theorem large672 {l e c k w p D : ℤ}
    (hl : 0<l) (he : 2*l≤e) (hc : l<c)
    (hw : 0≤w) (hm : w≤l) (hp : w≤p)
    (h51a : e*e≤k*l*(e-l)) (h51b : l*l≤((k-1)*l-e)*(c-l))
    (h98 : l*l≤(e-l)*(c-l))
    (d : 0≤D) (h48 : c*(e*w-l*p)<l*D)
    (h49 : D+(p-w)*(l-w)≤w*(e-p))
    (h50 : D+k*(l-w)*(p-w)≤p*(e-p)) : False := by
  have a : 0<e-l := by omega
  have b : 0<c-l := by omega
  have en : 0≤e := by omega
  have m : 0≤l-w := by omega
  have g : 0≤p-w := by omega
  have pn : 0≤p := by omega
  have pay := mul_nonneg (sub_nonneg.mpr h51a) (mul_nonneg m g)
  have upper := mul_le_mul_of_nonneg_left h50 (mul_nonneg a.le hl.le)
  by_cases left : e*w-l*p<0
  · have pos := mul_pos (show 0<e*(l-w)+(e-l)*p by
      by_cases h : p=0
      · subst p;linarith only [left,mul_nonneg en hw]
      exact add_pos_of_nonneg_of_pos (mul_nonneg en m) (mul_pos a (by omega)))
      (neg_pos.mpr left)
    linarith only [upper,pay,pos,mul_nonneg (mul_nonneg a.le hl.le) d]
  have z := le_of_not_gt left
  have zz := sq_nonneg (e*w-l*p)
  by_cases big : e≤c
  · have high := mul_le_mul_of_nonneg_left upper hl.le
    have low := mul_lt_mul_of_pos_left h48 (mul_pos a hl)
    have lin := mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr big)
      hl.le) a.le) (mul_nonneg (mul_nonneg (show 0≤e-2*l by omega) en) m)) z
    linarith only [high,low,mul_nonneg hl.le pay,lin,mul_nonneg a.le zz]
  have gap : 0≤l*w*(l-w)-(c-l)*(e*w-l*p) := by
    linarith only [h48,mul_le_mul_of_nonneg_left h49 hl.le]
  have cost := mul_le_mul_of_nonneg_left h50 (mul_nonneg b.le (mul_nonneg hl.le hl.le))
  have low := mul_lt_mul_of_pos_left h48 (mul_pos b hl)
  have step := mul_nonneg (sub_nonneg.mpr h51b) (mul_nonneg hl.le (mul_nonneg m g))
  have extra := mul_nonneg (mul_nonneg (show 0≤e-c by omega) hl.le) gap
  have more := mul_nonneg (mul_nonneg (sub_nonneg.mpr h98) m) z
  linarith only [cost,low,step,extra,more,mul_nonneg b.le zz]

#print axioms large672
end RectangularH3.Upper.Ridge
