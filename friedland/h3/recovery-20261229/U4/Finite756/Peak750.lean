import Finite749
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 CrossRange V24U2
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 130000

/-- Retain the square of the discrepancy in the lower envelope.
    The linear coefficient may be negative near c = 2L. -/
theorem square750 {T A X H G : ℤ} (t:0≤T) (a:0≤A) (x:0≤X)
    (ceil:100*A≤214*T) (coeff:296*T≤100*H+400*A) (margin:93*T*A≤100*G) :
    0 ≤ H*X+G+4*(X*X) := by
  have line:-(21*A)≤8*H:=by linarith only [ceil,coeff,t]
  have paid:=mul_le_mul_of_nonneg_right line x
  have area:=mul_le_mul_of_nonneg_right ceil a
  have z:=sq_nonneg (64*X-21*A)
  linarith only [margin,area,paid,z,mul_nonneg a t]

theorem small750 {l e c w p D B : ℤ}
    (hl : 0<l) (he : 110*l≤e) (hw : 0≤w) (hm : 50*w≤l) (hp : w≤p)
    (low : (4*e+5*l)*(l-w)≤4*l*B)
    (high : 100*(e*w)≤214*(l*l)) (cc:199*l≤100*c)
    (pos : 0≤D) (h48 : c*(e*w-l*p)<l*D)
    (h99 : D+B*(p-w)≤p*(e-p)) : False := by
  let n:=4*e+5*l
  let d:=4*l
  have hd:0<d:=by unfold d;omega
  have a:0<e-l:=by omega
  have en:0≤e:=by omega
  have m:0≤l-w:=by omega
  have g:0≤p-w:=by omega
  have pn:0≤p:=by omega
  have spare:=mul_nonneg (sub_nonneg.mpr low) g
  have gain:d*(e*e)≤n*l*(e-l):=by
    unfold d n
    linarith only [mul_nonneg (mul_nonneg hl.le hl.le) (show 0≤e-5*l by omega)]
  by_cases left:e*w-l*p<0
  · have upper:=mul_le_mul_of_nonneg_left h99 (mul_nonneg (mul_nonneg a.le hd.le) hl.le)
    have coeff:0<e*(l-w)+(e-l)*p:=by
      by_cases h:p=0
      · subst p;linarith only [left,mul_nonneg en hw]
      exact add_pos_of_nonneg_of_pos (mul_nonneg en m) (mul_pos a (by omega))
    have s:=mul_pos hd (mul_pos coeff (neg_pos.mpr left))
    have repair:=mul_nonneg (mul_nonneg a.le hl.le) spare
    have base:=mul_nonneg (mul_nonneg (mul_nonneg a.le hd.le) hl.le) pos
    have gain':=mul_nonneg (sub_nonneg.mpr gain) (mul_nonneg m g)
    unfold n d at *
    linarith only [upper,s,repair,base,gain']
  have cost:=mul_le_mul_of_nonneg_left h99 (mul_nonneg hd.le (mul_nonneg hl.le hl.le))
  have money:=mul_lt_mul_of_pos_left h48 (mul_pos hd hl)
  have repair:=mul_nonneg (mul_nonneg hl.le hl.le) spare
  have main:0≤ (d*(c-e)*l+(2*e*d-n*l)*(l-w))*(e*w-l*p)+
      (n*l*(e-l)-d*(e*e))*((l-w)*w)+d*((e*w-l*p)*(e*w-l*p)):=by
    have v:=square750 (T:=l*l) (A:=e*w) (X:=e*w-l*p)
      (H:=4*c*l-5*l*l-4*e*w+5*l*w) (G:=l*(e-5*l)*(l-w)*w)
      (mul_nonneg hl.le hl.le) (mul_nonneg en hw) (by omega) high
      (by linarith only [mul_le_mul_of_nonneg_left cc hl.le, mul_nonneg hl.le hw])
      (by
        have u:=mul_le_mul_of_nonneg_left (show 49*l≤50*(l-w) by omega)
          (mul_nonneg (show 0≤e-5*l by omega) hw)
        have z:=mul_le_mul_of_nonneg_right he (mul_nonneg hl.le hw)
        linarith only [mul_le_mul_of_nonneg_left u hl.le,mul_le_mul_of_nonneg_left z hl.le,mul_nonneg (mul_nonneg hl.le hl.le) (mul_nonneg hl.le hw)])
    unfold n d
    linarith only [mul_nonneg hl.le v]
  unfold n d at *
  linarith only [cost,money,repair,main]
#print axioms small750
end RectangularH3.Upper.Ridge
