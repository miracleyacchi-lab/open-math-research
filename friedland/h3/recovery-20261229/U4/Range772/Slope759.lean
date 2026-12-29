import Finite756
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 CrossRange V24U2
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 130000

/-- A width-dependent replacement for the constant rate in the small-width
    part of (99). The slope consumes at most 5/8 of one width unit. -/
theorem slope759 {l e c w p D B : ℤ}
    (hl : 0<l) (he : l<e) (hw : 0≤w) (hm : w≤l) (hp : w≤p)
    (low : e*e*(8*l-5*w)≤8*l*(e-l)*B)
    (high : (5*e-25*l)*(e*w)≤32*(c*(e-l)-e*l)*l)
    (pos : 0≤D) (h48 : c*(e*w-l*p)<l*D)
    (h99 : D+B*(p-w)≤p*(e-p)) : False := by
  have a:0<e-l:=by omega
  have en:0≤e:=by omega
  have m:0≤l-w:=by omega
  have g:0≤p-w:=by omega
  have spare:=mul_le_mul_of_nonneg_right low g
  by_cases left:e*w-l*p<0
  · have coeff:0<e*(l-w)+(e-l)*p:=by
      by_cases h:p=0
      · subst p;linarith only [left,mul_nonneg en hw]
      exact add_pos_of_nonneg_of_pos (mul_nonneg en m) (mul_pos a (by omega))
    have s:=mul_pos coeff (neg_pos.mpr left)
    have up:=mul_le_mul_of_nonneg_left h99 (mul_nonneg hl.le a.le)
    have paid:=mul_nonneg (mul_nonneg hl.le a.le) pos
    have saved:=mul_nonneg (mul_nonneg (mul_nonneg en en) hw) g
    linarith only [up,s,spare,paid,saved]
  let X:=e*w-l*p
  let A:=e*w
  have ok:0≤8*X^2*4-39*A*X+12*A^2:=by
    linarith only [sq_nonneg (64*X-39*A),sq_nonneg A]
  have money:=mul_lt_mul_of_pos_left h48 (mul_pos hl a)
  have upper:=mul_le_mul_of_nonneg_left h99 (mul_nonneg (mul_nonneg hl.le hl.le) a.le)
  have save:=mul_le_mul_of_nonneg_left spare hl.le
  have quad:=mul_nonneg a.le ok
  have slack:=mul_le_mul_of_nonneg_right high (le_of_not_gt left)
  unfold A X at quad
  linarith only [money,upper,save,quad,slack]
#print axioms slope759
end RectangularH3.Upper.Ridge
