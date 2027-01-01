import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 7000000
/-- Strengthen the two parts of BlockZ.priceZ. Keep the positive term
    (5dl-E²)mg on the short range instead of imposing 32w ≤ l. -/
theorem price68 {E l r c w p D:ℤ}
    (lp:0<l) (lo:2*l≤E) (high:E≤3*l)
    (left:2*E≤5*l ∨ E*l≤(r-E)*(4*l-E)) (right:E*E≤r*(E-l))
    (budget:c*E≤r*l) (wp:0≤w) (wg:w≤p) (wl:w≤l) (pe:p≤E)
    (nn:0≤D) (low:1+r*w≤D+c*p):
    (D+p*l≤w*(E+l-w) → p*(E-p)<D+5*(l-w)*(p-w)) ∧
    (20*(E-l)*l+E*(E-2*l)*w≤l*l*(l-w) → p*(E-p)+20*(p-w)<D+5*(l-w)*(p-w)):=by
  have hi:E≤3*l:=by omega
  let A:=w*E-p*l
  let m:=l-w
  let g:=p-w
  let d:=E-l
  let z:=E-p
  let N:=5*d*l-E*E
  have ep:0<E:=by omega
  have pp:0≤p:=by omega
  have dp:0<d:=by unfold d;omega
  have mn:0≤m:=by unfold m;omega
  have gn:0≤g:=by unfold g;omega
  have zn:0≤z:=by unfold z;omega
  have ca:r*A<E*D:=by
    dsimp [A]
    nlinarith only [ep,mul_le_mul_of_nonneg_left low ep.le,mul_le_mul_of_nonneg_right budget pp]
  have cash:l*l≤N:=by
    dsimp [N,d]
    nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr high)]
  have val:d*l*(D+5*m*g-p*z)=d*l*D-A*(l*z+E*g)+N*m*g:=by
    dsimp [A,m,g,d,z,N];ring
  change (D+p*l≤w*(E+l-w)→p*z<D+5*m*g) ∧
    (20*d*l+E*(E-2*l)*w≤l*l*m→p*z+20*g<D+5*m*g)
  rcases lt_or_ge A 0 with neg|an
  · have gp:0<g:=by
      by_contra! bad
      have pw:p=w:=by dsimp [g] at *;omega
      dsimp [A] at neg
      rw [pw] at neg
      nlinarith only [neg,mul_nonneg wp (show 0≤E-l by omega)]
    have strong:0<d*l*D-A*(l*z+E*g):=by
      nlinarith only [mul_nonneg (mul_pos dp lp).le nn,
        mul_neg_of_neg_of_pos neg (add_pos_of_nonneg_of_pos (mul_nonneg lp.le zn) (mul_pos ep gp))]
    have extra:=mul_le_mul_of_nonneg_right cash (mul_nonneg mn gn)
    constructor
    · intro _
      apply lt_of_mul_lt_mul_left _ (mul_pos dp lp).le
      nlinarith only [val,strong,extra,mul_nonneg (sq_nonneg l) (mul_nonneg mn gn)]
    intro safe
    apply lt_of_mul_lt_mul_left _ (mul_pos dp lp).le
    have big:20*d*l≤l*l*m:=by
      nlinarith only [safe,mul_nonneg (mul_nonneg ep.le (sub_nonneg.mpr lo)) wp]
    nlinarith only [val,strong,extra,mul_le_mul_of_nonneg_right big gn]
  change E*E≤r*d at right
  constructor
  · intro gate
    have q:0≤m*w+A-D:=by
      dsimp [m,A]
      nlinarith only [gate]
    have np:0≤N:=by nlinarith only [cash,sq_nonneg l]
    let h:=d*(3*l-E)+m*(2*E-5*l)
    have coeff:0≤E*h+(r-2*E)*(l*l+N):=by
      rcases lt_or_ge (5*l) (2*E) with u|u
      · have eleft:=left.resolve_left (not_le.mpr u)
        have x:E*h+(r-2*E)*(l*l+N)=
            d*((r-E)*(4*l-E)-E*l)+E*m*(2*E-5*l):=by
          dsimp [h,N,d];ring
        rw [x]
        exact add_nonneg (mul_nonneg dp.le (sub_nonneg.mpr eleft))
          (mul_nonneg (mul_nonneg ep.le mn) (sub_nonneg.mpr u.le))
      have x:E*h+(r-2*E)*(l*l+N)=
          (4*l-E)*(r*d-E*E)+E*w*(5*l-2*E):=by
        dsimp [h,N,d,m];ring
      rw [x]
      exact add_nonneg (mul_nonneg (by omega) (sub_nonneg.mpr right))
        (mul_nonneg (mul_nonneg ep.le wp) (sub_nonneg.mpr u))
    have id:E*l*l*(D+5*m*g-p*z)=
        E*(A*A)+(E*D-r*A)*(l*l+N)+A*(E*h+(r-2*E)*(l*l+N))+E*N*(m*w+A-D):=by
      dsimp [A,m,g,d,z,h,N];ring
    apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos ep lp) lp).le
    have pos:=mul_pos (sub_pos.mpr ca) (add_pos_of_pos_of_nonneg (mul_pos lp lp) np)
    nlinarith only [id,pos,mul_nonneg an coeff,mul_nonneg (mul_nonneg ep.le np) q,
      mul_nonneg ep.le (mul_self_nonneg A)]
  intro safe
  have residual:0≤A*(l*w-d*g)+N*m*g-20*d*l*g:=by
    have top:=mul_le_mul_of_nonneg_right cash (mul_nonneg mn gn)
    have allowance:=mul_le_mul_of_nonneg_right safe gn
    rcases le_total (d*g) (l*w) with ok|ok
    · nlinarith only [top,allowance,mul_nonneg an (sub_nonneg.mpr ok),
        mul_nonneg (mul_nonneg (mul_nonneg ep.le (sub_nonneg.mpr lo)) wp) gn]
    have cap:d*A≤E*(E-2*l)*w:=by
      have aid:A=d*w-l*g:=by unfold A d g;ring
      have sub:l*w≤d*g:=ok
      have q:=mul_le_mul_of_nonneg_left sub lp.le
      rw [aid]
      unfold d at q ⊢
      nlinarith only [q]
    nlinarith only [top,allowance,mul_le_mul_of_nonneg_right cap gn,mul_nonneg an (mul_nonneg lp.le wp)]
  have ident:E*d*l*(D+5*m*g-p*z-20*g)=
      d*l*(E*D-r*A)+A*l*(r*d-E*E)+E*(A*(l*w-d*g)+N*m*g-20*d*l*g):=by
    dsimp [g,A,d,m,z,N];ring
  have strict:=mul_pos (mul_pos dp lp) (sub_pos.mpr ca)
  have more:=mul_nonneg (mul_nonneg an lp.le) (sub_nonneg.mpr right)
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos ep dp) lp).le
  nlinarith only [ident,strict,more,mul_nonneg ep.le residual]
#print axioms price68
end RectangularH3.U2Jan
