import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 5800000
variable {L E r c p g m D H t z u σ x A:ℤ}

theorem pay72 (lp:101≤L) (lo:-1≤u) (up:u≤5)
    (toll:σ+40≤L) (free:3≤u→σ=0)
    (mp:1≤m) (pg:g≤p) (gp:1≤g) (gd:g≤L+u)
    (th:t+H=20) (tp:t≤p) (tn:0≤t) (hn:0≤H) (zn:0≤z) (dz:5*m≤z+2*H)
    (eq:p+m=g+L) (sx:x=m+g-L) (ca:A=u*(L-m)-L*x)
    (dn:0≤D) (da:11*A≤5*D):
    σ<D-2*A+m*g+x*x-(u+H)*x-H*t+(z+2*H-5*m)*g:=by
  have good:0≤D-2*A:=by omega
  have pos:=mul_nonneg (show 0≤z+2*H-5*m by omega) (show 0≤g by omega)
  by_cases one:g=1
  · subst g
    have sm:x≤1:=by omega
    by_cases le:x≤0
    · have q:19*(-x)≤D-2*A:=by
        by_cases ez:x=0
        · omega
        have a:95*(-x)≤A:=by
          nlinarith only [ca,show L-m=1-x by omega,
            mul_nonneg (show 0≤L-101 by omega) (show 0≤-x by omega),
            mul_nonneg (show 0≤u+1 by omega) (show 0≤L-m by omega),
            show x≤ -1 by omega,congrArg (fun a=>u*a) (show L-m=1-x by omega)]
        omega
      have cost:H*t≤36-16*x:=by
        nlinarith only [sq_nonneg (t-2),congrArg (fun a=>a*t) th,show t≤2-x by omega]
      nlinarith only [cost,pos,q,sq_nonneg x,mul_nonneg (show 0≤u+H+2 by omega) (show 0≤-x by omega),
        show m=x+L-1 by omega,toll,le]
    have one':x=1:=by omega
    have cost:H*(1+t)≤38:=by
      nlinarith only [congrArg (fun a=>a*(1+t)) th,
        mul_nonneg (show 0≤1-t by omega) (show 0≤18-t by omega)]
    rw [one']
    by_cases uu:u≤2
    · nlinarith only [good,pos,cost,show m=L by omega,toll,uu]
    nlinarith only [good,pos,cost,show m=L by omega,free (by omega),up,lp]
  by_cases small:m=1
  · subst m
    by_cases low:H≤2
    · have fees:H*t≤36:=by
        nlinarith only [congrArg (fun a=>a*H) th,
          mul_nonneg (show 0≤2-H by omega) (show 0≤18-H by omega)]
      by_cases cut:u≤2
      · nlinarith only [good,pos,fees,toll,show g=x+L-1 by omega,sq_nonneg (2*x-(u+H-1)),
          mul_nonneg (show 0≤u+H+2 by omega) (show 0≤4-u-H by omega)]
      nlinarith only [good,pos,fees,free (by omega),lp,show g=x+L-1 by omega,
        sq_nonneg (2*x-(u+H-1)),mul_nonneg (show 0≤u+H+5 by omega) (show 0≤7-u-H by omega)]
    have extra: L-64≤H*(p-t)+z*g-5*g:=by
      have q:=mul_nonneg (show 0≤H-3 by omega) (show 0≤p-t by omega)
      nlinarith only [q,mul_nonneg zn (show 0≤g by omega),show p=g+L-1 by omega,
        show g≤L+5 by omega,show t≤17 by omega]
    nlinarith only [extra,good,lp,toll,show g=x+L-1 by omega,congrArg (fun a=>H*a) (show p=2*g-x by omega),
      sq_nonneg (2*x-(u-1)),mul_nonneg (show 0≤u+3 by omega) (show 0≤5-u by omega)]
  have prod:2*(x+L)-4≤m*g:=by
    nlinarith only [sx,mul_nonneg (show 0≤m-2 by omega) (show 0≤g-2 by omega)]
  by_cases s:x≤0
  · nlinarith only [good,pos,prod,sq_nonneg (2*x+3),sq_nonneg (H-10),congrArg (fun a=>H*a) th,
      mul_nonneg (show 0≤u+H+1 by omega) (show 0≤-x by omega),toll,lp]
  by_cases cut:u≤2
  · nlinarith only [good,pos,prod,sq_nonneg (2*x-H),sq_nonneg (3*H-40),
      congrArg (fun a=>H*a) th,mul_nonneg (show 0≤2-u by omega) (show 0≤x by omega),toll,lp]
  nlinarith only [good,pos,prod,sq_nonneg (2*x-H-3),sq_nonneg (3*H-43),
      congrArg (fun a=>H*a) th,mul_nonneg (show 0≤5-u by omega) (show 0≤x by omega),free (by omega),lp]

theorem margin72 (lp:101≤L) (lo:-1≤u) (up:u≤5)
    (toll:σ+40≤L) (free:3≤u→σ=0)
    (mp:1≤m) (pg:g≤p) (gp:1≤g) (gd:g≤L+u)
    (th:t+H=20) (tp:t≤p) (tn:0≤t) (hn:0≤H) (zn:0≤z) (dz:5*m≤z+2*H)
    (eq:p+m=g+L) (sum:E=2*L+u) (vol:r+E+35=7*L)
    (dn:0≤D) (cost:c*E≤r*L) (low:1+r*(p-g)≤D+c*p):
    p*(E-p)+σ<D+H*(p-t)+z*g:=by
  let x:=m+g-L
  let A:=u*(L-m)-L*x
  have e:0<E:=by omega
  have id:A=E*(p-g)-p*L:=by
    unfold A x
    rw [sum,show p=g+L-m by omega]
    ring
  have da:11*A≤5*D:=by
    by_cases neg:A≤0
    · omega
    have price:11*E≤5*r:=by omega
    apply le_of_mul_le_mul_left _ e
    rw [id] at neg ⊢
    nlinarith only [mul_le_mul_of_nonneg_left low e.le,
      mul_le_mul_of_nonneg_right cost (show 0≤p by omega),e,
      mul_le_mul_of_nonneg_right price (show 0≤E*(p-g)-p*L by omega)]
  have got:=pay72 lp lo up toll free mp pg gp gd th tp tn hn zn dz eq (rfl:x=m+g-L) (rfl:A=u*(L-m)-L*x) dn da
  have key:D+H*(p-t)+z*g-p*(E-p)=D-2*A+m*g+x*x-(u+H)*x-H*t+(z+2*H-5*m)*g:=by
    unfold A x
    rw [sum,show p=g+L-m by omega]
    ring
  omega
#print axioms pay72
#print axioms margin72
end RectangularH3.U2Jan
