import U2Stage36
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.ThirdV
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000

section
variable {e l m d w g D : ℤ}

/-- Residual in the uncorrected inequality at the two residue-minus-one endpoints. -/
theorem equation37 (eq:e=l+d) (h:e+1=(m+1)*d) :
    (w+g)*(e-(w+g))-(m+2)*(l-w)*g =
      g*(d+1-g)+(w-m*g)*(e-m*g)-(w-m*g)^2 := by
  have a:=congrArg (fun x=>g*x) eq
  have b:=congrArg (fun x=>m*g*x) eq
  have c:=congrArg (fun x=>g*x) h
  nlinarith only [a,b,c]

theorem right37 (hm:27≤m) (lo:m+1≤d)
    (eq:e=l+d) (h:e+1=(m+1)*d) (gp:1≤g)
    (bill:11*e*(w*d-l*g)≤50*D)
    (cut:D+(m+2)*(l-w)*g≤(w+g)*(e-(w+g))) : w<m*g := by
  by_contra! wide
  have ep:25*d≤e:=by
    nlinarith only [h,lo,hm,mul_nonneg (show 0≤m-27 by omega) (show 0≤d by omega)]
  have limit:(w-m*g)*(e-m*g)≤(w-m*g)*e:=
    mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg (show 0≤m by omega) (show 0≤g by omega)])
      (by omega)
  have bill':11*e*g+50*(w-m*g)*e≤50*D:=by
    have l0:l+1=m*d:=by nlinarith only [eq,h]
    have enough:=mul_nonneg (show 0≤11*d-50 by omega) (mul_nonneg
      (show 0≤w-m*g by omega) (show 0≤e by omega))
    nlinarith only [bill,congrArg (fun x=>e*g*x) l0,enough]
  have cap:g*(d+1-g)<D-(w-m*g)*e:=by
    have spare:50*(d+1-g)<11*e:=by omega
    nlinarith only [bill',mul_lt_mul_of_pos_right spare (show 0<g by omega)]
  nlinarith only [cap,cut,limit,sq_nonneg (w-m*g),equation37 (w:=w) (g:=g) eq h]

theorem left37 (hm:27≤m) (lo:m+1≤d) (hi:d≤m+2)
    (eq:e=l+d) (h:e+1=(m+1)*d) (wp:0≤w) (wl:w<l) (pe:w+g≤e)
    (nn:0≤D) (cut:D+(m+2)*(l-w)*g≤(w+g)*(e-(w+g))) (left:w<m*g) :
    d=m+2 ∧ g=d-1 ∧ w=m*g-1 ∧ D=0 := by
  have gd:g<d:=by
    by_contra! ge
    have top:w+g<(m+2)*g:=by
      nlinarith only [h,pe,lo,hm,mul_le_mul_of_nonneg_left ge (show 0≤m+2 by omega)]
    have pos:=mul_lt_mul_of_pos_right top (show 0<l-w by omega)
    nlinarith only [cut,nn,pos,mul_le_mul_of_nonneg_left (show e-(w+g)≤l-w by omega)
      (show 0≤w+g by omega)]
  have pos:0<e-m*g:=by
    nlinarith only [h,lo,hm,mul_le_mul_of_nonneg_left gd.le (show 0≤m by omega)]
  have bound:(w-m*g)*(e-m*g)≤ -(e-m*g):=by
    nlinarith only [mul_le_mul_of_nonneg_right (show w-m*g≤ -1 by omega) pos.le]
  have sq:1≤(w-m*g)^2:=by
    nlinarith only [mul_nonneg (show 0≤m*g-w-1 by omega) (show 0≤m*g-w+1 by omega)]
  have root:=equation37 (g:=g) (w:=w) eq h
  have lim:D≤(g-m-1)*(d-g):=by nlinarith only [h,cut,root,bound,sq]
  have minus: (g-m-1)*(d-g)≤0:=mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
  have fixed:g=m+1:=by
    by_contra neq
    have z:=mul_neg_of_neg_of_pos (show g-m-1<0 by omega) (show 0<d-g by omega)
    omega
  have zero:(g-m-1)*(d-g)=0:=by rw [show g-m-1=0 by omega,zero_mul]
  have ww:w=m*g-1:=by
    by_contra neq
    have z:=mul_lt_mul_of_pos_right (show w-m*g< -1 by omega) pos
    nlinarith only [h,cut,root,z,sq,zero,nn]
  exact ⟨by omega,by omega,ww,by omega⟩
end
variable {a b e l r c m d p w D : ℕ}

theorem residual37 (hm:27≤m) (lo:m+1≤d) (hi:d≤m+2)
    (eq:e=l+d) (h:e+1=(m+1)*d) (cost:c*e≤r*l) (rm:e*e≤r*min d l)
    (credit:11*(e*e)≤50*r)
    (wp:w≤p) (pe:p≤e) (wl:w<l) (low:1+r*w≤D+c*p)
    (cut:D+(m+2)*(l-w)*(p-w)≤p*(e-p)) :
    d=m+2 ∧ p-w=d-1 ∧ w+1=m*(p-w) ∧ D=0 := by
  have gp:w<p:=by
    by_contra! ne
    have same:w=p:=by omega
    have v:=price724 (by omega) (by omega) eq rm cost wp pe wl.le low
    rw [same,Nat.sub_self,mul_zero,mul_zero,add_zero] at v
    have small:D≤p*(e-p):=by omega
    exact (not_lt_of_ge (Nat.mul_le_mul_left (d*l) small)) v
  zify [wp,pe,wl.le,show 1≤d by omega] at hm lo hi eq h cost credit wl low cut gp ⊢
  let g:ℤ:=(p:ℤ)-w
  have pg:(p:ℤ)=(w:ℤ)+g:=by dsimp [g];omega
  have z:1≤g:=by dsimp [g];omega
  have le : (p:ℤ)≤e:=by exact_mod_cast pe
  rw [pg] at low cut le
  rw [show (w:ℤ)+g-w=g by ring] at cut
  have bill:=bill28 (by omega) eq cost credit (by omega:0≤(w:ℤ)+g) (Int.natCast_nonneg D) low
  have right:=right37 hm lo eq h z bill cut
  obtain ⟨v,t,u,y⟩:=left37 hm lo hi eq h (Int.natCast_nonneg w) wl le (Int.natCast_nonneg D) cut right
  change _ ∧ g=_ ∧ _=(m:ℤ)*g ∧ _
  exact ⟨v,t,by omega,y⟩

#print axioms equation37
#print axioms right37
#print axioms left37
#print axioms residual37
end RectangularH3.U2Jan
