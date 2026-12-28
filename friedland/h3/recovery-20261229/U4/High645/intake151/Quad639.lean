import Quadratic632
namespace RectangularH3.Upper.Move
open Paper89 V24U2
set_option Elab.async false
set_option maxHeartbeats 13000000
set_option maxRecDepth 85000
variable {a b c l e w p r B D : ℕ}

theorem margin10 (bot : 7*l≤e) (top : e≤8*l) :
    20*(e*e)+15*l*l≤185*l*(e-l) := by
  have x:=Nat.zero_le ((e-7*l)*(8*l-e))
  have y:=Nat.mul_le_mul_right l top
  zify [top,bot,show l≤e by omega] at x y ⊢
  nlinarith only [x,y,Nat.zero_le (l*l)]

theorem control10 (bot : 7*l≤e) (top : e≤8*l) (long : 16*l≤5*c) (fee : 95*w+33*l≤20*c) (fee2 : 135*w+13*l≤20*c)
    (width : 20*w≤11*l) (D : ℕ) :
    (185*l*(l-w)+40*e*w)*D ≤ (20*e*l+20*c*l)*D+15*l*l*w*(l-w)+20*D*D := by
  have wl : w≤l:=by omega
  have high:=Nat.mul_le_mul_right l long
  have sm : 2*w≤l → 185*l*(l-w)+40*e*w+140*l*l≤20*e*l+45*l*l+140*l*l+95*l*w:=by
    intro h
    have x:=Nat.mul_le_mul_left (l-2*w) bot
    zify [wl,h] at x ⊢
    nlinarith only [x]
  by_cases s : 5*w≤l
  · have v : 185*l*(l-w)+40*e*w≤20*e*l+20*c*l:=by
      nlinarith only [sm (by omega),high,Nat.mul_le_mul_right l s,Nat.zero_le (l*l)]
    exact (Nat.mul_le_mul_right D v).trans (by omega)
  have v : 185*l*(l-w)+40*e*w≤20*e*l+20*c*l+12*l*l:=by
    rcases le_total (2*w) l with h|h
    · nlinarith only [sm h,Nat.mul_le_mul_right l fee]
    have x:=Nat.mul_le_mul_left (2*w-l) top
    zify [wl,h] at x ⊢
    nlinarith only [x,Nat.mul_le_mul_right l fee2]
  have wide : 4*l*l≤25*w*(l-w):=by
    have u:=Nat.zero_le ((5*w-l)*(4*l-5*w))
    zify [wl,show l≤5*w by omega,show 5*w≤4*l by omega] at u ⊢
    nlinarith only [u]
  have pay : 12*l*l*D ≤ 15*l*l*w*(l-w)+20*D*D := by
    have x:=Nat.mul_le_mul_left (l*l) wide
    zify [wl] at x ⊢
    nlinarith only [x,sq_nonneg (10*(D:ℤ)-3*l*l),sq_nonneg ((l:ℤ)*l)]
  nlinarith only [pay,Nat.mul_le_mul_right D v]

theorem quadratic10 (lp : 0<l) (bot : 7*l≤e) (top : e≤8*l) (long : 16*l≤5*c) (fee : 95*w+33*l≤20*c) (fee2 : 135*w+13*l≤20*c)
    (width : 20*w≤11*l) (price : c*e≤r*l) (wp : w≤p) (pe : p≤e) (fund : 185*(l-w)≤20*B) :
    p*(e-p)<1+r*w-c*p+B*(p-w) := by
  have wl : w≤l:=by omega
  have el : l≤e:=by omega
  have mg:=margin10 bot top
  by_cases k:l*p≤e*w
  · have u:=control10 bot top long fee fee2 width (e*w-l*p)
    have x:=Nat.mul_le_mul_right (w*(l-w)) mg
    have y:=Nat.mul_le_mul_right (l*l*(p-w)) fund
    have z:=Nat.mul_le_mul_right (l*w) price
    let Y:=1+r*w-c*p
    have f:=Nat.mul_le_mul_left (l*l) (show 1+r*w≤Y+c*p by unfold Y;omega)
    change p*(e-p)<Y+B*(p-w)
    apply Nat.lt_of_mul_lt_mul_left (a:=20*l*l)
    have h:=Nat.mul_pos lp lp
    zify [wp,pe,wl,el,k] at u x y z f h ⊢
    nlinarith only [u,x,y,z,f,h]
  refine twentyAt (C:=185) lp el ?_ (fun h=>(k h).elim) price (by omega) wp pe (by omega)
  nlinarith only [mg,Nat.mul_pos lp lp]
#print axioms quadratic10
end RectangularH3.Upper.Move
