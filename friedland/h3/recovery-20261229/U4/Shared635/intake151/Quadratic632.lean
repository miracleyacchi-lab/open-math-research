import Window510
namespace RectangularH3.Upper.Move
open Paper89 V24U2
set_option Elab.async false
set_option maxHeartbeats 13000000
set_option maxRecDepth 85000
variable {a b c l e w p r B D : ℕ}

theorem margin (bot : 5*l≤e) (top : 4*e≤23*l) :
    10*(e*e)+6*l*l≤71*l*(e-l) := by
  have x:=Nat.zero_le ((e-5*l)*(23*l-4*e))
  have y:=Nat.mul_le_mul_right l top
  zify [top,bot,show l≤e by omega] at x y ⊢
  nlinarith only [x,y,Nat.zero_le (l*l)]

theorem control (bot : 5*l≤e) (top : 4*e≤23*l) (long : 16*l≤5*c)
    (width : 100*w≤57*l) (D : ℕ) :
    (71*l*(l-w)+20*e*w)*D ≤ (10*e*l+10*c*l)*D+6*l*l*w*(l-w)+10*D*D := by
  have wl : w≤l:=by omega
  have high:=Nat.mul_le_mul_right l long
  have sm : 2*w≤l → 71*l*(l-w)+20*e*w+11*l*l≤10*e*l+10*c*l+29*l*w:=by
    intro h
    have x:=Nat.mul_le_mul_left (l-2*w) bot
    zify [wl,h] at x high ⊢
    nlinarith only [x,high]
  by_cases s : 10*w≤3*l
  · have v : 71*l*(l-w)+20*e*w≤10*e*l+10*c*l:=by
      have h:=sm (by omega)
      nlinarith only [h,Nat.mul_le_mul_right l s,Nat.zero_le (l*l)]
    exact (Nat.mul_le_mul_right D v).trans (by omega)
  have v : 71*l*(l-w)+20*e*w≤10*e*l+10*c*l+7*l*l:=by
    rcases le_total (2*w) l with h|h
    · nlinarith only [sm h,Nat.mul_le_mul_right l h,Nat.zero_le (l*l)]
    have x:=Nat.mul_le_mul_left (2*w-l) top
    zify [wl,h] at x high ⊢
    nlinarith only [x,high,Nat.mul_le_mul_right l width,Nat.zero_le (l*l)]
  have wide : 21*l*l≤100*w*(l-w):=by
    have u:=Nat.zero_le ((10*w-3*l)*(7*l-10*w))
    zify [wl,show 3*l≤10*w by omega,show 10*w≤7*l by omega] at u ⊢
    nlinarith only [u]
  have pay : 7*l*l*D ≤ 6*l*l*w*(l-w)+10*D*D := by
    have x:=Nat.mul_le_mul_left (l*l) wide
    zify [wl] at x ⊢
    nlinarith only [x,sq_nonneg (20*(D:ℤ)-7*l*l),sq_nonneg ((l:ℤ)*l)]
  nlinarith only [pay,Nat.mul_le_mul_right D v]

theorem quadratic (lp : 0<l) (bot : 5*l≤e) (top : 4*e≤23*l) (long : 16*l≤5*c)
    (width : 100*w≤57*l) (price : c*e≤r*l) (wp : w≤p) (pe : p≤e) (fund : 71*(l-w)≤10*B) :
    p*(e-p)<1+r*w-c*p+B*(p-w) := by
  have wl : w≤l:=by omega
  have el : l≤e:=by omega
  have mg:=margin bot top
  by_cases k:l*p≤e*w
  · have u:=control bot top long width (e*w-l*p)
    have x:=Nat.mul_le_mul_right (w*(l-w)) mg
    have y:=Nat.mul_le_mul_right (l*l*(p-w)) fund
    have z:=Nat.mul_le_mul_right (l*w) price
    let Y:=1+r*w-c*p
    have f:=Nat.mul_le_mul_left (l*l) (show 1+r*w≤Y+c*p by unfold Y;omega)
    change p*(e-p)<Y+B*(p-w)
    apply Nat.lt_of_mul_lt_mul_left (a:=10*l*l)
    have h:=Nat.mul_pos lp lp
    zify [wp,pe,wl,el,k] at u x y z f h ⊢
    nlinarith only [u,x,y,z,f,h]
  refine twentyAt (C:=142) lp el ?_ (fun h=>(k h).elim) price (by omega) wp pe (by omega)
  nlinarith only [mg,Nat.mul_pos lp lp]
#print axioms quadratic
end RectangularH3.Upper.Move
