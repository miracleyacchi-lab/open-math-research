import Peak743
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 CrossRange V24U2
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 110000

theorem rate744 {l e c r j v : ℕ} (hl : 3≤l) (he : 1000*l≤e) (hc : 199*l≤100*c)
    (price : c*e≤r*l) (len : 2*(j+1)-3+j≤l) (hj : 2≤j)
    (rate : 100*e+120*l+v*l≤100*(j+1)*l)
    (slope : 2*v≤100*(j+1)) (floor : 100*(j+1)*j≤v*(l-3))
    (ceil : 100*e*(2*j-1)≤202*l*l) (width:100*(2*j-1)≤l) :
    screen705 l e c r j := by
  intro w hw
  have wl : w≤l:=by omega
  have cp : 0<c:=by omega
  let t:=(w/2)-(j+1)%2*((w/2)%2)
  have tw : w≤2*t+3:=parity708 j w
  have tj : t≤j:=by unfold t;omega
  have cap : j-t≤l-w:=by omega
  have base : v*(l-w)+100*(j+1)*t≥100*(j+1)*j:=by
    have a:=Nat.mul_le_mul_left v tw
    have b:=Nat.mul_le_mul_right t slope
    zify [hl,wl] at floor ⊢
    zify at a b
    nlinarith only [a,b,floor]
  let B:=charge705 l j w
  have low : (5*e+6*l)*(l-w)≤5*l*B:=by
    have hi:=Nat.mul_le_mul_right (l-w) rate
    have add:=Nat.mul_le_mul_left l base
    change _≤5*l*((j+1)*(l-w-(j-t)))
    zify [wl,tj,cap] at hi add ⊢
    nlinarith only [hi,add]
  apply (exactTwo cp (show w≤e by omega) (r:=r) (B:=B)).mpr
  intro p hp pe
  by_contra! fail
  let D:=1+r*w-c*p
  have right : 1+r*w≤D+c*p := by unfold D;omega
  change D+B*(p-w)≤p*(e-p) at fail
  have cost := Nat.mul_le_mul_right w price
  have orig := Nat.mul_le_mul_left l right
  have lp : 0<l:=by omega
  have small : 100*(e*w)≤202*(l*l):=by
    have z:=Nat.mul_le_mul_left e (show w≤2*j-1 by omega)
    nlinarith only [z,ceil]
  have thin : 100*w≤l:=by omega
  zify [hp,pe,wl] at fail low
  zify at orig cost lp hp he small thin hc
  apply small743 lp he (Int.natCast_nonneg w) thin hp low small hc
    (Int.natCast_nonneg D) _ fail
  linarith only [orig,cost,lp]
#print axioms rate744
end RectangularH3.Upper.Ridge
