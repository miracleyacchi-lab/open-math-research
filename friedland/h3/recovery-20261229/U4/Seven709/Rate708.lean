import Screen705
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 CrossRange V24U2
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 110000

/-- The parity convention in graphAll48 loses at most three at width w. -/
theorem parity708 (j w : ℕ) : w ≤ 2*((w/2)-(j+1)%2*((w/2)%2))+3 := by
  have m := Nat.mul_le_mul (by omega : (j+1)%2≤1) (by omega : (w/2)%2≤1)
  omega

/-- A uniform certificate for every w below the 2j peak threshold.
    We use K = E/L + 6/5 in (100), while charging only the unpaired peers. -/
theorem rate708 {l e c r j v : ℕ} (hl : 3≤l) (he : 6*l≤e) (hc : l<c)
    (price : c*e≤r*l) (len : 2*(j+1)-3+j≤l) (hj : 2≤j)
    (rate : 5*e+6*l+v*l≤5*(j+1)*l)
    (slope : 2*v≤5*(j+1)) (floor : 5*(j+1)*j≤v*(l-3))
    (ceil : 6*l*l+5*e*(2*j-1)≤5*l*c+6*l*(2*j-1)) :
    screen705 l e c r j := by
  intro w hw
  have wl : w≤l:=by omega
  have cp : 0<c:=by omega
  let t:=(w/2)-(j+1)%2*((w/2)%2)
  have tw : w≤2*t+3:=parity708 j w
  have tj : t≤j:=by unfold t;omega
  have cap : j-t≤l-w:=by omega
  have base : v*(l-w)+5*(j+1)*t≥5*(j+1)*j:=by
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
  have gain : 5*l*(e*e)≤(5*e+6*l)*l*(e-l):=by
    have h:=Nat.mul_le_mul_left (l*l) he
    zify [show l≤e by omega] at h ⊢
    nlinarith only [h]
  have top : (5*e+6*l)*l≤2*e*(5*l):=by
    nlinarith only [Nat.mul_le_mul_right l he,Nat.zero_le (l*l)]
  have upper : (5*e+6*l)*l*l+2*e*(5*l)*(2*j-1)≤
      (5*l)*l*(e+c)+(5*e+6*l)*l*(2*j-1):=by
    nlinarith only [Nat.mul_le_mul_left l ceil]
  apply (exactTwo cp (show w≤e by omega) (r:=r) (B:=B)).mpr
  intro p hp pe
  by_contra! fail
  let D:=1+r*w-c*p
  have right : 1+r*w≤D+c*p := by unfold D;omega
  change D+B*(p-w)≤p*(e-p) at fail
  have cost := Nat.mul_le_mul_right w price
  have orig := Nat.mul_le_mul_left l right
  have pl : l≤e:=by omega
  have pd : 0<5*l:=by omega
  have lp : 0<l:=by omega
  have big : 2*l≤e:=by omega
  have rng : w≤2*j-1:=by omega
  zify [hp,pe,wl,pl] at fail low gain
  zify at orig cost lp big wl hp pd top upper rng
  apply small675 lp big (Int.natCast_nonneg w) wl hp pd low gain top upper rng
    (Int.natCast_nonneg D) _ fail
  linarith only [orig,cost,lp]

theorem six708 {l e c r : ℕ} (hl : 94≤l) (he : 6*l≤e) (hi : e≤7*l) (hc : 11*l≤5*c)
    (price : c*e≤r*l) : screen705 l e c r 8 :=
  rate708 (v:=4) (by omega) he (by omega) price (by omega) (by decide)
    (by omega) (by decide) (by omega) (by
      have z := Nat.mul_le_mul_left l hc
      have h := Nat.mul_le_mul_left l hl
      norm_num
      nlinarith only [hi,z,h,hl])
#print axioms rate708
#print axioms six708
end RectangularH3.Upper.Ridge
