import Root951
namespace RectangularH3.Upper.Ridge.FC
open Move Link Backwards107 Backwards107.YearEnd CrossRange PaperPencil V24U2
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 165000
set_option exponentiation.threshold 32000000
variable {a b c r l x y e j d u z : ℕ}
theorem screen952 {l e c r j : ℕ} (hl:0<l) (he:2*l≤e) (hc:0<c) (price:c*e≤r*l)
    (hj:2≤j) (width:10*j+15≤2*l)
    (rate:2*(e*e)+(j+1)*(e-l)*(2*j+3)≤(j+1)*(e-l)*(2*l))
    (cap:(5*e-25*l)*(e*(2*j-1))+32*(e*l)*l≤32*(c*(e-l))*l) :
    screen705 l e c r j := by
  intro w hw
  have wl:w≤l:=by omega
  let t:=(w/2)-(j+1)%2*((w/2)%2)
  have tw:w≤2*t+3:=parity708 j w
  have tj:t≤j:=by unfold t;omega
  have fit:j-t≤l-w:=by omega
  let B:=charge705 l j w
  apply (exactTwo hc (show w≤e by omega) (r:=r) (B:=B)).mpr
  intro p hp pe
  by_contra! fail
  let D:=1+r*w-c*p
  have right : 1+r*w≤D+c*p := by unfold D;omega
  change D+B*(p-w)≤p*(e-p) at fail
  have cost := Nat.mul_le_mul_right w price
  have orig := Nat.mul_le_mul_left l right
  have up:=Nat.mul_le_mul_left (5*e-25*l) (Nat.mul_le_mul_left e (show w≤2*j-1 by omega))
  change D+(j+1)*(l-w-(j-t))*(p-w)≤p*(e-p) at fail
  zify [hp,pe,wl,tj,fit] at fail
  have diff : (5:ℤ)*e-25*l≤↑(5*e-25*l:ℕ) := by omega
  have cmp := mul_le_mul_of_nonneg_right diff (Int.natCast_nonneg (e*w))
  rw [Nat.cast_mul] at cmp
  zify [show l≤e by omega] at rate cap
  zify at up
  zify at orig cost hl hp he tw width wl
  refine slope759 (c:=(c:ℤ)) hl (by omega) (Int.natCast_nonneg w) wl hp ?_ ?_ (Int.natCast_nonneg D) ?_ fail
  · apply bill760 hl.le (by omega) (Int.natCast_nonneg j) (Int.natCast_nonneg w) wl tw width
    linarith only [rate]
  · linarith only [cap,up,cmp]
  linarith only [orig,cost,hl]
#print axioms screen952
end RectangularH3.Upper.Ridge.FC
