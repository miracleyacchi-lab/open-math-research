import Book718
namespace RectangularH3.Upper.Ridge.Eight
open Move Link Backwards107 CrossRange V24U2
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 120000
variable {a b c e l r d m n lo hi : ℕ}

theorem rate719 (hl:94≤l) (he:7*l≤e) (hi:e≤8*l) (hc:l<c)
    (price:c*e≤r*l) (cash:cost l e c) : screen705 l e c r 9 := by
  obtain ⟨floor,ceiling⟩:=cash
  have ceil : 6*l*l+5*e*(2*9-1)≤5*l*c+6*l*(2*9-1) := by norm_num;omega
  intro w hw
  have wl : w≤l:=by omega
  have cp : 0<c:=by omega
  let t:=(w/2)-(9+1)%2*((w/2)%2)
  have tw : w≤2*t+3:=parity708 9 w
  have tj : t≤9:=by unfold t;omega
  have cap : 9-t≤l-w:=by omega
  let v:=44*l-5*e
  have eq : v+5*e=44*l:=by unfold v;omega
  have slope : 2*v≤50*l:=by omega
  have base : v*(l-w)+50*l*t≥450*l:=by
    have a:=Nat.mul_le_mul_left v tw
    have b:=Nat.mul_le_mul_right t slope
    change 450*l≤v*(l-3) at floor
    zify [show 3≤l by omega,wl] at floor ⊢
    zify at a b
    nlinarith only [a,b,floor]
  let B:=charge705 l 9 w
  have low : (5*e+6*l)*(l-w)≤5*l*B:=by
    have u:=congrArg (fun i=>i*(l-w)) eq
    change _≤5*l*((9+1)*(l-w-(9-t)))
    zify [wl,tj,cap] at u base ⊢
    nlinarith only [u,base]
  have he6:6*l≤e:=by omega
  have gain : 5*l*(e*e)≤(5*e+6*l)*l*(e-l):=by
    have h:=Nat.mul_le_mul_left (l*l) he6
    zify [show l≤e by omega] at h ⊢
    nlinarith only [h]
  have top : (5*e+6*l)*l≤2*e*(5*l):=by
    nlinarith only [Nat.mul_le_mul_right l he6,Nat.zero_le (l*l)]
  have upper : (5*e+6*l)*l*l+2*e*(5*l)*(2*9-1)≤
      (5*l)*l*(e+c)+(5*e+6*l)*l*(2*9-1):=by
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
  have rng : w≤2*9-1:=by omega
  zify [hp,pe,wl,pl] at fail low gain
  zify at orig cost lp big wl hp pd top upper rng
  apply small675 lp big (Int.natCast_nonneg w) wl hp pd low gain top upper rng
    (Int.natCast_nonneg D) _ fail
  linarith only [orig,cost,lp]


theorem strong719 (hl:94≤l) (he:7*l≤e) (hi:e≤8*l) (hc:2*l≤c) :
    pay700 l e c 9 := by
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · have z:=Nat.mul_le_mul_left e hi
    have y:=Nat.mul_le_mul_left l he
    zify [show l≤e by omega] at z y ⊢
    nlinarith only [z,y,Nat.zero_le (l*l)]
  · exact Nat.mul_le_mul (by omega) (by omega)
  exact Nat.mul_le_mul (by omega) (by omega)

theorem cost719 (h:e≤hi) (hc:endAt a b l e=c) (ep:0<e) (v:cost l hi (endAt a b l hi)) :
    cost l e c := by
  have le : endAt a b l hi≤c := by
    rw [←hc];unfold endAt
    exact (Nat.le_div_iff_mul_le ep).mpr
      ((Nat.mul_le_mul_left _ h).trans ((Nat.div_mul_le_self _ _).trans
        (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left h _))))
  exact ⟨v.1.trans (Nat.mul_le_mul_right _ (by omega)),
    (Nat.add_le_add_left (Nat.mul_le_mul_left 85 h) _).trans (v.2.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _))⟩

#print axioms rate719
#print axioms cost719
end RectangularH3.Upper.Ridge.Eight
