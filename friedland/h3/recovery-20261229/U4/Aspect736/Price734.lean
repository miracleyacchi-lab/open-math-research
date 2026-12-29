import Close731
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 130000
variable {a b c e s l r : ℕ}

theorem long734 (_hs:8≤s) (ha:21*(s+1)≤a) (ab:a≤b) (ll:l+2=a+b)
    (upper:a*b*l<(e+1)*(l+c)) (high:e<(s+1)*l) : 4*l≤c := by
  have area : 5*((s+1)*l)≤a*b:=by
    have x:=Nat.mul_le_mul (show 10*(s+1)≤a by omega) (show l≤2*b by omega)
    nlinarith only [x]
  by_contra! t
  have z:=Nat.mul_lt_mul_of_le_of_lt high (show l+c<5*l by omega) (show 0<(s+1)*l by omega)
  nlinarith only [upper,z,Nat.mul_le_mul_right l area]

theorem size734 (hs:8≤s) (ha:21*(s+1)≤a) (ab:a≤b) (ll:l+2=a+b)
    (miss:s*(s-1)≤l+10) :
    (s+3)*(s+3)≤3*(b-1) ∧
    5*(s+3+1)*(s+3)≤9*(l-3) ∧
    5*(s+1)*(2*(s+3)-1)≤14*l := by
  have mm:s*s≤l+10+s:=by
    rw [Nat.mul_sub,Nat.mul_one] at miss;omega
  have x : (s+3)*(s+3)+3≤3*b:=by nlinarith only [ll,mm,ha,ab,hs]
  have y : 5*(s+3+1)*(s+3)+27≤9*l:=by nlinarith only [ll,mm,ha,ab,hs]
  have z : 5*(s+1)*(2*s+5)≤14*l:=by nlinarith only [ll,mm,ha,ab,hs]
  rw [Nat.mul_sub,Nat.mul_sub,show 2*(s+3)-1=2*s+5 by omega]
  omega

theorem pay734 (hs:8≤s) (hl:42*(s+1)≤l+2) (lo:s*l≤e) (hi:e<(s+1)*l)
    (hc:4*l≤c) (floor:5*(s+3+1)*(s+3)≤9*(l-3)) : pay700 l e c (s+3) := by
  have big:=Nat.mul_le_mul_right l hs
  have sq : (s+3+1)*(s+3)≤3*l:=by rw [Nat.mul_assoc] at floor;omega
  have large:(s+1)*l=s*l+l:=by rw [Nat.add_mul,Nat.one_mul]
  have j:(s+3)*l=s*l+3*l:=by rw [Nat.add_mul]
  have k:(s+3+1)*l=s*l+4*l:=by rw [Nat.add_mul,Nat.one_mul,j];omega
  refine ⟨?_,by omega,?_,Nat.mul_le_mul (by omega) (by omega),Nat.mul_le_mul (by omega) (by omega)⟩
  · rw [show l-(s+3+1)+1=l-(s+3) by omega,Nat.mul_sub]
    omega
  have u:=Nat.mul_le_mul_right (e-l) (show e+3*l≤(s+3+1)*l by omega)
  have y:=Nat.mul_le_mul_left l (show 3*l≤2*e by omega)
  zify [show l≤e by omega] at u ⊢
  nlinarith only [u,y]

theorem screen734 (hs:8≤s) (hl:42*(s+1)≤l+2) (lo:s*l≤e) (hi:e<(s+1)*l)
    (hc:4*l≤c) (price:c*e≤r*l) (floor:5*(s+3+1)*(s+3)≤9*(l-3))
    (ceiling:5*(s+1)*(2*(s+3)-1)≤14*l) : screen705 l e c r (s+3) := by
  have big:=Nat.mul_le_mul_right l hs
  apply rate708 (v:=9) (by omega) (by omega) (by omega) price (by omega) (by omega) _ (by omega) floor
  · have x:=Nat.mul_le_mul_left l ceiling
    have y:=Nat.mul_le_mul_left (5*l) hc
    have z:=Nat.mul_le_mul_right (2*(s+3)-1) hi.le
    nlinarith only [x,y,z,Nat.zero_le (6*l*(2*(s+3)-1))]
  rw [Nat.mul_assoc,show (s+3+1)*l=(s+1)*l+3*l by ring]
  omega
#print axioms screen734
end RectangularH3.Upper.Ridge
