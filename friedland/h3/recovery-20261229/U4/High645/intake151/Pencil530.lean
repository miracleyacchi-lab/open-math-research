import Sixty
namespace RectangularH3.Upper.Ridge
open Paper89
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 140000
variable {a b c l e k r p w : ℕ}

/-- Large restriction ranks, using the exact lower endpoint from V24 (49).
The correction for a negative slope is paid for by the same endpoint. -/
theorem correction (_hl : 0<l) (cc : l<c) (le : 2*l≤e)
    (hi : e+2*l≤k*l) (cost : l*l≤(k*l-e-l)*(c-l))
    (cut : w<l) (clip : (c-l)*(e*w-l*p)≤l*w*(l-w)) :
    e*l*(e*w-l*p)+e*e*w*(l-w)≤c*l*(e*w-l*p)+k*l*(e-l)*w*(l-w) := by
  have gap : e*e≤k*l*(e-l) := by
    have a0:=Nat.mul_le_mul_right (e-l) hi
    have a1:=Nat.mul_le_mul_right l le
    zify [show l≤e by omega] at a0 ⊢
    nlinarith only [a0,a1]
  rcases le_total e c with h|h
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ gap))
  have reserve : e*e*(c-l)+(e-c)*(l*l)≤k*l*(e-l)*(c-l) := by
    have z:=Nat.mul_le_mul_right (e-l) cost
    zify [show l≤e by omega,cc.le,h,show e≤k*l by omega,show l≤k*l-e by omega] at z ⊢
    nlinarith only [z]
  have fac:=Nat.mul_le_mul_right (w*(l-w)) reserve
  have g:=Nat.mul_le_mul_left ((e-c)*l) clip
  apply Nat.le_of_mul_le_mul_left (c:=c-l) _ (by omega)
  generalize e*w-l*p=t at *
  zify [cc.le,h,cut.le,show l≤e by omega] at fac g ⊢
  nlinarith only [fac,g]

theorem largePoint (hl : 0<l) (cc : l<c) (le : 2*l<e)
    (hi : e+2*l≤k*l) (limit : k*l≤2*e) (cost : l*l≤(k*l-e-l)*(c-l))
    (price : c*e≤r*l) (cut : w<l) (wp : w≤p) (pe : p≤e)
    (hp : (1+r*w-w*(e+l-w)+(c-l-1))/(c-l)≤p) :
    p*(e-p)<1+r*w-c*p+k*(l-w)*(p-w) := by
  by_cases zero : p=0
  · have : w=0:=by omega
    simp [zero,this]
  by_cases easy : e*w≤l*p
  · have strict : e*e<k*l*(e-l) := by
      have a0:=Nat.mul_le_mul_right (e-l) hi
      have a1:=Nat.mul_lt_mul_of_pos_right le hl
      zify [show l≤e by omega] at a0 ⊢
      nlinarith only [a0,a1]
    have g:=Nat.mul_le_mul_left (p*e+k*l*(l-w)) easy
    have strong:=Nat.mul_lt_mul_of_pos_right strict (Nat.mul_pos (show 0<p by omega) (show 0<l-w by omega))
    have nonneg:=Nat.zero_le (e*l*(1+r*w-c*p))
    apply Nat.lt_of_mul_lt_mul_left (a:=e*l)
    zify [wp,pe,cut.le,show l≤e by omega] at g nonneg strong ⊢
    nlinarith only [g,nonneg,strong]
  have h : l*p≤e*w:=by omega
  have v:=(Nat.div_lt_iff_lt_mul (by omega : 0<c-l)).1 (show
      (1+r*w-w*(e+l-w)+(c-l-1))/(c-l)<p+1 by omega)
  rw [Nat.add_mul,Nat.one_mul] at v
  have z : 1+r*w≤p*(c-l)+w*(e+l-w):=by omega
  have clip : (c-l)*(e*w-l*p)≤l*w*(l-w) := by
    have z1:=Nat.mul_le_mul_left l z
    have z2:=Nat.mul_le_mul_right w price
    zify [cc.le,h,cut.le,show w≤e+l by omega] at z1 ⊢
    nlinarith only [z1,z2,hl]
  let Y:=1+r*w-c*p
  have yp : 1+r*w ≤ Y+c*p := by unfold Y;omega
  have reserve:=correction hl cc le.le hi cost cut clip
  have g:=Nat.mul_le_mul_right ((l-w)*(e*w-l*p)) limit
  have xx:=Nat.mul_le_mul_right (l*w) price
  have yy:=Nat.mul_le_mul_left (l*l) yp
  have sq:=sq_nonneg ((e:ℤ)*w-(l:ℤ)*p)
  have pos:=Nat.mul_pos hl hl
  apply Nat.lt_of_mul_lt_mul_left (a:=l*l)
  change l*l*(p*(e-p))<l*l*(Y+k*(l-w)*(p-w))
  zify [wp,pe,cut.le,h,show l≤e by omega] at reserve g xx yy pos ⊢
  nlinarith only [reserve,g,xx,yy,pos,sq]

theorem large (hl : 0<l) (cc : l<c) (le : 2*l<e)
    (hi : e+2*l≤k*l) (limit : k*l≤2*e) (cost : l*l≤(k*l-e-l)*(c-l))
    (price : c*e≤r*l) (cut : w<l) :
    bounded e c r w (k*(l-w)) (max w ((1+r*w-w*(e+l-w)+(c-l-1))/(c-l)))
      (min e (w*(e+l-w)/l)) := by
  apply boundFrom (by omega) (le_max_left _ _) (min_le_left _ _)
  intro p low high
  exact largePoint hl cc le hi limit cost price cut ((le_max_left _ _).trans low)
    high ((le_max_right _ _).trans low)

#print axioms large
end RectangularH3.Upper.Ridge
