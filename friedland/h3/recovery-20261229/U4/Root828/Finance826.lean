import Rows825
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 159000
variable {s l j e c h r:ℕ}
theorem cost826 (hs:8≤s) (hl:200≤l) (loe:s*l≤e+72)
    (eq:e+h=j*l) (cut:(j+1)*(j+2)+l/(s-2)+1≤h) :
    2*(e*e)+(j+1)*(e-l)*(2*j+3)≤(j+1)*(e-l)*(2*l) ∧
    e*e≤(j+1)*l*(e-l) := by
  have bound:(s-2)*l≤e-l:=by
    rw [Nat.sub_mul];have g:=Nat.mul_le_mul_right l hs;omega
  have el:l≤e:=by have g:=Nat.mul_le_mul_right l hs;omega
  have z:l<(l/(s-2)+1)*(s-2):=(Nat.div_lt_iff_lt_mul (by omega:0<s-2)).mp (by omega)
  have price:l*l≤(h-(j+1)*(j+2))*(e-l):=by
    have x:=Nat.mul_le_mul (show l/(s-2)+1≤h-(j+1)*(j+2) by omega) bound
    exact le_trans (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right l z.le) x
  have w:=congrArg (fun u=>u*(e-l)) eq
  have g:=Nat.mul_le_mul_left (j+1) (show 0≤e-l by omega)
  have rem:(j+1)*(j+2)≤h:=((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans cut
  zify [el,rem] at price w g ⊢
  constructor
  · linarith only [price,w,g]
  have k:=mul_nonneg (show (0:ℤ)≤(j+1)*(j+2) by positivity)
    (show (0:ℤ)≤(e:ℤ)-l by omega)
  linarith only [price,w,k]
theorem peak826 (lp:200≤l) (he:5*l≤e) (cc:2*l≤c+54)
    (wid:e*(2*j-1)≤3*l*l) :
    (5*e-25*l)*(e*(2*j-1))+32*(e*l)*l≤32*(c*(e-l))*l := by
  have a:=Nat.mul_le_mul_left (5*e-25*l) wid
  have p:=Nat.mul_le_mul_left (e-l) (show 3*l≤2*c by omega)
  have q:=Nat.mul_le_mul_left l p
  zify [show 25*l≤5*e by omega,show l≤e by omega] at a q ⊢
  have z:=mul_nonneg (sq_nonneg (l:ℤ)) (show (0:ℤ)≤e+27*l by positivity)
  linarith only [a,q,z]


theorem edge826 (_lo:15*l≤e+72) (hi:e+72<16*l) (lp:200≤l) (lt:l≤215)
    (paid:(e/l)*(e/l-1)+2*min (e/l) (e%l)≤l+10) : e≤15*l+(l-200)/2 := by
  rcases lt_or_ge e (15*l) with sm|sm
  · omega
  have p:0<l:=by omega
  have a:15≤e/l:=(Nat.le_div_iff_mul_le p).mpr sm
  have b:e/l<16:=(Nat.div_lt_iff_lt_mul p).mpr (by omega)
  have u:=Nat.div_add_mod' e l
  rw [show e/l=15 by omega] at u paid
  omega

theorem ready826 (lp:200≤l) (lt:l≤215) (cc:2*l<c+54)
    (lo:15*l≤e+72) (hi:e≤15*l+(l-200)/2) (price:c*e≤r*l)
    (eq:e+h=17*l) : pay700 l e c 17 ∧ screen705 l e c r 17 := by
  have he:5*l≤e:=by omega
  obtain ⟨cost,main⟩:=cost826 (s:=15) (j:=17) (by decide) lp lo eq (by omega)
  have major:l*l≤(17*l-e)*(c-l):=by
    have p:=Nat.mul_le_mul (show 3*l≤2*(17*l-e) by omega) (show 2*l≤3*(c-l) by omega)
    nlinarith only [p]
  have minor:l*l≤(e-l)*(c-l):=by
    exact major.trans (Nat.mul_le_mul_right _ (by omega))
  have small:e*(2*17-1)≤3*l*l:=by
    have z:=Nat.mul_le_mul_left l lp
    nlinarith
  refine ⟨⟨by omega,by omega,main,major,minor⟩,?_⟩
  exact screen760 (by omega) he (by omega) price (by decide) (by omega) cost (peak826 lp he cc.le small)
#print axioms edge826
#print axioms ready826
end RectangularH3.Upper.Ridge.Fine
