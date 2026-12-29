import Long834
namespace RectangularH3.Upper.Ridge.Fine
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 159000
variable {a b s l j e c h r:ℕ}
theorem cost835 (hs:8≤s) (hl:172≤l) (loe:s*l≤e+72)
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
theorem peak835 (lp:172≤l) (he:5*l≤e) (cc:2*l≤c+54)
    (wid:e*(2*j-1)≤3*l*l) :
    (5*e-25*l)*(e*(2*j-1))+32*(e*l)*l≤32*(c*(e-l))*l := by
  have a:=Nat.mul_le_mul_left (5*e-25*l) wid
  have p:=Nat.mul_le_mul_left (e-l) (show 3*l≤2*c by omega)
  have q:=Nat.mul_le_mul_left l p
  zify [show 25*l≤5*e by omega,show l≤e by omega] at a q ⊢
  have z:=mul_nonneg (sq_nonneg (l:ℤ)) (show (0:ℤ)≤e+27*l by positivity)
  linarith only [a,q,z]



theorem select835 (lp:172≤l) (lt:l≤215)
    (lo:14*l≤e+72) (hi:e+72<15*l)
    (left:(e/l)*(e/l-1)+2*min (e/l) (e%l)≤l+10) :
    ∃ j h, (j=16 ∨ j=17) ∧ e+h=j*l ∧ low 14 j l≤h ∧ h≤high 14 j l ∧
      (j+1)*(j+2)+l/12+1≤h ∧ (j=17 → 200≤l) ∧
      e≤(if 200≤l then 15*l-73 else 14*l+(l-172)/2) := by
  have thin (sm:l<200) : e≤14*l+(l-172)/2 := by
    rcases lt_or_ge e (14*l) with h|h
    · omega
    have a:14≤e/l:=(Nat.le_div_iff_mul_le (by omega:0<l)).mpr h
    have b:e/l<15:=(Nat.div_lt_iff_lt_mul (by omega:0<l)).mpr (by omega)
    have u:=Nat.div_add_mod' e l
    rw [show e/l=14 by omega] at u left
    omega
  have top:e≤(if 200≤l then 15*l-73 else 14*l+(l-172)/2):=by
    split
    · omega
    exact thin (by omega)
  by_cases cut:e+((16+1)*(16+2)+l/12+1)≤16*l
  · refine ⟨16,16*l-e,.inl rfl,by omega,?_,?_,by omega,by omega,top⟩
    · unfold low;rw [if_pos rfl];omega
    unfold high;rw [if_pos rfl];omega
  have big:200≤l:=by by_contra! z;have:=thin z;omega
  refine ⟨17,17*l-e,.inr rfl,by omega,?_,?_,by omega,by omega,top⟩
  · unfold low;rw [if_neg (by decide:¬17=14+2)];omega
  unfold high;rw [if_neg (by decide:¬17=14+2),show 14-2=12 by rfl];omega

theorem ready835 (lp:172≤l) (lt:l≤215) (cc:2*l<c+54)
    (lo:14*l≤e+72) (hi:e+72<15*l) (price:c*e≤r*l)
    (hj:j=16 ∨ j=17) (eq:e+h=j*l) (cut:(j+1)*(j+2)+l/12+1≤h) :
    pay700 l e c j ∧ screen705 l e c r j := by
  have he:5*l≤e:=by omega
  obtain ⟨cost,main⟩:=cost835 (s:=14) (j:=j) (by decide) lp lo eq cut
  have bill:300≤h ∧ (j+1)*j≤h ∧ 2*l≤3*(c-l):=by
    rcases hj with rfl|rfl <;> omega
  have major:l*l≤(j*l-e)*(c-l):=by
    have p:=Nat.mul_le_mul (show 300≤j*l-e by omega) (show l-53≤c-l by omega)
    have f:=Nat.mul_le_mul_left l lt
    zify [show 53≤l by omega] at p
    nlinarith
  have minor:l*l≤(e-l)*(c-l):=by
    have z:=Nat.mul_le_mul (show 3*l≤e-l by omega) bill.2.2
    nlinarith only [z,Nat.zero_le (l*l)]
  have small:e*(2*j-1)≤3*l*l:=by
    have z:=Nat.mul_le_mul (show e≤15*l by omega) (show 2*j-1≤33 by omega)
    nlinarith only [z,Nat.mul_le_mul_left l lp]
  refine ⟨⟨?_,by omega,main,major,minor⟩,?_⟩
  · rw [show l-(j+1)+1=l-j by omega,Nat.mul_sub,Nat.add_mul,one_mul];omega
  exact screen760 (by omega) he (by omega) price (by omega) (by omega) cost (peak835 lp he cc.le small)
#print axioms select835
#print axioms ready835
end RectangularH3.Upper.Ridge.Fine
