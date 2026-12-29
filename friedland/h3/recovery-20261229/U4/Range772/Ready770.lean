import Select769
namespace RectangularH3.Upper.Ridge.Windows
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 140000
variable {s j l e h c r : ℕ}

theorem peak770 (lp:448≤l) (he:5*l≤e) (cc:2*l≤c+54)
    (wid:e*(2*j-1)≤3*l*l) :
    (5*e-25*l)*(e*(2*j-1))+32*(e*l)*l≤32*(c*(e-l))*l := by
  have a:=Nat.mul_le_mul_left (5*e-25*l) wid
  have p:=Nat.mul_le_mul_left (e-l) (show 3*l≤2*c by omega)
  have q:=Nat.mul_le_mul_left l p
  zify [show 25*l≤5*e by omega,show l≤e by omega] at a q ⊢
  have z:=mul_nonneg (sq_nonneg (l:ℤ)) (show (0:ℤ)≤e+27*l by positivity)
  linarith only [a,q,z]

theorem ready770 (hs:23≤s) (miss:s*s≤l+3*s+12) (cc:2*l≤c+54)
    (loe:s*l≤e+60) (hi:e+60<(s+1)*l) (price:c*e≤r*l)
    (hj:j=s+2 ∨ j=s+3) (eq:e+h=j*l)
    (cut:(j+1)*(j+2)+l/(s-2)+1≤h) (cash:l+60≤h) :
    pay700 l e c j ∧ screen705 l e c r j := by
  obtain ⟨lp,wid,sq,_⟩:=broad769 hs miss
  have g:=Nat.mul_le_mul_right l hs
  have he:5*l≤e:=by omega
  obtain ⟨cost,main⟩:=cost769 hs lp loe eq cut
  have big:540≤l ∨ 702≤h:=by
    have v:=Nat.mul_le_mul (show 26≤j+1 by omega) (show 27≤j+2 by omega)
    exact .inr (v.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans cut))
  have ht:l+60≤j*l-e:=by omega
  have ccost:l*l≤(j*l-e)*(c-l):=by
    by_cases h1:540≤l
    · refine le_trans ?_ (Nat.mul_le_mul ht (show l-54≤c-l by omega))
      zify [show 54≤l by omega];zify at h1;linarith
    have v:=Nat.mul_le_mul_left l (show l≤540 by omega)
    have z:=Nat.mul_le_mul (show 702≤j*l-e by omega) (show l-54≤c-l by omega)
    rw [Nat.mul_comm 702,Nat.sub_mul] at z
    omega
  have small:e*(2*j-1)≤3*l*l:=by
    have x:=Nat.mul_le_mul (show e≤(s+1)*l by omega) (show 2*j-1≤2*s+5 by omega)
    nlinarith only [x,Nat.mul_le_mul_right l sq]
  refine ⟨⟨?_,by omega,main,ccost,?_⟩,
    screen760 (by omega) he (by omega) price (by omega) (by omega) cost (peak770 lp he cc small)⟩
  · have d:(j+1)*j≤h:=by
      have x:=Nat.mul_le_mul_left (j+1) (show j≤j+2 by omega)
      exact x.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans cut)
    rw [show l-(j+1)+1=l-j by omega,Nat.mul_sub,Nat.add_mul,one_mul]
    omega
  have v:=Nat.mul_le_mul_left l (show l≤2*(c-l) by omega)
  exact le_trans (by nlinarith only [v] : l*l≤(2*l)*(c-l)) (Nat.mul_le_mul_right _ (by omega))
#print axioms ready770
end RectangularH3.Upper.Ridge.Windows
