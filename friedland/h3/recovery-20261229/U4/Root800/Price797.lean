import Use796

namespace RectangularH3.Upper.Ridge.Fine
set_option Elab.async false
set_option maxHeartbeats 11000000
set_option maxRecDepth 135000
variable {s j l e h c r : ℕ}

theorem front797 (hs:8≤s) (ht:s≤18) (lp:216≤l) (small:s*(s-1)≤l+10) :
    216≤l ∧ (s+1)*(2*s+5)≤3*l ∧ (s+4)*(s+5)+l/(s-2)+1≤2*l+72 ∧
      (s+3)*(s+4)+l/(s-2)+1+s≤2*l := by
  interval_cases s <;> omega

theorem select797 (hs:8≤s) (top:s≤18) (hl:216≤l) (ml:s*(s-1)≤l+10)
    (lo:s*l≤e+72) (hi:e+72<(s+1)*l) :
    ∃ j h, (j=s+2 ∨ j=s+3) ∧ e+h=j*l ∧ low s j l≤h ∧ h≤high s j l ∧
      (j+1)*(j+2)+l/(s-2)+1≤h ∧ l+72≤h := by
  have lim:=(front797 hs top hl ml).2.2.1
  have q:0≤l/(s-2):=Nat.zero_le _
  rw [Nat.add_mul,one_mul] at hi
  by_cases t:e+((s+2+1)*(s+2+2)+l/(s-2)+1)≤(s+2)*l
  · refine ⟨s+2,(s+2)*l-e,.inl rfl,?_⟩
    simp only [low,high,if_true,max_le_iff,Nat.add_mul s 2 l] at t ⊢
    omega
  refine ⟨s+3,(s+3)*l-e,.inr rfl,?_⟩
  rw [show s+2+1=s+3 by omega,show s+2+2=s+4 by omega,Nat.add_mul s 2 l] at t
  simp only [low,high,max_le_iff,show s+3+1=s+4 by omega,show s+3+2=s+5 by omega,if_neg (show ¬s+3=s+2 by omega),Nat.add_mul s 3 l]
  omega

theorem ready797 (hs:8≤s) (top:s≤18) (hl:216≤l) (ml:s*(s-1)≤l+10) (cc:2*l≤c+54)
    (loe:s*l≤e+72) (hi:e+72<(s+1)*l) (price:c*e≤r*l)
    (hj:j=s+2 ∨ j=s+3) (eq:e+h=j*l)
    (cut:(j+1)*(j+2)+l/(s-2)+1≤h) (cash:l+72≤h) :
    pay700 l e c j ∧ screen705 l e c r j := by
  obtain ⟨lp,sq,_⟩:=front797 hs top hl ml
  have g:=Nat.mul_le_mul_right l hs
  have he:5*l≤e:=by omega
  obtain ⟨cost,main⟩:=cost778 (by omega : 8≤s) lp loe eq cut
  have ht:l+72≤j*l-e:=by omega
  have ccost:l*l≤(j*l-e)*(c-l):=by
    refine le_trans ?_ (Nat.mul_le_mul ht (show l-54≤c-l by omega))
    zify [show 54≤l by omega];zify at lp;linarith
  have small:e*(2*j-1)≤3*l*l:=by
    have x:=Nat.mul_le_mul (show e≤(s+1)*l by omega) (show 2*j-1≤2*s+5 by omega)
    nlinarith only [x,Nat.mul_le_mul_right l sq]
  refine ⟨⟨?_,by omega,main,ccost,?_⟩,
    screen760 (by omega) he (by omega) price (by omega) (by omega) cost (peak779 lp he cc small)⟩
  · have d:(j+1)*j≤h:=by
      have x:=Nat.mul_le_mul_left (j+1) (show j≤j+2 by omega)
      exact x.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans cut)
    rw [show l-(j+1)+1=l-j by omega,Nat.mul_sub,Nat.add_mul,one_mul]
    omega
  have v:=Nat.mul_le_mul_left l (show l≤2*(c-l) by omega)
  exact le_trans (by nlinarith only [v] : l*l≤(2*l)*(c-l)) (Nat.mul_le_mul_right _ (by omega))
#print axioms ready797
end RectangularH3.Upper.Ridge.Fine
