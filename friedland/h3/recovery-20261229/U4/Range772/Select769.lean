import Cert768
namespace RectangularH3.Upper.Ridge.Windows
set_option Elab.async false
set_option maxHeartbeats 11000000
set_option maxRecDepth 135000
variable {s j l e h c r : ℕ}

theorem broad769 (hs:23≤s) (miss:s*s≤l+3*s+12) :
    448≤l ∧ 18*s≤l ∧ (s+1)*(2*s+5)≤3*l ∧
    (s+4)*(s+5)+l/(s-2)+1≤2*l+60 := by
  have g:=Nat.mul_le_mul_left s hs
  have p:=Nat.mul_le_mul_right (l/(s-2)) (show 21≤s-2 by omega)
  have d:=Nat.div_mul_le_self l (s-2)
  rw [Nat.mul_comm (s-2)] at p
  constructor
  · nlinarith only [g,hs,miss]
  constructor
  · nlinarith only [g,hs,miss]
  constructor
  · nlinarith only [g,hs,miss]
  nlinarith only [g,hs,miss,p,d]

theorem select769 (hs:23≤s) (miss:s*s≤l+3*s+12)
    (lo:s*l≤e+60) (hi:e+60<(s+1)*l) :
    ∃ j h, (j=s+2 ∨ j=s+3) ∧ e+h=j*l ∧ low s j l≤h ∧ h≤high s j l ∧
      (j+1)*(j+2)+l/(s-2)+1≤h ∧ l+60≤h := by
  have lim:=(broad769 hs miss).2.2.2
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

theorem cost769 (hs:23≤s) (hl:448≤l) (loe:s*l≤e+60)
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
#print axioms cost769
end RectangularH3.Upper.Ridge.Windows
