import Cert777
namespace RectangularH3.Upper.Ridge.Fine
set_option Elab.async false
set_option maxHeartbeats 11000000
set_option maxRecDepth 135000
variable {s j l e h c r : ℕ}

def minL (s:ℕ):ℕ:=max (s*s-(3*s+12)) (cut s+46)
def small (s:ℕ) : Prop :=
  67≤cut s ∧ cut s≤413 ∧ (22≤s → cut s=67) ∧
  216≤minL s ∧ (s+1)*(2*s+5)≤3*minL s ∧ 6*((s+4)*(s+5))≤11*minL s+420
instance (s:ℕ) : Decidable (small s):=by unfold small;infer_instance

theorem small778 (hs:8≤s) (top:s≤23) : small s := by
  have z:(List.range 16).all (fun i=>decide (small (8+i)))=true:=by decide +kernel
  have q:=of_decide_eq_true (List.all_eq_true.mp z (s-8) (List.mem_range.mpr (by omega)))
  simpa only [Nat.add_sub_of_le hs] using q

theorem broad778 (hs:8≤s) (top:s≤23) (ml:minL s≤l) :
    216≤l ∧ (s+1)*(2*s+5)≤3*l ∧ (s+4)*(s+5)+l/(s-2)+1≤2*l+72 := by
  obtain ⟨_,_,_,p,q,u⟩:=small778 hs top
  have v:=Nat.mul_le_mul_right (l/(s-2)) (show 6≤s-2 by omega)
  have d:=Nat.div_mul_le_self l (s-2)
  rw [Nat.mul_comm (s-2)] at v
  omega

theorem select778 (hs:8≤s) (top:s≤23) (ml:minL s≤l)
    (lo:s*l≤e+72) (hi:e+72<(s+1)*l) :
    ∃ j h, (j=s+2 ∨ j=s+3) ∧ e+h=j*l ∧ low s j l≤h ∧ h≤high s j l ∧
      (j+1)*(j+2)+l/(s-2)+1≤h ∧ l+72≤h := by
  have lim:=(broad778 hs top ml).2.2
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

theorem cost778 (hs:8≤s) (hl:216≤l) (loe:s*l≤e+72)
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
#print axioms cost778
end RectangularH3.Upper.Ridge.Fine
