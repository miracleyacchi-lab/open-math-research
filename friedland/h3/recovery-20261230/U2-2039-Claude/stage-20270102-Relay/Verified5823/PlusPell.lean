import PlusOriginal
import U2Routed86
namespace RectangularH3.U2Jan.PlusPell
open Boundary Submission CentralRate
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {b u:ℕ}

structure Valid (b u:ℕ) : Prop where
  eq : 2*b*(b+6)+1=33*u*u
  big : 10000≤u
  lo : 4*u≤b
  hi : 100*b≤407*u

theorem larger (h:Valid b u) : Valid (65*b+264*u+192) (16*b+65*u+48) := by
  obtain ⟨e,t,l,v⟩:=h
  constructor
  · nlinarith only [e]
  all_goals omega

theorem arbitrarily (n:ℕ) : ∃ b u,n≤b ∧ Valid b u := by
  induction n with
  | zero => exact ⟨76562,18849,Nat.zero_le _,by constructor <;> decide +kernel⟩
  | succ n h =>
    obtain ⟨b,u,t,v⟩:=h
    exact ⟨_,_,by show n+1≤65*b+264*u+192;omega,larger v⟩

def H (b u:ℕ):=11*u-(b+6)
def T (b u:ℕ):=11*u-2*(b+6)
def M (b u:ℕ):=2*b-3*u
def R (b u:ℕ):=4*M b u + 1
variable (h:Valid b u)
include h
theorem relations : 8+b-2+T b u=H b u ∧ 8+b+H b u-2=11*u ∧
    M b u+3*u=2*b ∧ (2*b-M b u)*H b u=M b u*(8+b-2)+1 := by
  obtain ⟨e,t,l,v⟩:=h
  have x : M b u+3*u=2*b := by unfold M;omega
  have y : b+6+H b u=11*u := by unfold H;omega
  refine ⟨by unfold T;omega,by omega,x,?_⟩
  rw [show 2*b-M b u=3*u by omega,show 8+b-2=b+6 by omega]
  nlinarith only [e,congrArg (· * (b+6)) x,congrArg (3*u * ·) y]

theorem dim : 8*b*H b u=4*M b u*(11*u)+4 := by
  obtain ⟨_,d,w,e⟩:=relations h
  rw [show 2*b-M b u=3*u by omega,show 8+b-2=b+6 by omega] at e
  have l : b+6+H b u=11*u := by omega
  nlinarith only [e,congrArg (· * H b u) w,congrArg (M b u * ·) l]

theorem rank : expected 8 b (H b u)=R b u := by
  have d:=(relations h).2.1
  have y:=h.big
  have hp:0<11*u := by omega
  unfold expected R
  rw [Nat.ceilDiv_eq_add_pred_div,d,dim h]
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hp,Nat.succ_mul (4*M b u+1),Nat.succ_mul (4*M b u)]
    omega
  rw [Nat.le_div_iff_mul_le hp,Nat.succ_mul (4*M b u)]
  omega

theorem last : R b u*(8+b-2)/(8*b-R b u)=H b u := by
  have d:=(relations h).2.1
  have y:=h.big
  have w:=(relations h).2.2.1
  have r : R b u=4*M b u+1 := rfl
  have e : 8*b-R b u=12*u-1 := by omega
  have hp:0<8*b-R b u := by omega
  have a := dim h
  have k : 8+b-2+H b u=11*u := by omega
  have m : 8*b-R b u+R b u=8*b := by omega
  have l : R b u*(8+b-2)+4=H b u*(8*b-R b u)+11*u := by
    nlinarith only [a,congrArg (R b u * ·) k,congrArg (· * H b u) m,
      congrArg (· * (11*u)) r]
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hp,Nat.succ_mul]
    omega
  rw [Nat.le_div_iff_mul_le hp]
  omega

theorem nonhalf : ¬HalfBox.Half 8 b (R b u) := by
  obtain ⟨_,t,l,v⟩:=h
  rintro (e|⟨k,hk⟩)
  · unfold R at e;omega
  have x:b*10<b*k := by rw [←hk];unfold R M;omega
  have y:b*k<b*11 := by rw [←hk];unfold R M;omega
  have:=Nat.lt_of_mul_lt_mul_left x
  have:=Nat.lt_of_mul_lt_mul_left y
  omega

theorem check : PlusPlane.check 8 b (H b u)=true := by
  have er:=rank h
  have d:=(relations h).2.2.2
  obtain ⟨_,t,l,v⟩:=h
  unfold PlusPlane.check
  apply Bool.or_eq_true_iff.mpr
  left
  rw [er]
  unfold PlusPlane.axis
  dsimp only
  rw [show 8/2=4 by decide,show R b u/4=M b u by unfold R;omega,
    show R b u%4=1 by unfold R;omega]
  apply decide_eq_true
  have m : M b u+3*u=2*b := by unfold M;omega
  have r:M b u-b<2*b-M b u-2 := by omega
  rw [Nat.div_eq_of_lt r]
  exact ⟨rfl,by omega,by omega,by decide,by omega⟩

#print axioms arbitrarily
#print axioms rank
#print axioms last
#print axioms nonhalf
#print axioms check
end RectangularH3.U2Jan.PlusPell
