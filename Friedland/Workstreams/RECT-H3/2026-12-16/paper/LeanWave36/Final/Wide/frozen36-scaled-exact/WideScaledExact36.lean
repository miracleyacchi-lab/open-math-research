import WideScaledTwoThree36
import WideCriticalRates36
import WideExactRates36

/-! Both frequency and reduced denominator grow. This family is
strictly off the diagonal and violates the unscaled semigroup gate;
that last statement does not preclude other, unrelated earlier gates. -/
namespace RectangularH3.Wide29.Scaled23
open Packet.Multi.Spare
variable {r k b c : ℕ}

def B (r k : ℕ) := (2*r+1)*(3+(4*r+1)*k)
def C (r k : ℕ) := (4*r+1)*(3+(6*r+1)*k)
def R (r k : ℕ) := P r*(3+(6*r+1)*k)

theorem bounds (hr : 1≤r) (hk : 1≤k) :
    Strict (A r) (B r k) (C r k) ∧ W r≤B r k ∧ L (A r) (B r k)<C r k := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · unfold A;omega
  · unfold A B;ring_nf;omega
  · unfold B C;ring_nf;omega
  · unfold A B C Upper
    rw [show 6*(1+i)+2-1=6*(1+i)+1 by omega,Nat.mul_sub,Nat.mul_one]
    ring_nf
    omega
  · unfold W B;ring_nf;omega
  · unfold L A B C
    rw [show 6*(1+i)+2+(2*(1+i)+1)*(3+(4*(1+i)+1)*(1+j))-2 =
      6*(1+i)+(2*(1+i)+1)*(3+(4*(1+i)+1)*(1+j)) by omega]
    ring_nf
    omega

theorem exact_rank (hr : 1≤r) (hk : 1≤k) :
    expected (A r) (B r k) (C r k)=R r k := by
  apply exact_critical (bounds hr hk).1
  have h : A r+B r k+C r k-2=2*(4*r+1)*(3+(4*r+1)*k) := by
    have h' : A r+B r k+C r k=2*(4*r+1)*(3+(4*r+1)*k)+2 := by
      unfold A B C;ring
    omega
  rw [h]
  unfold A B C R P
  ring

theorem primitive (H : Strict (A r) b c)
    (h : Q r*expected (A r) b c=P r*c) :
    rateDen (A r) b c=Q r ∧ rateExcess (A r) b c=r*(6*r+1) := by
  let q := rateDen (A r) b c
  let s := rateExcess (A r) b c
  have hc := Nat.zero_lt_of_lt H.ordered₂
  have hd : q∣Q r := (rate_dvd H).mp ⟨P r,by rw [h,Nat.mul_comm]⟩
  have he : q*expected (A r) b c=(q+s)*c := (reduced_rate H).2.2.2.2
  have hf : Q r*(q+s)=P r*q := by
    apply Nat.eq_of_mul_eq_mul_right hc
    calc
      _ = Q r*((q+s)*c) := by ring
      _ = q*(Q r*expected (A r) b c) := by rw [←he];ring
      _ = _ := by rw [h];ring
  have hq : q=Q r := Nat.dvd_antisymm hd (forced_divisor hf)
  have hp : q+s=P r := Nat.eq_of_mul_eq_mul_left (show 0<Q r by unfold Q;omega)
    (hf.trans (by rw [hq,Nat.mul_comm]))
  have hP : P r=Q r+r*(6*r+1) := by unfold P Q;ring
  exact ⟨hq,show s=r*(6*r+1) by omega⟩

theorem outside_window (hr : 1≤r) (H : Strict (A r) b c)
    (h : Q r*expected (A r) b c=P r*c) :
    ¬rateWindow (A r) b (rateDen (A r) b c) (rateExcess (A r) b c) := by
  obtain ⟨h₁,h₂⟩ := primitive H h
  rw [h₁,h₂]
  unfold Q A rateWindow
  rintro (hq|⟨e,k,he,ha,_⟩)
  · omega
  have h₃ := Nat.le_mul_of_pos_left (6*r+1) hr
  have h₄ := Nat.le_mul_of_pos_left (r*(6*r+1)) he
  omega

theorem off_window_family (hr : 1≤r) (hk : 1≤k) :
    Strict (A r) (B r k) (C r k) ∧ L (A r) (B r k)<C r k ∧
    expected (A r) (B r k) (C r k)=R r k ∧
    ¬rateWindow (A r) (B r k) (rateDen (A r) (B r k) (C r k))
      (rateExcess (A r) (B r k) (C r k)) ∧
    GridSpan (A r) (B r k) (C r k) (R r k) := by
  obtain ⟨H,hb,hc⟩ := bounds hr hk
  have he := exact_rank hr hk
  have h : Q r*expected (A r) (B r k) (C r k)=P r*C r k := by
    rw [he];unfold Q R C;ring
  exact ⟨H,hc,he,outside_window hr H h,by rw [←he];exact joined hr H hb h⟩

#print axioms bounds
#print axioms exact_rank
#print axioms primitive
#print axioms outside_window
#print axioms off_window_family
end RectangularH3.Wide29.Scaled23
