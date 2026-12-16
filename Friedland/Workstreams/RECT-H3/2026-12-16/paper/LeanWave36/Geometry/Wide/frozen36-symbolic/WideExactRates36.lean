import WideGeneral36

/-! A symbolic family witnessing arbitrarily high reduced denominator
in the exact (zero-slack) budget. No instance enumeration is used. -/
namespace RectangularH3.Wide29
open Packet.Multi.Spare
variable {a b c R q r : ℕ}

theorem exact_critical (H : Strict a b c) (h : a*b*c=(a+b+c-2)*R) :
    expected a b c=R := by
  have ha := H.first
  have hp : 0<a+b+c-2 := by omega
  obtain ⟨_,_,hl,hu⟩ := ceiling_bounds H
  rw [h] at hl hu
  have h₁ := Nat.le_of_mul_le_mul_left hl hp
  rw [←Nat.mul_succ] at hu
  have h₂ := Nat.lt_of_mul_lt_mul_left hu
  omega

theorem no_short_denominator (hc : 0<c) (he : q*R=(q+1)*c)
    (hr : 0<r) (hrq : r<q) : ¬c∣r*R := by
  rintro ⟨k,hk⟩
  have h₀ : q*k=r*(q+1) := by
    apply Nat.eq_of_mul_eq_mul_left hc
    calc
      _ = q*(c*k) := by ring
      _ = r*(q*R) := by rw [←hk];ring
      _ = _ := by rw [he];ring
  have h₁ : q∣r := by
    refine ⟨k-r,?_⟩
    rw [Nat.mul_sub,h₀,Nat.mul_succ,Nat.mul_comm q r,Nat.add_sub_cancel_left]
  exact (not_le_of_gt hrq) (Nat.le_of_dvd hr h₁)

namespace ExactRates

def B (A Q : ℕ) := (Q+2)*(Q*A+1)
def C (A Q : ℕ) := (Q+1)*(Q*A*A)
def K (A Q : ℕ) := (Q+2)*(Q*A*A)

theorem bounds {A Q : ℕ} (ha : 3≤A) (hq : 2≤Q) :
    Strict (A+1) (B A Q) (C A Q) ∧ (Q+1)*(Q+1)-1≤B A Q := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hq
  refine ⟨⟨by omega,?_,?_,?_⟩,?_⟩
  · unfold B;ring_nf;omega
  · unfold B C;ring_nf;omega
  · unfold Upper B C
    rw [Nat.add_sub_cancel]
    rw [Nat.mul_sub,Nat.mul_one]
    ring_nf
    omega
  · unfold B;ring_nf;omega

theorem exact_rank {A Q : ℕ} (ha : 3≤A) (hq : 2≤Q) :
    expected (A+1) (B A Q) (C A Q)=K A Q := by
  apply exact_critical (bounds ha hq).1
  have hv : A+1+B A Q+C A Q-2=(Q+1)*(A+1)*(Q*A+1) := by
    have h : A+1+B A Q+C A Q=(Q+1)*(A+1)*(Q*A+1)+2 := by
      unfold B C;ring
    omega
  rw [hv]
  unfold B C K
  ring

/-- For all A≥3 and Q≥2 the exact reduced denominator is Q+1. -/
theorem arbitrary_rate {A Q : ℕ} (ha : 3≤A) (hq : 2≤Q) :
    Strict (A+1) (B A Q) (C A Q) ∧
    expected (A+1) (B A Q) (C A Q)=K A Q ∧
    (∀ r : ℕ, 0<r → r<Q+1 → ¬C A Q∣r*K A Q) ∧
    GridSpan (A+1) (B A Q) (C A Q) (K A Q) := by
  obtain ⟨H,hb⟩ := bounds ha hq
  have he := exact_rank ha hq
  have hr : (Q+1)*K A Q=(Q+1+1)*C A Q := by unfold C K;ring
  have hc := H.ordered₂
  refine ⟨H,he,fun _ => no_short_denominator (by omega) hr,?_⟩
  rw [←he]
  exact simple_excess H (by omega : 3≤Q+1) hb (by rw [he];exact hr)

#print axioms bounds
#print axioms exact_rank
#print axioms arbitrary_rate
end ExactRates
end RectangularH3.Wide29
