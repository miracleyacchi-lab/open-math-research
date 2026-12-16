import WideSymmetricFinal36
import WideExactRates36

/-! Symbolic nonvacuity of the harmonic rate, simultaneously unbounded
in the rate and reduced denominator, off the diagonal at zero slack. -/
namespace RectangularH3.Wide29.Harmonic
open Packet.Multi.Spare

def B (h k : ℕ) := (h+1)*(2+(2*h+1)*k)
def C (h k : ℕ) := (2*h+1)*(2+(3*h+1)*k)
def R (h k : ℕ) := (h+1)*(h+1)*(2+(3*h+1)*k)

variable {h k c r N : ℕ}

theorem bounds (hh : 1≤h) (hk : 1≤k) :
    Strict (2*h+2) (B h k) (C h k) ∧
    2*h+2+B h k-2<C h k := by
  have h₁ : B h k = 2*h+2+(h+1)*(2*h+1)*k := by unfold B;ring
  have h₂ : C h k = 2*h+B h k + 2*h*(2*h+1)*k := by unfold B C;ring
  have hp : 0<2*h*(2*h+1)*k := by positivity
  have h₃ : 2+(3*h+1)*k+1<B h k := by
    have h₄ : B h k=2+(3*h+1)*k+2*h+2*h*h*k := by unfold B;ring
    omega
  refine ⟨⟨by omega,by omega,by omega,?_⟩,by omega⟩
  unfold C Upper
  rw [show 2*h+2-1=2*h+1 by omega]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

theorem exact_rank (hh : 1≤h) (hk : 1≤k) :
    expected (2*h+2) (B h k) (C h k)=R h k := by
  apply exact_critical (bounds hh hk).1
  have hv : 2*h+2+B h k+C h k-2=2*(2*h+1)*(2+(2*h+1)*k) := by
    have h₀ : 2*h+2+B h k+C h k=2*(2*h+1)*(2+(2*h+1)*k)+2 := by
      unfold B C;ring
    omega
  rw [hv]
  unfold B C R
  ring

theorem shortest (hc : 0<c) (he : (2*h+1)*N=(h+1)*(h+1)*c)
    (hr : 0<r) (hu : r<2*h+1) : ¬c∣r*N := by
  rintro ⟨s,hs⟩
  have h₀ : (2*h+1)*s=r*((h+1)*(h+1)) := by
    apply Nat.eq_of_mul_eq_mul_left hc
    calc
      _ = (2*h+1)*(c*s) := by ring
      _ = r*((2*h+1)*N) := by rw [←hs];ring
      _ = _ := by rw [he];ring
  have h₁ : (2*h+1)*(4*s)=(2*h+1)*(r*(2*h+3))+r := by
    calc
      _ = 4*((2*h+1)*s) := by ring
      _ = _ := by rw [h₀];ring
  have hd : 2*h+1∣r := by
    refine ⟨4*s-r*(2*h+3),?_⟩
    rw [Nat.mul_sub,h₁,Nat.add_sub_cancel_left]
  exact (not_le_of_gt hu) (Nat.le_of_dvd hr hd)

theorem arbitrary_harmonic (hh : 1≤h) (hk : 1≤k) :
    Strict (2*h+2) (B h k) (C h k) ∧
    2*h+2+B h k-2<C h k ∧
    expected (2*h+2) (B h k) (C h k)=R h k ∧
    (2*h+3)*C h k<4*R h k ∧
    (∀ r : ℕ, 0<r → r<2*h+1 → ¬C h k∣r*R h k) ∧
    GridSpan (2*h+2) (B h k) (C h k) (R h k) := by
  obtain ⟨H,hb⟩ := bounds hh hk
  have hx := exact_rank hh hk
  have he : (2*h+1)*R h k=(h+1)*(h+1)*C h k := by unfold R C;ring
  have hc := H.ordered₂
  have hp : 4*R h k=(2*h+3)*C h k+(2+(3*h+1)*k) := by unfold R C;ring
  refine ⟨H,hb,hx,by omega,fun _ => shortest (by omega) he,?_⟩
  rw [←hx]
  exact square_rate H (by rw [hx,show h+h+1=2*h+1 by omega];exact he)

#print axioms bounds
#print axioms exact_rank
#print axioms shortest
#print axioms arbitrary_harmonic
end RectangularH3.Wide29.Harmonic
