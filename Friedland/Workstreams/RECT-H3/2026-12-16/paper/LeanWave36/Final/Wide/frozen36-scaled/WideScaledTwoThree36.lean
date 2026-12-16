import WideScaledRibbon36

/-! A common numerator with excess much larger than the first axis.
The two scales consume separate scaled pure charts. No unproved
unscaled chart or proportionality of tangent vectors is required. -/
namespace RectangularH3.Wide29.Scaled23
open Packet.Multi.Spare
variable {r b c : ℕ}

def A (r : ℕ) := 6*r+2
def Q (r : ℕ) := 4*r+1
def P (r : ℕ) := (3*r+1)*(2*r+1)
def W (r : ℕ) := 18*r+6

theorem core_two (hr : 1≤r) : Scaled (A r) (Q r) (P r) 2 (W r) := by
  unfold A Q P W
  refine tiled_scale (e:=3) (g:=2*r) (m:=6*r+1) (n:=1)
    (u:=6*r+2) (v:=0) (by decide) (by decide) (by omega) (by decide)
    (by omega) (by ring) (by omega) (.inl rfl) (by omega) ?_ (by omega)
  rw [show (4*r+1)*2-(6*r+1)*1=2*r+1 by omega,Nat.zero_mul]
  ring

theorem core_three (hr : 1≤r) : Scaled (A r) (Q r) (P r) 3 (W r) := by
  unfold A Q P W
  refine tiled_scale (e:=2) (g:=3*r) (m:=6*r+1) (n:=1)
    (u:=3*r+1) (v:=3*r+1) (by decide) (by decide) (by omega) (by decide)
    (by omega) (by ring) (by omega) (.inr (by omega)) (by omega) ?_ (by omega)
  rw [show (4*r+1)*3-(6*r+1)*1=6*r+2 by omega,
    show (4*r+1)*3-(6*r+1)*(1+1)=1 by omega]
  ring

theorem eight (r : ℕ) : 8*P r=Q r*(12*r+7)+1 := by unfold P Q;ring

theorem forced_divisor {N : ℕ} (h : Q r*N=P r*c) : Q r∣c := by
  have hj : Q r*(8*N)=Q r*((12*r+7)*c)+c := by
    calc
      _ = 8*(Q r*N) := by ring
      _ = 8*P r*c := by rw [h];ring
      _ = _ := by rw [eight];ring
  refine ⟨8*N-(12*r+7)*c,?_⟩
  rw [Nat.mul_sub,hj,Nat.add_sub_cancel_left]

theorem joined (hr : 1≤r) (H : Strict (A r) b c)
    (hb : W r≤b) (h : Q r*expected (A r) b c=P r*c) :
    GridSpan (A r) b c (expected (A r) b c) := by
  obtain ⟨n,hn⟩ := forced_divisor h
  have hn' : 2*(2-1)≤n := by
    have h₀ := H.ordered₂
    by_contra! hz
    have h₁ := Nat.mul_le_mul_left (Q r) (show n≤1 by omega)
    unfold W at hb
    unfold Q at hn h₁
    omega
  obtain ⟨i,j,hij⟩ := coin (by decide : 0<2) hn'
  exact scaled_critical H (by unfold Q;omega) (by unfold Q A;omega)
    hb hb (core_two hr) (core_three hr) hn hij h

#print axioms core_two
#print axioms core_three
#print axioms forced_divisor
#print axioms joined
end RectangularH3.Wide29.Scaled23
