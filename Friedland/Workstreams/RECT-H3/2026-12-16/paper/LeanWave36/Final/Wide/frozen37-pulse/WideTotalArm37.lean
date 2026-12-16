import WideBiPulse37
import WideBand34

/-! The entire mixed-arm volume range for a≥3. Both the geometric
selection and the induction use actual Split26 charts. -/
namespace RectangularH3.Wide29.Poles
open Split26
variable {a b c p y : ℕ}

theorem mixed_three (hb : 0<b) (hc : 0<c) (hp : b≤p) (hy : c≤y)
    (hv : 3*b*c≤b*y+c*p) : NatRealized 3 b c 0 0 y p := by
  let r := min b (p-b)
  let s := min c (y-c)
  have hr : r≤b := Nat.min_le_left _ _
  have hs : s≤c := Nat.min_le_left _ _
  have hr' : r≤p-b := Nat.min_le_right _ _
  have hs' : s≤y-c := Nat.min_le_right _ _
  have h₀ : b*c≤r*c+s*b := by
    by_cases h₁ : 2*b≤p
    · have he : r=b := min_eq_left (by omega)
      rw [he];omega
    by_cases h₂ : 2*c≤y
    · have he : s=c := min_eq_left (by omega)
      rw [he,Nat.mul_comm c b];omega
    have h₃ : r+b=p := by unfold r;omega
    have h₄ : s+c=y := by unfold s;omega
    rw [←h₃,←h₄,Nat.mul_add,Nat.mul_add,Nat.mul_comm b s,Nat.mul_comm c r,
      Nat.mul_comm c b,Nat.mul_assoc] at hv
    omega
  exact extraZ (extraY (Pulse.balanced_three hb hc hr hs h₀) (by omega)) (by omega)

private theorem simple_y (b c : ℕ) : NatRealized 1 b c 0 0 c 0 := by
  induction c with
  | zero => exact emptyC ..
  | succ c ih => exact pure_join ih (pure_one (by simp))

theorem total_arm (ha : 3≤a) (hb : 0<b) (hr : b≤p) (hc : c≤y)
    (hy : a*b*c≤b*y+c*p) : NatRealized a b c 0 0 y p := by
  by_cases hz : c=0
  · subst c;exact emptyC ..
  induction a,ha using Nat.le_induction generalizing p y with
  | base => exact mixed_three hb (by omega) hr hc hy
  | succ a ha ih =>
    rw [Nat.succ_mul,Nat.add_mul] at hy
    by_cases h : 2*c≤y
    · have h₀ : a*b*c≤b*(y-c)+c*p := by rw [Nat.mul_sub];omega
      have G := pure_stack (ih hr (show c≤y-c by omega) h₀) (simple_y b c)
      rwa [Nat.sub_add_cancel hc,Nat.add_zero] at G
    have h₁ : 2*b≤p := by
      by_contra! h₂
      have h₃ := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge h) hb
      have h₄ := Nat.mul_lt_mul_of_pos_left h₂ (show 0<c by omega)
      have h₅ := Nat.mul_le_mul_right (b*c) ha
      rw [show b*(2*c)=2*(b*c) by ring] at h₃
      rw [show c*(2*b)=2*(b*c) by ring] at h₄
      rw [Nat.mul_assoc a b c] at hy
      omega
    have h₂ : a*b*c≤b*y+c*(p-b) := by
      rw [Nat.mul_sub,Nat.mul_comm c b]
      omega
    have G := pure_stack (ih (show b≤p-b by omega) hc h₂) (realized_bc (simple_y c b))
    rwa [Nat.sub_add_cancel hr,Nat.add_zero] at G

theorem total_band {D : ℕ} (ha : 3≤a) (hb : 0<b) (hD : b≤D)
    (hd : D+p=a*b) (hp : b≤p) (hy : D*c≤b*y) :
    NatRealized a b c 0 0 y p := by
  have hc : c≤y := Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right c hD).trans hy) hb
  apply total_arm ha hb hp hc
  rw [←hd,Nat.add_mul,Nat.mul_comm p c]
  omega

#print axioms mixed_three
#print axioms total_arm
#print axioms total_band
end RectangularH3.Wide29.Poles
