import Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exact ceiling-rank window in THIRD_GAP §3, without rational
rounding assumptions or floating point. -/
namespace RectangularH3.EarlyTransport46
open scoped Nat

theorem third_gap_rank_window100 {a b : ℕ} (ha : 25 ≤ a) (hb : 6*a ≤ b)
    (hne : expected a b (a+b+1) ≠ (a*(2*b+3)) ⌈/⌉ 4) :
    let R := expected a b (a+b+1)
    a*(7*b+9) ≤ 7*(2*R) ∧ 2*(2*R) < a*(2*b+3) := by
  let R := expected a b (a+b+1)
  let D := 2*a+2*b-1
  let N := a*b*(a+b+1)
  have hD : 0 < D := by dsimp [D]; omega
  have hD1 : D+1 = 2*a+2*b := by dsimp [D]; omega
  have hden : a+b+(a+b+1)-2=D := by dsimp [D]; omega
  have hR : R = N ⌈/⌉ D := by simp only [R,expected,hden,N]
  have hN : N ≤ D*R := by
    rw [hR]
    apply (ceilDiv_le_iff_le_mul hD).mp
    rfl
  have hwidth : 9*D ≤ 21*b := by dsimp [D]; omega
  have h1 : a*9*D ≤ a*21*b := by
    have h := Nat.mul_le_mul_left a hwidth
    nlinarith only [h]
  have hn14 : 14*N = 7*a*b*(D+3) := by
    have h : D+3=2*(a+b+1) := by omega
    rw [h]
    dsimp [N]
    ring
  have hl : (a*(7*b+9))*D ≤ (7*(2*R))*D := by
    calc
      _ ≤ 14*N := by nlinarith only [h1,hn14]
      _ ≤ _ := by
        have hm := Nat.mul_le_mul_left 14 hN
        nlinarith only [hm]
  have hu : 4*N ≤ (a*(2*b+3))*D := by
    have h : 2*a+2*b=D+1 := hD1.symm
    have he : 4*N + a*(6*a-3)=(a*(2*b+3))*D := by
      have hh : 3≤6*a := by omega
      have heq := show 6*a-3+3=6*a by omega
      have hmult := congrArg (fun t : ℕ => a*(2*b+3)*t) hD1
      have hmult' := congrArg (fun t : ℕ => a*t) heq
      dsimp [N]
      nlinarith only [hmult,hmult']
    omega
  let W := a*(2*b+3)
  let T := W ⌈/⌉ 4
  have hT : W ≤ 4*T := (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).mp le_rfl
  have hRR : R ≤ T := by
    rw [hR,ceilDiv_le_iff_le_mul hD]
    have he := Nat.mul_le_mul_right D hT
    change 4*N ≤ W*D at hu
    nlinarith only [hu,he]
  have hstrict : R<T := lt_of_le_of_ne hRR hne
  have hh : 4*R < W := by
    by_contra! h
    exact (not_le_of_gt hstrict) ((ceilDiv_le_iff_le_mul (by decide : 0 < 4)).mpr h)
  exact ⟨Nat.le_of_mul_le_mul_right hl hD,by dsimp [W] at hh; omega⟩

/-- Recover the parity-specific rank offsets used in the six-entry demand
table. These are consequences of the scaled ceiling-rank window. -/
theorem third_even_offset100 {a m R : ℕ}
    (low : a*(7*(2*m)+9) ≤ 7*(2*R))
    (high : 2*(2*R)<a*(2*(2*m)+3)) :
    ∃ h : ℕ, R=a*m+h ∧ 9*a≤14*h ∧ 4*h<3*a := by
  have base : a*m ≤ R := by nlinarith only [low]
  let h := R-a*m
  have hh : R=a*m+h := by dsimp [h]; omega
  exact ⟨h,hh,by nlinarith only [low,hh],by nlinarith only [high,hh]⟩

theorem third_odd_offset100 {a m R : ℕ}
    (low : a*(7*(2*m+1)+9) ≤ 7*(2*R))
    (high : 2*(2*R)<a*(2*(2*m+1)+3)) :
    ∃ h : ℕ, R=a*(m+1)+h ∧ a≤7*h ∧ 4*h<a := by
  have base : a*(m+1) ≤ R := by nlinarith only [low]
  let h := R-a*(m+1)
  have hh : R=a*(m+1)+h := by dsimp [h]; omega
  exact ⟨h,hh,by nlinarith only [low,hh],by nlinarith only [high,hh]⟩

#print axioms third_gap_rank_window100
#print axioms third_even_offset100
#print axioms third_odd_offset100
end RectangularH3.EarlyTransport46
