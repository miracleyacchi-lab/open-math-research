import CoreFanTerminalAutomatic477
import Target

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact
open scoped Nat
noncomputable section

theorem terminal_critical_rank_ge_axis478 {a b c : ℕ} (s : Strict a b c) :
    a≤expected a b c := by
  let d := a+b+c-2
  have h₁ := s.ordered₁
  have h₂ := s.ordered₂
  have h₃ := s.first
  have h₄ : 2≤c := by omega
  have hpos : 0<d := by dsimp [d]; omega
  have hbudget : d≤b*c := by
    have hlin := Nat.mul_le_mul_left (b-1) h₄
    have hsum : (b-1)*c+c=b*c := by
      calc
        _ = (b-1)*c+1*c := by rw [one_mul]
        _ = b*c := by rw [← Nat.add_mul,Nat.sub_add_cancel (show 1≤b by omega)]
    have hsum₂ : (b-1)*2+2=b*2 := by
      have hh : (b-1+1)*2=b*2 := by rw [Nat.sub_add_cancel (show 1≤b by omega)]
      simpa [Nat.add_mul] using hh
    have hdouble : b*2=b+b := by simp [Nat.mul_succ]
    dsimp [d]
    omega
  have hRaw : a*b*c≤d*expected a b c := (ceilDiv_le_iff_le_mul hpos).mp
    (show expected a b c≤expected a b c from le_rfl)
  have h : a*d≤d*expected a b c :=
    (Nat.mul_le_mul_left a hbudget).trans (by simpa only [← Nat.mul_assoc] using hRaw)
  rw [Nat.mul_comm a d] at h
  exact Nat.le_of_mul_le_mul_left h hpos

#print axioms terminal_critical_rank_ge_axis478
end
end RectangularH3.FortyEight.SmallWide
