import CoreFanTerminalExpected479

namespace RectangularH3.FortyEight.SmallWide
open scoped Nat

/-- Strictly above the middle axis-sum boundary, the deficit is smaller
than the number of original marks, and the terminal prefix is proper. -/
theorem critical_contact_budget489 {a b c : ℕ} (s : Strict a b c) (hc : L a b<c) :
    deficit a b c < expected a b c ∧
    (deficit a b c ⌈/⌉ (b-1)) < expected a b c := by
  let d := a+b+c-2
  let r := expected a b c
  have ha := s.first
  have hab := s.ordered₁
  have hbc := s.ordered₂
  have hd : d=L a b+c := by unfold d L; omega
  have hdp : 0<d := by rw [hd]; omega
  have hR : a*b*c≤d*r := (ceilDiv_le_iff_le_mul hdp).mp (show r≤r from le_rfl)
  have habp : 0<a*b := Nat.mul_pos (by omega) (by omega)
  have h2 : a*b<2*r := by
    by_contra! h
    have h₁ : (a*b)*(2*c)≤d*(2*r) := by
      calc
        (a*b)*(2*c) = 2*(a*b*c) := by ac_rfl
        _ ≤ 2*(d*r) := Nat.mul_le_mul_left _ hR
        _ = d*(2*r) := by ac_rfl
    have h₂ : (a*b)*(2*c)≤(a*b)*d := by
      exact h₁.trans ((Nat.mul_le_mul_left d h).trans (le_of_eq (Nat.mul_comm d (a*b))))
    have h₃ := Nat.le_of_mul_le_mul_left h₂ habp
    omega
  have han : a<r := by
    have h := Nat.mul_le_mul_left a (show 2≤b by omega)
    rw [show a*2=2*a from Nat.mul_comm _ _] at h
    omega
  have hK := (actual_terminal_budget_ceil476 (a:=a) (b:=b) (r:=r) (by omega) han.le).1
  change a*b-r<r ∧ (a*b-r) ⌈/⌉ (b-1)<r
  exact ⟨by omega,hK.trans_lt han⟩

#print axioms critical_contact_budget489
end RectangularH3.FortyEight.SmallWide
