import CoreFanCriticalContactBudget489

namespace RectangularH3.FortyEight.SmallWide
open scoped Nat

/-- There is room for the third-axis span even after deleting one mark;
after deleting w selected directions there are still at least H labels
for the native contact span. These are separate numerical facts. -/
theorem critical_complement_room520 {a b c w g H : ℕ}
    (s : Strict a b c) (hc : L a b<c) (h : w+g+H=deficit a b c) :
    c+1≤expected a b c ∧ H≤expected a b c-w ∧ w<expected a b c := by
  let r := expected a b c
  let d := a+b+c-2
  have ha := s.first
  have hab := s.ordered₁
  have hbc := s.ordered₂
  have huv := s.upper
  have hcp : 0<c := by omega
  have hdp : 0<d := by dsimp [d]; omega
  have hprod : (a-1)*(b-1)+(a+b-2)+1=a*b := by
    have h₁ : (a-1)*(b-1)+(b-1)=a*(b-1) := by
      calc
        _ = (a-1)*(b-1)+1*(b-1) := by rw [one_mul]
        _ = _ := by rw [← Nat.add_mul,Nat.sub_add_cancel (show 1≤a by omega)]
    have h₂ : a*(b-1)+a=a*b := by
      calc
        _ = a*((b-1)+1) := by simp [Nat.mul_add]
        _ = _ := by rw [Nat.sub_add_cancel (show 1≤b by omega)]
    omega
  have hd : d<a*b := by
    unfold d
    unfold Upper at huv
    omega
  have hR : a*b*c≤d*r := (ceilDiv_le_iff_le_mul hdp).mp (show r≤r from le_rfl)
  have hCR : c<r := by
    by_contra! hn
    have hl := hR.trans (Nat.mul_le_mul_left d hn)
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hd hcp)) hl
  have he := (critical_contact_budget489 s hc).1
  exact ⟨hCR,by omega,by omega⟩

#print axioms critical_complement_room520
end RectangularH3.FortyEight.SmallWide
