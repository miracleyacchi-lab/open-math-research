import Target
import CoreFanTerminalFirstBudget467

namespace RectangularH3.FortyEight.SmallWide
open scoped Nat

/-- The smallest guaranteed terminal index for the actual first-slot
construction. The finite label embedding follows from the same budget. -/
theorem actual_terminal_budget_ceil476 {a b r : ℕ} (hb : 2≤b) (hr : a≤r) :
    let k := (a*b-r) ⌈/⌉ (b-1)
    k≤a ∧ k≤r ∧ a*b≤r+k*(b-1) := by
  dsimp only
  have hpos : 0 < b-1 := by omega
  have hcanon : a*(b-1)+a=a*b := by
    calc
      _ = a*((b-1)+1) := by simp [Nat.mul_add]
      _ = _ := by rw [Nat.sub_add_cancel (show 1≤b by omega)]
  have hka : (a*b-r) ⌈/⌉ (b-1) ≤ a := by
    apply (ceilDiv_le_iff_le_mul hpos).mpr
    rw [Nat.mul_comm (b-1)]
    omega
  have hM := (ceilDiv_le_iff_le_mul hpos).mp
    (show (a*b-r) ⌈/⌉ (b-1) ≤ (a*b-r) ⌈/⌉ (b-1) from le_rfl)
  rw [Nat.mul_comm (b-1)] at hM
  exact ⟨hka,hka.trans hr,by omega⟩

#print axioms actual_terminal_budget_ceil476
end RectangularH3.FortyEight.SmallWide
