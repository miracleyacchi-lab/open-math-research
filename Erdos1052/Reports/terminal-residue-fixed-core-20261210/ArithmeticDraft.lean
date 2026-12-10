import Mathlib

/- Report-only candidate. No kernel verification claimed. -/
namespace Erdos1052TerminalCore

def potential (x : ℕ) : ℕ := if x = 4 then 0 else if x = 1 then 1 else 2

theorem neutral_step_potential (x h y : ℕ)
    (hx1 : 1 ≤ x) (hx4 : x ≤ 4) (hh : h = 1 ∨ h = 3)
    (hy1 : 1 ≤ y) (hy3 : y ≤ 3) (he : (2^h*x+4)%5 = y)
    (ht : ¬ (x = 3 ∧ h = 3)) :
    potential x + (if h = 3 then 1 else 0) ≤ potential y := by
  rcases hh with rfl | rfl <;> interval_cases x <;> interval_cases y <;>
    norm_num [potential] at *

theorem first_even_edge (x h : ℕ) (hx : x = 1 ∨ x = 4)
    (hh : h = 0 ∨ h = 2) :
    (2^h*x+4)%5 = 0 ∨ (2^h*x+4)%5 = 3 := by
  rcases hx with rfl | rfl <;> rcases hh with rfl | rfl <;> norm_num

end Erdos1052TerminalCore
