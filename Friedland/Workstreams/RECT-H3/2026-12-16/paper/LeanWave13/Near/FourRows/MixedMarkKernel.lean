import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination

namespace RectangularH3.OneSided

/-- The two actual ordinary rows at the mixed 0+1 mark separate the
two normalized residual lines. -/
theorem mixed_two_lines {ε u lamD lamC α β : ℂ}
    (he : ε ≠ 0) (hu : u ≠ 0) (hl : lamD ≠ lamC)
    (h0 : (1+ε*u)*α+β = 0)
    (h1 : (lamD+ε*lamC*u)*α+lamD*β = 0) : α=0 ∧ β=0 := by
  have ha : (ε*u*(lamD-lamC))*α = 0 := by
    linear_combination lamD*h0-h1
  have haz := (mul_eq_zero.mp ha).resolve_left
    (mul_ne_zero (mul_ne_zero he hu) (sub_ne_zero.mpr hl))
  exact ⟨haz,by simpa [haz] using h0⟩

#print axioms mixed_two_lines
end RectangularH3.OneSided
