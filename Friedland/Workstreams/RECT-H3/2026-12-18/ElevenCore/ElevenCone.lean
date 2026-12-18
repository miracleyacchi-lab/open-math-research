import Mathlib

namespace RectangularH3

/-- ELEVEN §1: every integral width-height pair in the fourth-height cone
is a nonnegative integral combination of adjacent block types.
This is the arithmetic input only, not the geometric dominance theorem. -/
theorem eleven_adjacent_blocks (B H : ℕ)
    (hl : 3 * B ≤ H) (hu : H ≤ 4 * B) :
    (∃ x y : ℕ, B = x + 3*y ∧ H = 3*x + 10*y) ∨
    (∃ x y : ℕ, B = 3*x + 2*y ∧ H = 10*x + 7*y) ∨
    (∃ x y : ℕ, B = 2*x + 3*y ∧ H = 7*x + 11*y) ∨
    (∃ x y : ℕ, B = 3*x + y ∧ H = 11*x + 4*y) := by
  by_cases h₁ : 3*H ≤ 10*B
  · exact Or.inl ⟨10*B-3*H, H-3*B, by omega, by omega⟩
  · by_cases h₂ : 2*H ≤ 7*B
    · exact Or.inr (Or.inl ⟨7*B-2*H, 3*H-10*B, by omega, by omega⟩)
    · by_cases h₃ : 3*H ≤ 11*B
      · exact Or.inr (Or.inr (Or.inl
          ⟨11*B-3*H, 2*H-7*B, by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr
          ⟨4*B-H, 3*H-11*B, by omega, by omega⟩))

#print axioms eleven_adjacent_blocks

end RectangularH3
