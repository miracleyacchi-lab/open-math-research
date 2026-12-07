import Mathlib

namespace ResearchVerification.Friedland

/-- Occupancies one and two, with at least one one, can realize any subtotal. -/
theorem componentSplitOneTwo (ones twos demand : ℕ)
    (hones : 1 ≤ ones) (hd : demand ≤ ones + 2*twos) :
    ∃ x y : ℕ, x ≤ ones ∧ y ≤ twos ∧ x + 2*y = demand := by
  by_cases h : demand / 2 ≤ twos
  · exact ⟨demand % 2, demand / 2, by omega, h, by omega⟩
  · exact ⟨demand - 2*twos, twos, by omega, le_rfl, by omega⟩

/-- Polynomial identity for the head-width margin, with t=n-2. -/
theorem componentHeadMargin (d t : ℤ) :
    (t+2)*d^2-(2*d+t+2)*(d-t-1) =
      t*(d^2+d)+t^2+3*t+2 := by
  ring

end ResearchVerification.Friedland

#print axioms ResearchVerification.Friedland.componentSplitOneTwo
#print axioms ResearchVerification.Friedland.componentHeadMargin
