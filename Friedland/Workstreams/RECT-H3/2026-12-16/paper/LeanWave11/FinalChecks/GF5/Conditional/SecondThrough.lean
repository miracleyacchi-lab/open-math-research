import SecondNormalOne
import NodalPlateau

/-! The first three upper-deficit layers; only the two explicit
GF(5) pressure witnesses are parameters in this dispatcher. -/
namespace RectangularH3.Four

variable {a b c : ℕ}

theorem strict_through_second_of_two
    (g25 : GridSpan 4 25 66 (expected 4 25 66))
    (g27 : GridSpan 4 27 72 (expected 4 27 72))
    (h : Strict a b c) (hd : deficit a b c ≤ L a b + 2) :
    GridSpan a b c (expected a b c) := by
  by_cases hL : deficit a b c ≤ L a b
  · exact Boundary.strict_terminal_grid h hL
  by_cases hI : deficit a b c = L a b + 1
  · exact Nodal.penultimate_grid h hI.le
  exact strict_second_of_two g25 g27 h (by omega)

theorem inclusive_through_second_of_two
    (g25 : GridSpan 4 25 66 (expected 4 25 66))
    (g27 : GridSpan 4 27 72 (expected 4 27 72))
    (h : Inclusive a b c) (hd : deficit a b c ≤ L a b + 2) :
    GridSpan a b c (expected a b c) := by
  rcases inclusive_cases h with hs | hc
  · exact strict_through_second_of_two g25 g27 hs hd
  · exact Boundary.boundary_grid h.first h.ordered₁ hc

theorem exact_iff_above_second_of_two
    (g25 : GridSpan 4 25 66 (expected 4 25 66))
    (g27 : GridSpan 4 27 72 (expected 4 27 72)) :
    H3Exact ↔ ∀ a b c, Strict a b c → L a b + 2 < deficit a b c →
      GridSpan a b c (expected a b c) := by
  refine ⟨fun h a b c hs _ => exact_iff_grid.mp h a b c hs, ?_⟩
  intro h
  apply exact_iff_grid.mpr
  intro a b c hs
  by_cases hd : deficit a b c ≤ L a b + 2
  · exact strict_through_second_of_two g25 g27 hs hd
  · exact h a b c hs (by omega)

#print axioms strict_through_second_of_two
#print axioms inclusive_through_second_of_two
#print axioms exact_iff_above_second_of_two

end RectangularH3.Four
