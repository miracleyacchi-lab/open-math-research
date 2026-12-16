import ReducedSound
import RedGF2Data9_9_56
import Plateau
import NodalPlateau
namespace RectangularH3.Binary

set_option maxHeartbeats 8000000 in
theorem exact_9_9_56 : GridSpan 9 9 56 (expected 9 9 56) :=
  QuotientBinary.reduced_grid (D := QuotientBinary.Q9_9_56_red)
    (a := 9) (b := 9) (c := 56) (e := 18) (r := 63) (by decide)
    QuotientBinary.Q9_9_56_old QuotientBinary.Q9_9_56_parts QuotientBinary.Q9_9_56_proj

set_option maxHeartbeats 8000000 in
theorem grid_9_9_from53 {c : Nat} (h : Strict 9 9 c) (hl : 53 ≤ c) :
    GridSpan 9 9 c (expected 9 9 c) := by
  have hu : c < 64 := h.upper
  by_cases hc : 56 < c
  · apply Nodal.penultimate_grid h
    rcases (show c=57 ∨ c=58 ∨ c=59 ∨ c=60 ∨ c=61 ∨ c=62 ∨ c=63 by omega) with
        rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · obtain ⟨x,y,z,hw⟩ := exact_9_9_56
    have hs : SpanAt 9 9 56 :=
      ⟨fun t i => (x t i).val, fun t j => (y t j).val, fun t k => (z t k).val, hw⟩
    rcases (show c=53 ∨ c=54 ∨ c=55 ∨ c=56 by omega) with rfl|rfl|rfl|rfl
    · exact grid_on_smaller_critical_plateau (by decide) (by decide) hs
    · exact grid_on_smaller_critical_plateau (by decide) (by decide) hs
    · exact grid_on_smaller_critical_plateau (by decide) (by decide) hs
    · exact exact_9_9_56

#print axioms grid_9_9_from53
end RectangularH3.Binary
