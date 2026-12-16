import QuotientSound
import QuotGF2Data7_9_41
import Plateau
namespace RectangularH3.QuotientBinary
set_option maxHeartbeats 5000000 in
theorem grid_7_9_top_plateau {c : Nat} (h₁ : 38 ≤ c) (h₂ : c ≤ 41) :
    GridSpan 7 9 c (expected 7 9 c) := by
  have hm : GridSpan 7 9 41 (expected 7 9 41) :=
    quotient_grid (by decide) Q7_9_41_old Q7_9_41_proj
  obtain ⟨x,y,z,hxy⟩ := hm
  have hx : SpanAt 7 9 41 :=
    ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t k => (z t k).val,hxy⟩
  rcases (show c = 38 ∨ c = 39 ∨ c = 40 ∨ c = 41 by omega) with rfl|rfl|rfl|rfl
  · exact grid_on_smaller_critical_plateau (by decide) (by decide) hx
  · exact grid_on_smaller_critical_plateau (by decide) (by decide) hx
  · exact grid_on_smaller_critical_plateau (by decide) (by decide) hx
  · exact ⟨x,y,z,hxy⟩
#print axioms grid_7_9_top_plateau
end RectangularH3.QuotientBinary
