import CenteredDivisibleCatalogue
import CenteredShapeEnvelope
import CenteredPaired133Selection

namespace RectangularH3.Centered.FloorRoster
private theorem classify_35_37 :
    ∀ c : Fin 135, ResidueGridAudit.pairedShape 35 37 c.val = true ↔ c.val = 133 ∨ c.val = 134 := by
  decide +kernel

theorem paired_35_37_shape (c : ℕ)
    (h : ResidueGridAudit.pairedShape 35 37 c = true) :
    GridSpan 35 37 c (expected 35 37 c) := by
  have hb : c < 135 := by
    unfold ResidueGridAudit.pairedShape at h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.2.2.2.2.1
    omega
  rcases (classify_35_37 ⟨c,hb⟩).mp h with rfl|rfl
  · exact NewBand35_37_133.exactGrid_35_37_133_band
  · exact Centered.DivisibleCatalogue.grid_of_checkRow (35,37,134) (by decide +kernel)
#print axioms paired_35_37_shape
end RectangularH3.Centered.FloorRoster
