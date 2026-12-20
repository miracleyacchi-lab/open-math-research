import CenteredDivisibleCatalogue
import CenteredShapeEnvelope
import CenteredPaired47_47_177Selection

namespace RectangularH3.Centered.FloorRoster
private theorem classify_47_47 :
    ∀ j : Fin 179, ResidueGridAudit.pairedShape 47 47 j.val = true ↔ j.val = 177 ∨ j.val = 178 := by
  decide +kernel

theorem paired_47_47_shape (j : ℕ)
    (h : ResidueGridAudit.pairedShape 47 47 j = true) :
    GridSpan 47 47 j (expected 47 47 j) := by
  have hb : j < 179 := by
    unfold ResidueGridAudit.pairedShape at h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.2.2.2.2.1
    omega
  rcases (classify_47_47 ⟨j,hb⟩).mp h with rfl|rfl
  · exact NewBand47_47_177.exactGrid_47_47_177_band
  · exact Centered.DivisibleCatalogue.grid_of_checkRow (47,47,178) (by decide +kernel)

#print axioms paired_47_47_shape
end RectangularH3.Centered.FloorRoster
