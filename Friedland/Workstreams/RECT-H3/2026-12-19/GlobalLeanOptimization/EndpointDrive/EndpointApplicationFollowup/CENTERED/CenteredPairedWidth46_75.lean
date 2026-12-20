import CenteredDivisibleCatalogue
import CenteredShapeEnvelope
import CenteredPaired46_75_225Selection

namespace RectangularH3.Centered.FloorRoster
private theorem classify_46_75 :
    ∀ j : Fin 233, ResidueGridAudit.pairedShape 46 75 j.val = true ↔ j.val = 225 ∨ j.val = 224 := by
  decide +kernel

theorem paired_46_75_shape (j : ℕ)
    (h : ResidueGridAudit.pairedShape 46 75 j = true) :
    GridSpan 46 75 j (expected 46 75 j) := by
  have hb : j < 233 := by
    unfold ResidueGridAudit.pairedShape at h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.2.2.2.2.1
    omega
  rcases (classify_46_75 ⟨j,hb⟩).mp h with rfl|rfl
  · exact NewBand46_75_225.exactGrid_46_75_225_band
  · exact Centered.DivisibleCatalogue.grid_of_checkRow (46,75,224) (by decide +kernel)

#print axioms paired_46_75_shape
end RectangularH3.Centered.FloorRoster
