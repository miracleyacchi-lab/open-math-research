import CenteredDivisibleCatalogue
import CenteredShapeEnvelope
import CenteredPaired46_98_267Selection

namespace RectangularH3.Centered.FloorRoster
private theorem classify_46_98 :
    ∀ j : Fin 279, ResidueGridAudit.pairedShape 46 98 j.val = true ↔ j.val = 267 ∨ j.val = 266 := by
  decide +kernel

theorem paired_46_98_shape (j : ℕ)
    (h : ResidueGridAudit.pairedShape 46 98 j = true) :
    GridSpan 46 98 j (expected 46 98 j) := by
  have hb : j < 279 := by
    unfold ResidueGridAudit.pairedShape at h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.2.2.2.2.1
    omega
  rcases (classify_46_98 ⟨j,hb⟩).mp h with rfl|rfl
  · exact NewBand46_98_267.exactGrid_46_98_267_band
  · exact Centered.DivisibleCatalogue.grid_of_checkRow (46,98,266) (by decide +kernel)

#print axioms paired_46_98_shape
end RectangularH3.Centered.FloorRoster
