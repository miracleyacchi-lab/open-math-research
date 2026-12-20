import CenteredDivisibleCatalogue
import CenteredShapeEnvelope
import CenteredPaired43_75_205Selection

namespace RectangularH3.Centered.FloorRoster
private theorem classify_43_75 :
    ∀ j : Fin 227, ResidueGridAudit.pairedShape 43 75 j.val = true ↔ j.val = 205 ∨ j.val = 206 := by
  decide +kernel

theorem paired_43_75_shape (j : ℕ)
    (h : ResidueGridAudit.pairedShape 43 75 j = true) :
    GridSpan 43 75 j (expected 43 75 j) := by
  have hb : j < 227 := by
    unfold ResidueGridAudit.pairedShape at h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.2.2.2.2.1
    omega
  rcases (classify_43_75 ⟨j,hb⟩).mp h with rfl|rfl
  · exact NewBand43_75_205.exactGrid_43_75_205_band
  · exact Centered.DivisibleCatalogue.grid_of_checkRow (43,75,206) (by decide +kernel)

#print axioms paired_43_75_shape
end RectangularH3.Centered.FloorRoster
