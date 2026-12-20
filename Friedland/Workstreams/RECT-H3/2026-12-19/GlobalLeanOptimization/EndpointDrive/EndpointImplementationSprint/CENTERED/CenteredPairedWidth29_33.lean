import CenteredDivisibleCatalogue
import CenteredShapeEnvelope
import CenteredPaired99Selection

namespace RectangularH3.Centered.FloorRoster
private theorem classify_29_33 :
    ∀ c : Fin 115, ResidueGridAudit.pairedShape 29 33 c.val = true ↔ c.val = 98 ∨ c.val = 99 := by
  decide +kernel

theorem paired_29_33_shape (c : ℕ)
    (h : ResidueGridAudit.pairedShape 29 33 c = true) :
    GridSpan 29 33 c (expected 29 33 c) := by
  have hb : c < 115 := by
    unfold ResidueGridAudit.pairedShape at h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.2.2.2.2.1
    omega
  rcases (classify_29_33 ⟨c,hb⟩).mp h with rfl|rfl
  · exact Centered.DivisibleCatalogue.grid_of_checkRow (29,33,98) (by decide +kernel)
  · exact NewBand29_33_99.exactGrid_29_33_99_band
#print axioms paired_29_33_shape
end RectangularH3.Centered.FloorRoster
