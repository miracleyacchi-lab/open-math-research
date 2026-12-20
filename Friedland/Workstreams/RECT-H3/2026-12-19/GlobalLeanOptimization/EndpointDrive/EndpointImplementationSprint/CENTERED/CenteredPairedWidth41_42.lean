import CenteredDivisibleCatalogue
import CenteredShapeEnvelope
import CenteredPaired155Selection

namespace RectangularH3.Centered.FloorRoster
private theorem classify_41_42 :
    ∀ c : Fin 157, ResidueGridAudit.pairedShape 41 42 c.val = true ↔ c.val = 155 ∨ c.val = 156 := by
  decide +kernel

theorem paired_41_42_shape (c : ℕ)
    (h : ResidueGridAudit.pairedShape 41 42 c = true) :
    GridSpan 41 42 c (expected 41 42 c) := by
  have hb : c < 157 := by
    unfold ResidueGridAudit.pairedShape at h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.2.2.2.2.1
    omega
  rcases (classify_41_42 ⟨c,hb⟩).mp h with rfl|rfl
  · exact NewBand41_42_155.exactGrid_41_42_155_band
  · exact Centered.DivisibleCatalogue.grid_of_checkRow (41,42,156) (by decide +kernel)
#print axioms paired_41_42_shape
end RectangularH3.Centered.FloorRoster
