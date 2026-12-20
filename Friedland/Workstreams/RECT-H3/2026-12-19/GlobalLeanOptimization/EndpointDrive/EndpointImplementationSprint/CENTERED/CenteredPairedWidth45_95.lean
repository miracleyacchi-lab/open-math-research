import CenteredDivisibleCatalogue
import CenteredShapeEnvelope

namespace RectangularH3.Centered.FloorRoster
private theorem classify_45_95 :
    ∀ c : Fin 271, ResidueGridAudit.pairedShape 45 95 c.val = true ↔ c.val = 250 := by
  decide +kernel

theorem paired_45_95_shape (c : ℕ)
    (h : ResidueGridAudit.pairedShape 45 95 c = true) :
    GridSpan 45 95 c (expected 45 95 c) := by
  have hb : c < 271 := by
    unfold ResidueGridAudit.pairedShape at h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.2.2.2.2.1
    omega
  rcases (classify_45_95 ⟨c,hb⟩).mp h with rfl
  · exact Centered.DivisibleCatalogue.grid_of_checkRow (45,95,250) (by decide +kernel)
#print axioms paired_45_95_shape
end RectangularH3.Centered.FloorRoster
