import CenteredDivisibleCatalogue
import CenteredShapeEnvelope
import CenteredPaired46_74_222Selection

namespace RectangularH3.Centered.FloorRoster
private theorem classify_46_74 :
    ∀ j : Fin 231, ResidueGridAudit.pairedShape 46 74 j.val = true ↔ j.val = 222 ∨ j.val = 221 := by
  decide +kernel

theorem paired_46_74_shape (j : ℕ)
    (h : ResidueGridAudit.pairedShape 46 74 j = true) :
    GridSpan 46 74 j (expected 46 74 j) := by
  have hb : j < 231 := by
    unfold ResidueGridAudit.pairedShape at h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.2.2.2.2.1
    omega
  rcases (classify_46_74 ⟨j,hb⟩).mp h with rfl|rfl
  · exact NewBand46_74_222.exactGrid_46_74_222_band
  · exact Centered.DivisibleCatalogue.grid_of_checkRow (46,74,221) (by decide +kernel)

#print axioms paired_46_74_shape
end RectangularH3.Centered.FloorRoster
