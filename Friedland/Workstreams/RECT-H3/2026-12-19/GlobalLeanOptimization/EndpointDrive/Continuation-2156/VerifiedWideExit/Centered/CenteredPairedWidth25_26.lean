import CenteredShapeEnvelope
import CenteredPaired25_26_80Selection

namespace RectangularH3.Centered.FloorRoster
private theorem classify_25_26 :
    ∀ j : Fin 93, ResidueGridAudit.pairedShape 25 26 j.val = true ↔ j.val = 80 := by
  decide +kernel

theorem paired_25_26_shape (j : ℕ)
    (h : ResidueGridAudit.pairedShape 25 26 j = true) :
    GridSpan 25 26 j (expected 25 26 j) := by
  have hb : j < 93 := by
    unfold ResidueGridAudit.pairedShape at h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.2.2.2.2.1
    omega
  rcases (classify_25_26 ⟨j,hb⟩).mp h with rfl
  exact NewBand25_26_80.exactGrid_25_26_80_band

#print axioms paired_25_26_shape
end RectangularH3.Centered.FloorRoster
