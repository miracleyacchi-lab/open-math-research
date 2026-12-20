import CenteredShapeEnvelope
import CenteredPaired41_43_138Selection

namespace RectangularH3.Centered.FloorRoster
private theorem classify_41_43 :
    ∀ j : Fin 159, ResidueGridAudit.pairedShape 41 43 j.val = true ↔ j.val = 138 := by
  decide +kernel

theorem paired_41_43_shape (j : ℕ)
    (h : ResidueGridAudit.pairedShape 41 43 j = true) :
    GridSpan 41 43 j (expected 41 43 j) := by
  have hb : j < 159 := by
    unfold ResidueGridAudit.pairedShape at h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.2.2.2.2.1
    omega
  rcases (classify_41_43 ⟨j,hb⟩).mp h with rfl
  exact NewBand41_43_138.exactGrid_41_43_138_band

#print axioms paired_41_43_shape
end RectangularH3.Centered.FloorRoster
