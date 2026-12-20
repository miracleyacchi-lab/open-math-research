import CenteredShapeEnvelope
import CenteredPaired41_58_166Selection

namespace RectangularH3.Centered.FloorRoster
private theorem classify_41_58 :
    ∀ j : Fin 189, ResidueGridAudit.pairedShape 41 58 j.val = true ↔ j.val = 166 := by
  decide +kernel

theorem paired_41_58_shape (j : ℕ)
    (h : ResidueGridAudit.pairedShape 41 58 j = true) :
    GridSpan 41 58 j (expected 41 58 j) := by
  have hb : j < 189 := by
    unfold ResidueGridAudit.pairedShape at h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.2.2.2.2.1
    omega
  rcases (classify_41_58 ⟨j,hb⟩).mp h with rfl
  exact NewBand41_58_166.exactGrid_41_58_166_band

#print axioms paired_41_58_shape
end RectangularH3.Centered.FloorRoster
