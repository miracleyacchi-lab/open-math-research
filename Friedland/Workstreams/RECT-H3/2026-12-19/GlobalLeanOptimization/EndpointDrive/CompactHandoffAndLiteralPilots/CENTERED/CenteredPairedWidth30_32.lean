import CenteredShapeEnvelope
import CenteredPaired30_32_99Selection

namespace RectangularH3.Centered.FloorRoster
private theorem classify_30_32 :
    ∀ j : Fin 115, ResidueGridAudit.pairedShape 30 32 j.val = true ↔ j.val = 99 := by
  decide +kernel

theorem paired_30_32_shape (j : ℕ)
    (h : ResidueGridAudit.pairedShape 30 32 j = true) :
    GridSpan 30 32 j (expected 30 32 j) := by
  have hb : j < 115 := by
    unfold ResidueGridAudit.pairedShape at h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.2.2.2.2.1
    omega
  rcases (classify_30_32 ⟨j,hb⟩).mp h with rfl
  exact NewBand30_32_99.exactGrid_30_32_99_band

#print axioms paired_30_32_shape
end RectangularH3.Centered.FloorRoster
