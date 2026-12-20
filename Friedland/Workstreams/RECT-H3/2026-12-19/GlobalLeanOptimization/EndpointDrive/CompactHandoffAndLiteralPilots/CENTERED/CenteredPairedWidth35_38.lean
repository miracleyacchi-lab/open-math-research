import CenteredShapeEnvelope
import CenteredPaired35_38_118Selection

namespace RectangularH3.Centered.FloorRoster
private theorem classify_35_38 :
    ∀ j : Fin 137, ResidueGridAudit.pairedShape 35 38 j.val = true ↔ j.val = 118 := by
  decide +kernel

theorem paired_35_38_shape (j : ℕ)
    (h : ResidueGridAudit.pairedShape 35 38 j = true) :
    GridSpan 35 38 j (expected 35 38 j) := by
  have hb : j < 137 := by
    unfold ResidueGridAudit.pairedShape at h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.2.2.2.2.1
    omega
  rcases (classify_35_38 ⟨j,hb⟩).mp h with rfl
  exact NewBand35_38_118.exactGrid_35_38_118_band

#print axioms paired_35_38_shape
end RectangularH3.Centered.FloorRoster
