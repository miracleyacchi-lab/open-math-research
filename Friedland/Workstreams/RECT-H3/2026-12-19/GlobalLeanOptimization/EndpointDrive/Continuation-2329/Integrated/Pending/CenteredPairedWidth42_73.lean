import CenteredShapeEnvelope
import CenteredPaired42_73_193Selection

namespace RectangularH3.Centered.FloorRoster
private theorem classify_42_73 :
    ∀ j : Fin 221, ResidueGridAudit.pairedShape 42 73 j.val = true ↔ j.val = 193 := by
  decide +kernel

theorem paired_42_73_shape (j : ℕ)
    (h : ResidueGridAudit.pairedShape 42 73 j = true) :
    GridSpan 42 73 j (expected 42 73 j) := by
  have hb : j < 221 := by
    unfold ResidueGridAudit.pairedShape at h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.2.2.2.2.1
    omega
  rcases (classify_42_73 ⟨j,hb⟩).mp h with rfl
  exact NewBand42_73_193.exactGrid_42_73_193_band

#print axioms paired_42_73_shape
end RectangularH3.Centered.FloorRoster
