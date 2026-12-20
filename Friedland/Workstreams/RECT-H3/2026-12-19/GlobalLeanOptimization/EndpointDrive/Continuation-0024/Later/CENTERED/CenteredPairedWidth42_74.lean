import CenteredShapeEnvelope
import CenteredPaired42_74_196Selection

namespace RectangularH3.Centered.FloorRoster
private theorem classify_42_74 :
    ∀ j : Fin 223, ResidueGridAudit.pairedShape 42 74 j.val = true ↔ j.val = 196 := by
  decide +kernel

theorem paired_42_74_shape (j : ℕ)
    (h : ResidueGridAudit.pairedShape 42 74 j = true) :
    GridSpan 42 74 j (expected 42 74 j) := by
  have hb : j < 223 := by
    unfold ResidueGridAudit.pairedShape at h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.2.2.2.2.1
    omega
  rcases (classify_42_74 ⟨j,hb⟩).mp h with rfl
  exact NewBand42_74_196.exactGrid_42_74_196_band

#print axioms paired_42_74_shape
end RectangularH3.Centered.FloorRoster
