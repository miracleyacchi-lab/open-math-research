import CenteredShapeEnvelope
import CenteredPaired40_59_164Selection

namespace RectangularH3.Centered.FloorRoster
private theorem classify_40_59 :
    ∀ j : Fin 189, ResidueGridAudit.pairedShape 40 59 j.val = true ↔ j.val = 164 := by
  decide +kernel

theorem paired_40_59_shape (j : ℕ)
    (h : ResidueGridAudit.pairedShape 40 59 j = true) :
    GridSpan 40 59 j (expected 40 59 j) := by
  have hb : j < 189 := by
    unfold ResidueGridAudit.pairedShape at h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.2.2.2.2.1
    omega
  rcases (classify_40_59 ⟨j,hb⟩).mp h with rfl
  exact NewBand40_59_164.exactGrid_40_59_164_band

#print axioms paired_40_59_shape
end RectangularH3.Centered.FloorRoster
