import CenteredPaired157Actual
import CenteredShapeEnvelope
import CenteredPaired158Selection
import CenteredPaired159Selection
import CenteredPaired160Selection
import CenteredPaired161Selection
import CenteredPaired162Selection
import CenteredPaired163Selection
import CenteredPaired164Selection
import CenteredPaired165Selection
import CenteredPaired166Selection
import CenteredPaired167Selection
import CenteredPaired168Selection
import CenteredPaired169Selection
import CenteredPaired170Selection
import CenteredPaired171Selection
import CenteredPaired172Selection
import CenteredPaired190Selection
import CenteredPaired191Selection
import CenteredPaired192Selection

namespace RectangularH3.Centered.FloorRoster
theorem paired_width76_actual (c : ℕ) (h : (157 ≤ c ∧ c ≤ 172) ∨ (190 ≤ c ∧ c ≤ 192)) : GridSpan 25 76 c (expected 25 76 c) := by
  rcases (show c = 157 ∨ c = 158 ∨ c = 159 ∨ c = 160 ∨ c = 161 ∨ c = 162 ∨ c = 163 ∨ c = 164 ∨ c = 165 ∨ c = 166 ∨ c = 167 ∨ c = 168 ∨ c = 169 ∨ c = 170 ∨ c = 171 ∨ c = 172 ∨ c = 190 ∨ c = 191 ∨ c = 192 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact NewBandPilot.exactGrid_25_76_157_band
  · exact NewBand158.exactGrid_25_76_158_band
  · exact NewBand159.exactGrid_25_76_159_band
  · exact NewBand160.exactGrid_25_76_160_band
  · exact NewBand161.exactGrid_25_76_161_band
  · exact NewBand162.exactGrid_25_76_162_band
  · exact NewBand163.exactGrid_25_76_163_band
  · exact NewBand164.exactGrid_25_76_164_band
  · exact NewBand165.exactGrid_25_76_165_band
  · exact NewBand166.exactGrid_25_76_166_band
  · exact NewBand167.exactGrid_25_76_167_band
  · exact NewBand168.exactGrid_25_76_168_band
  · exact NewBand169.exactGrid_25_76_169_band
  · exact NewBand170.exactGrid_25_76_170_band
  · exact NewBand171.exactGrid_25_76_171_band
  · exact NewBand172.exactGrid_25_76_172_band
  · exact NewBand190.exactGrid_25_76_190_band
  · exact NewBand191.exactGrid_25_76_191_band
  · exact NewBand192.exactGrid_25_76_192_band
private theorem paired_width76_bounded_classifier :
    ∀ c : Fin 193, ResidueGridAudit.pairedShape 25 76 c.val = true ↔
      (157 ≤ c.val ∧ c.val ≤ 172) ∨ (190 ≤ c.val ∧ c.val ≤ 192) := by
  decide +kernel

theorem paired_width76_shape (c : ℕ)
    (h : ResidueGridAudit.pairedShape 25 76 c = true) :
    GridSpan 25 76 c (expected 25 76 c) := by
  have hc : c < 193 := by
    unfold ResidueGridAudit.pairedShape at h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.2.2.2.2.1
    omega
  exact paired_width76_actual c ((paired_width76_bounded_classifier ⟨c, hc⟩).mp h)
#print axioms paired_width76_actual
#print axioms paired_width76_shape
end RectangularH3.Centered.FloorRoster
