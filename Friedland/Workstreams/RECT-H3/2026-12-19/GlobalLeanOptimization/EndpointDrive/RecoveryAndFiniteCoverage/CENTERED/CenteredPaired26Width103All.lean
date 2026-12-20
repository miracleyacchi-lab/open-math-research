import CenteredPaired26Width103Tail
import CenteredShapeEnvelope
import CenteredPaired26_103_191Selection
import CenteredPaired193Selection
import CenteredPaired194Selection
import CenteredPaired195Selection
import CenteredPaired196Selection
import CenteredPaired197Selection
import CenteredPaired198Selection
import CenteredPaired199Selection
import CenteredPaired228Selection
import CenteredPaired229Selection
import CenteredPaired230Selection
import CenteredPaired231Selection
import CenteredPaired232Selection
import CenteredPaired233Selection
import CenteredPaired234Selection
import CenteredPaired235Selection
import CenteredPaired237Selection
import CenteredPaired238Selection
import CenteredPaired239Selection
import CenteredPaired240Selection
import CenteredPaired241Selection
import CenteredPaired242Selection
import CenteredPaired243Selection
import CenteredPaired244Selection
import CenteredPaired245Selection
import CenteredPaired246Selection
import CenteredPaired247Selection
import CenteredPaired248Selection

namespace RectangularH3.Centered.FloorRoster

private theorem paired_width103_bounded_classifier :
    ∀ c : Fin 249, ResidueGridAudit.pairedShape 26 103 c.val = true ↔
      (191 ≤ c.val ∧ c.val ≤ 207) ∨ (228 ≤ c.val ∧ c.val ≤ 248) := by
  decide +kernel

theorem paired_26_width103_shape (c : ℕ)
    (h : ResidueGridAudit.pairedShape 26 103 c = true) :
    GridSpan 26 103 c (expected 26 103 c) := by
  have hb : c < 249 := by
    unfold ResidueGridAudit.pairedShape at h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.2.2.2.2.1
    omega
  have hc : (191 ≤ c ∧ c ≤ 207) ∨ (228 ≤ c ∧ c ≤ 248) := (paired_width103_bounded_classifier ⟨c,hb⟩).mp h
  by_cases hh : 200 ≤ c ∧ c ≤ 207
  · exact paired_26_width103_200_207 c hh.1 hh.2
  · rcases (show c = 191 ∨ c = 192 ∨ c = 193 ∨ c = 194 ∨ c = 195 ∨ c = 196 ∨ c = 197 ∨ c = 198 ∨ c = 199 ∨ c = 228 ∨ c = 229 ∨ c = 230 ∨ c = 231 ∨ c = 232 ∨ c = 233 ∨ c = 234 ∨ c = 235 ∨ c = 236 ∨ c = 237 ∨ c = 238 ∨ c = 239 ∨ c = 240 ∨ c = 241 ∨ c = 242 ∨ c = 243 ∨ c = 244 ∨ c = 245 ∨ c = 246 ∨ c = 247 ∨ c = 248 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact NewBand26_103_191.exactGrid_26_103_191_band
    · exact Centered.DivisibleCatalogue.grid_of_checkRow (26,103,192) (by decide +kernel)
    · exact NewBand26_103_193.exactGrid_26_103_193_band
    · exact NewBand26_103_194.exactGrid_26_103_194_band
    · exact NewBand26_103_195.exactGrid_26_103_195_band
    · exact NewBand26_103_196.exactGrid_26_103_196_band
    · exact NewBand26_103_197.exactGrid_26_103_197_band
    · exact NewBand26_103_198.exactGrid_26_103_198_band
    · exact NewBand26_103_199.exactGrid_26_103_199_band
    · exact NewBand26_103_228.exactGrid_26_103_228_band
    · exact NewBand26_103_229.exactGrid_26_103_229_band
    · exact NewBand26_103_230.exactGrid_26_103_230_band
    · exact NewBand26_103_231.exactGrid_26_103_231_band
    · exact NewBand26_103_232.exactGrid_26_103_232_band
    · exact NewBand26_103_233.exactGrid_26_103_233_band
    · exact NewBand26_103_234.exactGrid_26_103_234_band
    · exact NewBand26_103_235.exactGrid_26_103_235_band
    · exact Centered.DivisibleCatalogue.grid_of_checkRow (26,103,236) (by decide +kernel)
    · exact NewBand26_103_237.exactGrid_26_103_237_band
    · exact NewBand26_103_238.exactGrid_26_103_238_band
    · exact NewBand26_103_239.exactGrid_26_103_239_band
    · exact NewBand26_103_240.exactGrid_26_103_240_band
    · exact NewBand26_103_241.exactGrid_26_103_241_band
    · exact NewBand26_103_242.exactGrid_26_103_242_band
    · exact NewBand26_103_243.exactGrid_26_103_243_band
    · exact NewBand26_103_244.exactGrid_26_103_244_band
    · exact NewBand26_103_245.exactGrid_26_103_245_band
    · exact NewBand26_103_246.exactGrid_26_103_246_band
    · exact NewBand26_103_247.exactGrid_26_103_247_band
    · exact NewBand26_103_248.exactGrid_26_103_248_band
#print axioms paired_26_width103_shape
end RectangularH3.Centered.FloorRoster
