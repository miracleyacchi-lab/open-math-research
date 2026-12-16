import BinaryScope4_6
import GF2Data4_5_11
import GF2Data4_7_13
import GF2Data4_8_14
import GF3Data4_9_15
import GF3Data4_10_16
import GF3Data4_11_17
import GF3Data4_12_18
import TernaryTangent

namespace RectangularH3.OneSided.Many.TailPlus.Fourth

theorem fourth_gap_small {b : ℕ} (hs : Strict 4 b (b+6)) (hb : b<13) :
    GridSpan 4 b (b+6) (expected 4 b (b+6)) := by
  have hl := hs.ordered₁
  have hu := hs.upper
  unfold Upper at hu
  have hw : b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 := by omega
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Binary.binary_grid (by decide) Binary.F4_5_11_verified
  · exact Binary.all_grid_4_6 hs
  · exact Binary.binary_grid (by decide) Binary.F4_7_13_verified
  · exact Binary.binary_grid (by decide) Binary.F4_8_14_verified
  · exact Ternary.ternary_grid (by decide) Ternary.T4_9_15_verified
  · exact Ternary.ternary_grid (by decide) Ternary.T4_10_16_verified
  · exact Ternary.ternary_grid (by decide) Ternary.T4_11_17_verified
  · exact Ternary.ternary_grid (by decide) Ternary.T4_12_18_verified

#print axioms fourth_gap_small
end RectangularH3.OneSided.Many.TailPlus.Fourth
