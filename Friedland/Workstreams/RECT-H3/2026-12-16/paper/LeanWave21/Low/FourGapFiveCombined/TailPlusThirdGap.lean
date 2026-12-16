import TailPlusThree
import TailPlusFour
import TailPlusSeeds
import GF2Data4_6_11
import GF2Data4_5_10
import BinaryScope4_7
import BinaryTangent

namespace RectangularH3.OneSided.Many.TailPlus

theorem third_gap_three {b : ℕ} (h₀ : 4≤b) (h : b%5=3) :
    GridSpan 4 b (b+5) (expected 4 b (b+5)) := by
  by_cases hb : 13≤b
  · exact third_gap_three_from_thirteen b hb h
  · have he : b=8 := by omega
    subst b
    exact seed_4_8_13

theorem third_gap_four_ge_nine {b : ℕ} (h₀ : 9≤b) (h : b%5=4) :
    GridSpan 4 b (b+5) (expected 4 b (b+5)) := by
  by_cases hb : 14≤b
  · exact third_gap_four_from_fourteen b hb h
  · have he : b=9 := by omega
    subst b
    exact seed_4_9_14

theorem third_gap_except_one {b : ℕ} (hb : 8≤b) (hd : b%5≠1) :
    GridSpan 4 b (b+5) (expected 4 b (b+5)) := by
  have hr : b%5=0 ∨ b%5=2 ∨ b%5=3 ∨ b%5=4 := by omega
  rcases hr with h | h | h | h
  · apply Many.long_gap b 3 (by omega) (by decide)
    · omega
    · omega
  · exact Offset.third_gap_two b hb h
  · exact third_gap_three (by omega) h
  · exact third_gap_four_ge_nine (by omega) h

theorem seed_4_6_11_restated : GridSpan 4 6 11 (expected 4 6 11) :=
  Binary.binary_grid (by decide) Binary.F4_6_11_verified

theorem third_gap_new_scope {b : ℕ} (hs : Strict 4 b (b+5))
    (h : b%5≠1 ∨ b=6) : GridSpan 4 b (b+5) (expected 4 b (b+5)) := by
  have hb := hs.ordered₁
  by_cases h₁ : 8≤b
  · exact third_gap_except_one h₁ (h.resolve_right (by omega))
  · have he : b=5 ∨ b=6 ∨ b=7 := by
      have hh := hs.upper
      unfold Upper at hh
      omega
    rcases he with rfl | rfl | rfl
    · exact Binary.binary_grid (by decide) Binary.F4_5_10_verified
    · exact seed_4_6_11_restated
    · exact Binary.all_grid_4_7 hs

#print axioms third_gap_new_scope
#print axioms third_gap_three
#print axioms third_gap_four_ge_nine
#print axioms third_gap_except_one
#print axioms seed_4_6_11_restated
end RectangularH3.OneSided.Many.TailPlus
