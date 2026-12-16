import ResidualDiagonal
import BinaryThroughSeven
import BinaryScope4_8
import BinaryScope5_8
import BinaryScope6_8

/-! Precise strict H3 residual after excluding the full diagonal and the
new unconditional small-width branches. -/
namespace RectangularH3

def NeedsWaveThree (a b c : Nat) : Prop :=
  NeedsOffDiagonal a b c ∧ 7 < b ∧ (b = 8 → 6 < a)

theorem exact_iff_needsWaveThree : H3Exact ↔
    ∀ a b c, Strict a b c → NeedsWaveThree a b c →
      GridSpan a b c (expected a b c) := by
  constructor
  · exact fun he a b c hs _ => exact_iff_grid.mp he a b c hs
  · intro h
    apply exact_iff_needsOffDiagonal.mpr
    intro a b c hs hp
    by_cases hb : b ≤ 7
    · exact grid_through_seven a b c hs hb
    by_cases hz : b = 8 ∧ a ≤ 6
    · obtain ⟨rfl,hn⟩ := hz
      have ha := hs.first
      rcases (show a = 4 ∨ a = 5 ∨ a = 6 by omega) with rfl|rfl|rfl
      · exact Binary.all_grid_4_8 hs
      · exact Binary.all_grid_5_8 hs
      · exact Binary.all_grid_6_8 hs
    · exact h a b c hs ⟨hp,by omega,fun he=> by
        by_contra! he'
        exact hz ⟨he,he'⟩⟩

#print axioms exact_iff_needsWaveThree
end RectangularH3
