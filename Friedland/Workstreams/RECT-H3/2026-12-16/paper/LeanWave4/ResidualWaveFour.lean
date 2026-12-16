import ResidualPencils
import PencilGate
import PacketDivisible
import LayeredGate
import BinaryEightSevenRows
import ShallowEight
import LargeEightPlateau

/-!
# Exact residual, with verified geometrical gates subtracted

The remaining statement is not asserted here. This is a formal, reusable
checkpoint after the additional range theorems, not a boolean progress test.
-/
namespace RectangularH3

def CoveredSmallFour (a b c : ℕ) : Prop :=
  (a≤7 ∧ b≤8) ∨ (a=8 ∧ b=8 ∧ (c≤19 ∨ (39≤c ∧ c≤42)))

theorem grid_coveredSmallFour {a b c : ℕ} (hs : Strict a b c)
    (h : CoveredSmallFour a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with ⟨ha,hb⟩ | ⟨rfl,rfl,hc⟩
  · exact grid_through_eight_seven_rows a b c hs ha hb
  · exact hc.elim (Binary.shallow_eight_grid hs) (fun hh => Binary.large_eight_grid hh.1 hh.2)

def CoveredDivisibleLower (a b c : ℕ) : Prop :=
  L a b≤c ∧ c+6≤2*L a b ∧
    ((b ∣ expected a b c) ∨ ((a ∣ expected a b c) ∧ 2*b+2≤a+c))

theorem grid_coveredDivisibleLower {a b c : ℕ} (hs : Strict a b c)
    (h : CoveredDivisibleLower a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨hl,hu,hd | ⟨hd,hq⟩⟩ := h
  · exact Packet.transposed_lower hs hd hl hu
  · exact Packet.divisible_lower hs hd hl hq hu

def NeedsWaveFour (a b c : ℕ) : Prop :=
  NeedsAfterPencils a b c ∧ ¬ CoveredSmallFour a b c ∧
    ¬ Packing.HasPencilCover a b c ∧ ¬ CoveredDivisibleLower a b c ∧
    ¬ Packet.HasPrimary a b c (expected a b c) ∧ ¬ Packet.HasLayerCover a b c

theorem exact_iff_needsWaveFour : H3Exact ↔
    ∀ a b c, Strict a b c → NeedsWaveFour a b c →
      GridSpan a b c (expected a b c) := by
  constructor
  · exact fun he a b c hs _ => exact_iff_grid.mp he a b c hs
  · intro h
    apply exact_iff_needsAfterPencils.mpr
    intro a b c hs hp
    classical
    by_cases h₀ : CoveredSmallFour a b c
    · exact grid_coveredSmallFour hs h₀
    by_cases h₁ : Packing.HasPencilCover a b c
    · exact Packing.grid_of_pencil_cover hs h₁
    by_cases h₂ : CoveredDivisibleLower a b c
    · exact grid_coveredDivisibleLower hs h₂
    by_cases h₃ : Packet.HasPrimary a b c (expected a b c)
    · exact Packet.grid_of_primary hs h₃
    by_cases h₄ : Packet.HasLayerCover a b c
    · exact Packet.grid_of_layer_cover hs h₄
    exact h a b c hs ⟨hp,h₀,h₁,h₂,h₃,h₄⟩

#print axioms exact_iff_needsWaveFour
end RectangularH3
