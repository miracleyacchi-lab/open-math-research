import ResidualEvenFour
import BinaryThroughEight
import PacketLowerBridge

/-! Written as an equivalence, with the unproved residual explicit. -/
namespace RectangularH3

def CoveredLowerAtlas (a b c : ℕ) : Prop :=
  13≤a ∧ a≤24 ∧ b≤64 ∧ L a b+5≤c ∧ c+6≤2*L a b ∧
    a ∣ expected a b c ∧ Packet.Atlas.hard a b c = false

theorem grid_coveredLowerAtlas {a b c : ℕ} (hs : Strict a b c)
    (h : CoveredLowerAtlas a b c) : GridSpan a b c (expected a b c) := by
  obtain ⟨ha,ha',hb,hl,hu,hd,hh⟩ := h
  exact Packet.lower_divisible_except hs ha ha' hb hl hu hd hh

def NeedsWaveFourFinal (a b c : ℕ) : Prop :=
  NeedsWaveFourEven a b c ∧ 8<b ∧ ¬ CoveredLowerAtlas a b c

theorem exact_iff_needsWaveFourFinal : H3Exact ↔
    ∀ a b c, Strict a b c → NeedsWaveFourFinal a b c →
      GridSpan a b c (expected a b c) := by
  constructor
  · exact fun he a b c hs _ => exact_iff_grid.mp he a b c hs
  · intro h
    apply exact_iff_needsWaveFourEven.mpr
    intro a b c hs hr
    by_cases hb : b≤8
    · exact grid_through_eight a b c hs hb
    by_cases ha : CoveredLowerAtlas a b c
    · exact grid_coveredLowerAtlas hs ha
    · exact h a b c hs ⟨hr,by omega,ha⟩

#print axioms exact_iff_needsWaveFourFinal
end RectangularH3
