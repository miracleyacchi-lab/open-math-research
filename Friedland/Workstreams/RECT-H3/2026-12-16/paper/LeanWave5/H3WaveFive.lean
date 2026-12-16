import H3WaveFour
import MixedPencilSelect
import PacketDuoAtlas
import PacketShiftGate
import NineSixRows
import HighestSevenNine
import OddSlack
import EasyShortGrid

/-! The exact global goal after subtracting the newly verified families.
No inhabitant of the universal residual is asserted. -/
namespace RectangularH3

def CoveredLowerDivisibleFive (a b c : ℕ) : Prop :=
  13 ≤ a ∧ a ≤ 24 ∧ b ≤ 64 ∧ L a b + 5 ≤ c ∧ c+6 ≤ 2*L a b ∧ a ∣ expected a b c

def CoveredOddSlackFive (a b c : ℕ) : Prop :=
  let m := (a+b)/2
  5 ≤ a ∧ deficit a b c = L a b+2 ∧ a+b = 2*m+1 ∧
    c ≤ (expected a b c-c)*(m-1)

def CoveredFiniteFive (a b c : ℕ) : Prop := (a≤6 ∧ b=9) ∨ (a=7 ∧ b=9 ∧ 38≤c ∧ c≤41)

def NeedsWaveFive (a b c : ℕ) : Prop :=
  NeedsWaveFourFinal a b c ∧ ¬ CoveredLowerDivisibleFive a b c ∧
  ¬ Packing.MixedPencilCheck a b c ∧ ¬ CoveredFiniteFive a b c ∧
  ¬ CoveredOddSlackFive a b c ∧ ¬ ShortPlateau.EasyShortEight a b c ∧
  ¬ (∃ code, Packet.Shift.check a b c code = true)

theorem exact_iff_needsWaveFive : H3Exact ↔
    ∀ a b c, Strict a b c → NeedsWaveFive a b c →
      GridSpan a b c (expected a b c) := by
  constructor
  · exact fun he a b c hs _ => exact_iff_grid.mp he a b c hs
  · intro h
    apply exact_iff_needsWaveFourFinal.mpr
    intro a b c hs hr
    by_cases hl : CoveredLowerDivisibleFive a b c
    · obtain ⟨ha,ha',hb,hll,hu,hd⟩ := hl
      exact Packet.lower_divisible_complete hs ha ha' hb hll hu hd
    by_cases hp : Packing.MixedPencilCheck a b c
    · exact Packing.grid_of_mixed_pencil_check hs hp
    by_cases hz : CoveredFiniteFive a b c
    · rcases hz with ⟨ha,rfl⟩ | ⟨rfl,rfl,hl,hh⟩
      · exact grid_through_nine_six_rows a 9 c hs le_rfl (fun _ => ha)
      · exact QuotientBinary.grid_7_9_top_plateau hl hh
    by_cases ho : CoveredOddSlackFive a b c
    · obtain ⟨ha,he,hab,hc⟩ := ho
      exact Four.odd_slack_grid hs ha he hab hc
    by_cases hshort : ShortPlateau.EasyShortEight a b c
    · exact ShortPlateau.grid_of_easy_short_eight hs hshort
    classical
    by_cases hshift : ∃ code, Packet.Shift.check a b c code = true
    · obtain ⟨code,hw⟩ := hshift
      exact Packet.Shift.gate hs.first (Nat.zero_lt_of_lt hs.ordered₂) hw
    · exact h a b c hs ⟨hr,hl,hp,hz,ho,hshort,hshift⟩

#print axioms exact_iff_needsWaveFive
end RectangularH3
