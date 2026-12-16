import Wave19Small
import WidthFrom11_11_19

namespace RectangularH3.SubmissionWave20
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17 SubmissionWave18 SubmissionWave19

structure SmallRemaining20 : Prop where
  s39 : ShortSeed39
  s70 : ShortSeed70
  s8 : ShortEightAfterEight
  s9 : SeedList 9 remaining9
  s10 : SeedList 10 remaining10
  s11 : SeedList 11 ShortBands.remaining_11_11_19
  s12 : SeedList 12 residual12

theorem small_exact_twenty : SmallShort ↔ SmallRemaining20 := by
  rw [small_exact]
  constructor
  · intro h
    exact ⟨h.s39,h.s70,h.s8,h.s9,h.s10,ShortBands.residual_11_11_19_iff.mp h.s11,h.s12⟩
  · intro h
    exact ⟨h.s39,h.s70,h.s8,h.s9,h.s10,ShortBands.residual_11_11_19_iff.mpr h.s11,h.s12⟩

theorem remaining11_count : ShortBands.remaining_11_11_19.length=58 := by decide +kernel

#print axioms small_exact_twenty
#print axioms remaining11_count
end RectangularH3.SubmissionWave20
