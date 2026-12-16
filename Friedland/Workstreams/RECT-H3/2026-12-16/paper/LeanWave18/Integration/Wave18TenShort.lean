import Wave18OneShort
import TenEvenSeven

namespace RectangularH3.SubmissionWave18
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17

structure SmallTenRemaining : Prop where
  s39 : ShortSeed39
  s70 : ShortSeed70
  s8 : ShortEightAfterEight
  s9 : SeedList 9 NineFinal.outstanding9
  s10 : SeedList 10 ShortBands.remaining_10_10_17
  s11 : SeedList 11 residual11
  s12 : SeedList 12 residual12

theorem short_ten_exact : SmallShort ↔ SmallTenRemaining := by
  rw [short_one_eight_exact]
  constructor
  · intro h
    exact ⟨h.s39,h.s70,h.s8,h.s9,ShortBands.residual_10_10_17_iff.mp h.s10,h.s11,h.s12⟩
  · intro h
    exact ⟨h.s39,h.s70,h.s8,h.s9,ShortBands.residual_10_10_17_iff.mpr h.s10,h.s11,h.s12⟩

#print axioms short_ten_exact
end RectangularH3.SubmissionWave18
