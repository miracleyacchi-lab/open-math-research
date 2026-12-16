import Wave17ShortSeven
import Wave17NineFinal

namespace RectangularH3.SubmissionWave18
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17

structure SmallShortRemaining : Prop where
  s39 : ShortSeed39
  s70 : ShortSeed70
  s8 : ShortEightAfterSeven
  s9 : SeedList 9 NineFinal.outstanding9
  s10 : SeedList 10 residual10
  s11 : SeedList 11 residual11
  s12 : SeedList 12 residual12

theorem short_remaining_exact : SmallShort ↔ SmallShortRemaining := by
  rw [small_iff_eight_seven]
  constructor
  · intro H
    exact ⟨H.s39,H.s70,H.s8,fun b u h => H.s9 b u (List.mem_filter.mp h).1,H.s10,H.s11,H.s12⟩
  · intro h
    exact ⟨h.s39,h.s70,h.s8,NineFinal.nine_seed_fill h.s9,h.s10,h.s11,h.s12⟩

#print axioms short_remaining_exact
end RectangularH3.SubmissionWave18
