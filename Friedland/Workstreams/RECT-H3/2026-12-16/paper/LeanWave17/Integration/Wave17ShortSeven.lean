import Wave17ShortEight
import Wave16EightAfterSeven

namespace RectangularH3.SubmissionWave17
open SubmissionWave14 SubmissionWave15 SubmissionWave16

structure SmallEightSeven : Prop where
  s39 : ShortSeed39
  s70 : ShortSeed70
  s8 : ShortEightAfterSeven
  s9 : SeedList 9 (residual9.drop 4)
  s10 : SeedList 10 residual10
  s11 : SeedList 11 residual11
  s12 : SeedList 12 residual12

theorem small_iff_eight_seven : SmallShort ↔ SmallEightSeven := by
  rw [small_iff_eight_six]
  constructor
  · intro h
    exact ⟨h.s39,h.s70,fun b u hm => h.s8 b u (List.mem_cons_of_mem _ hm),
      h.s9,h.s10,h.s11,h.s12⟩
  · intro h
    exact ⟨h.s39,h.s70,discharge_8_29_31 h.s8,h.s9,h.s10,h.s11,h.s12⟩

#print axioms small_iff_eight_seven
end RectangularH3.SubmissionWave17
