import Wave16ShortBands
import Wave16EightAfterSix

namespace RectangularH3.SubmissionWave17
open SubmissionWave14 SubmissionWave15 SubmissionWave16

structure SmallEightSix : Prop where
  s39 : ShortSeed39
  s70 : ShortSeed70
  s8 : ShortEightAfterSix
  s9 : SeedList 9 (residual9.drop 4)
  s10 : SeedList 10 residual10
  s11 : SeedList 11 residual11
  s12 : SeedList 12 residual12

theorem small_iff_eight_six : SmallShort ↔ SmallEightSix := by
  constructor
  · intro h
    exact ⟨h.s39,h.s70,fun b u hm => h.s8 b u (List.mem_cons_of_mem _ hm),
      h.s9,h.s10,h.s11,h.s12⟩
  · intro h
    exact ⟨h.s39,h.s70,discharge_8_28_30 h.s8,h.s9,h.s10,h.s11,h.s12⟩

#print axioms small_iff_eight_six
end RectangularH3.SubmissionWave17
