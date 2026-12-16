import Wave18Short
import Wave16EightAfterEight

namespace RectangularH3.SubmissionWave18
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17

structure SmallOneEight : Prop where
  s39 : ShortSeed39
  s70 : ShortSeed70
  s8 : ShortEightAfterEight
  s9 : SeedList 9 NineFinal.outstanding9
  s10 : SeedList 10 residual10
  s11 : SeedList 11 residual11
  s12 : SeedList 12 residual12

theorem short_one_eight_exact : SmallShort ↔ SmallOneEight := by
  rw [short_remaining_exact]
  constructor
  · intro H
    exact ⟨H.s39,H.s70,fun b u h => H.s8 b u (List.mem_cons_of_mem _ h),H.s9,H.s10,H.s11,H.s12⟩
  · intro H
    exact ⟨H.s39,H.s70,discharge_8_32_33 H.s8,H.s9,H.s10,H.s11,H.s12⟩

#print axioms short_one_eight_exact
end RectangularH3.SubmissionWave18
