import Wave23SmallExact
import Seven39Orbit

namespace RectangularH3.SubmissionWave24
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17
  SubmissionWave18 SubmissionWave19 SubmissionWave20 SubmissionWave21 SubmissionWave22
  SubmissionWave23 ShortPlateau ShortPencil

theorem checked_short39 : ShortSeed39 :=
  Seven39Orbit.seven_39_40_orbit

structure SmallNoSeven39 : Prop where
  s70 : ShortSeed70
  s9 : SeedList 9 nine_final_list23
  s10 : SeedList 10 ten_final_list21
  s11 : SeedList 11 eleven_final_list23
  s12 : SeedList 12 twelve_final_list23

theorem small_no_seven39_iff : SmallRefined23 ↔ SmallNoSeven39 := by
  constructor
  · intro h
    exact ⟨h.s70,h.s9,h.s10,h.s11,h.s12⟩
  · intro h
    exact ⟨checked_short39,h.s70,h.s9,h.s10,h.s11,h.s12⟩

theorem with_no_seven39 {N P Q : Prop}
    (h : H3Exact ↔ (SmallRefined23 ∧ N ∧ P ∧ Q)) :
    H3Exact ↔ (SmallNoSeven39 ∧ N ∧ P ∧ Q) := by
  rw [h,small_no_seven39_iff]

theorem official_target_iff_no_seven39 :
    H3Exact ↔ (SmallNoSeven39 ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22) :=
  with_no_seven39 official_target_iff_small23

#print axioms official_target_iff_no_seven39
end RectangularH3.SubmissionWave24
