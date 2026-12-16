import ShortLists25
import OrbitGrid7_70_72
import NineEvenShort25
import TenRemainder25
import ElevenGapEight25
import TwelveEvenSix23

namespace RectangularH3.SubmissionWave26
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17
  SubmissionWave18 SubmissionWave19 SubmissionWave20 SubmissionWave21 SubmissionWave22
  SubmissionWave23 SubmissionWave24 SubmissionWave25 ShortPlateau ShortPencil

theorem ten_bridge26 :
    SeedList 10 ten_final_list21 ↔ SeedList 10 tenRoster25 := by
  have he : ten_final_list21 = TenPrior := by decide +kernel
  rw [he]
  exact ten_roster25

theorem eleven_bridge26 :
    SeedList 11 eleven_final_list23 ↔ SeedList 11 elevenRoster25 := by
  have he : eleven_final_list23 = ElevenPrior := by decide +kernel
  rw [he]
  exact eleven_roster25

theorem twelve_bridge26 :
    SeedList 12 twelve_final_list23 ↔ SeedList 12 after_12_12_3_6 := by
  have he : twelve_final_list23 = TwelvePrior := by decide +kernel
  rw [he]
  exact twelve_sixth_key

abbrev CheckedShort26 :=
  ShortLists25 nineTwo25 tenRoster25 elevenRoster25 after_12_12_3_6

theorem with_checked_short26 {N P Q : Prop}
    (h : H3Exact ↔ (SmallNoSeven39 ∧ N ∧ P ∧ Q)) :
    H3Exact ↔ (CheckedShort26 ∧ N ∧ P ∧ Q) :=
  with_short_lists25 h CyclicMultiBlock24.grid_7_70_72 nineTwo25_iff23
    ten_bridge26 eleven_bridge26 twelve_bridge26

#print axioms with_checked_short26
end RectangularH3.SubmissionWave26
