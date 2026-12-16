import NineOddGapThree23
import OrbitGridNinePair24
namespace RectangularH3.SubmissionWave24
open SubmissionWave15 SubmissionWave16 SubmissionWave21 SubmissionWave23 CyclicMultiBlock24

theorem nine_odd_gap_two_all24 :
    ∀ b, 9≤b → b%2=1 → GridSpan 9 b (b+2) (expected 9 b (b+2)) :=
  nine_odd_gap2_iff.mpr grid_9_63_65

theorem nine_odd_gap_three_all24 : NineOddBand 3 :=
  nine_odd_gap3_iff.mpr grid_9_85_88

def nine54 := dropKey (dropKey nine_final_list23b 63 2) 85 3
theorem nine54_count : nine54.length=5 := by decide +kernel

theorem nine54_iff : SeedList 9 nine_final_list23b ↔ SeedList 9 nine54 :=
  (seed_list_drop_iff grid_9_63_65).trans (seed_list_drop_iff grid_9_85_88)

#print axioms nine_odd_gap_two_all24
#print axioms nine_odd_gap_three_all24
#print axioms nine54_iff
end RectangularH3.SubmissionWave24
