import Wave22CombinedResidual
import NineOddGapTwo23
import ShortKey11_11_1
import ShortKey12_12_3

namespace RectangularH3.SubmissionWave23
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17
  SubmissionWave18 SubmissionWave19 SubmissionWave20 SubmissionWave21 SubmissionWave22
  ShortPlateau ShortPencil

def eleven_final_list23 := dropKey (oddRemaining 11 ShortBands.remaining_11_11_19) 11 1

def twelve_final_list23 := dropKey (oddRemaining 12 (Wide.remaining 12 residual12)) 12 3

theorem eleven_final_iff23 :
    SeedList 11 (oddRemaining 11 ShortBands.remaining_11_11_19) ↔ SeedList 11 eleven_final_list23 :=
  seed_list_drop_iff QuotientBinary.seed_11_11_12

theorem twelve_final_iff23 :
    SeedList 12 (oddRemaining 12 (Wide.remaining 12 residual12)) ↔ SeedList 12 twelve_final_list23 :=
  seed_list_drop_iff QuotientBinary.seed_12_12_15

theorem eleven_final_count23 : eleven_final_list23.length=57 := by decide +kernel

theorem twelve_final_count23 : twelve_final_list23.length=69 := by decide +kernel

structure SmallRefined23 : Prop where
  s39 : ShortSeed39
  s70 : ShortSeed70
  s9 : SeedList 9 nine_final_list23
  s10 : SeedList 10 ten_final_list21
  s11 : SeedList 11 eleven_final_list23
  s12 : SeedList 12 twelve_final_list23

theorem small_refined_iff23 : SmallRefined21 ↔ SmallRefined23 := by
  constructor
  · intro h
    exact ⟨h.s39,h.s70,nine_final_iff23.mp h.s9,h.s10,eleven_final_iff23.mp h.s11,
      twelve_final_iff23.mp h.s12⟩
  · intro h
    exact ⟨h.s39,h.s70,nine_final_iff23.mpr h.s9,h.s10,eleven_final_iff23.mpr h.s11,
      twelve_final_iff23.mpr h.s12⟩

theorem with_small_exact23 {N P Q : Prop}
    (h : H3Exact ↔ (SmallRefined21 ∧ N ∧ P ∧ Q)) :
    H3Exact ↔ (SmallRefined23 ∧ N ∧ P ∧ Q) := by
  rw [h,small_refined_iff23]

theorem official_target_iff_small23 :
    H3Exact ↔ (SmallRefined23 ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22) :=
  with_small_exact23 official_target_iff_combined22

#print axioms eleven_final_count23
#print axioms twelve_final_count23
#print axioms official_target_iff_small23
end RectangularH3.SubmissionWave23
