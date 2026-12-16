import PencilTriResidual21
import ShortKey10_10_1
import ShortSeed10_10_13FinalCached
import Wave21NineSeed

namespace RectangularH3.SubmissionWave21
open SubmissionWave14 SubmissionWave15 SubmissionWave16 SubmissionWave17 SubmissionWave18
  SubmissionWave19 SubmissionWave20 ShortPencil

def nine_final_list21 := dropKey (oddRemaining 9 (Wide.remaining 9 remaining9)) 18 3

theorem nine_final_iff21 :
    SeedList 9 (oddRemaining 9 (Wide.remaining 9 remaining9)) ↔ SeedList 9 nine_final_list21 :=
  seed_list_drop_iff nine18gap3_grid

theorem nine_final_count21 : nine_final_list21.length=9 := by decide +kernel

def ten_final_list21 := dropKey after_10_10_1 10 3

theorem ten_final_iff21 :
    SeedList 10 (oddRemaining 10 (Wide.remaining 10 remaining10)) ↔ SeedList 10 ten_final_list21 := by
  have h : oddRemaining 10 (Wide.remaining 10 remaining10) = Wide.remaining 10 remaining10 :=
    by decide +kernel
  rw [h]
  exact ten_first_key.trans (seed_list_drop_iff QuotientBinary.seed_10_10_13)

theorem ten_final_count21 : ten_final_list21.length=32 := by decide +kernel

structure SmallRefined21 : Prop where
  s39 : ShortSeed39
  s70 : ShortSeed70
  s9 : SeedList 9 nine_final_list21
  s10 : SeedList 10 ten_final_list21
  s11 : SeedList 11 (oddRemaining 11 ShortBands.remaining_11_11_19)
  s12 : SeedList 12 (oddRemaining 12 (Wide.remaining 12 residual12))

theorem small_refined_iff21 : SmallOdd21 ↔ SmallRefined21 := by
  constructor
  · intro h
    exact ⟨h.s39,h.s70,nine_final_iff21.mp h.s9,ten_final_iff21.mp h.s10,h.s11,h.s12⟩
  · intro h
    exact ⟨h.s39,h.s70,nine_final_iff21.mpr h.s9,ten_final_iff21.mpr h.s10,h.s11,h.s12⟩

theorem official_target_iff_refined21 :
    H3Exact ↔ (SmallRefined21 ∧ NarrowTri21 12 ∧ NearTri21 ∧ LongTri21) := by
  have h := with_tri21 official_target_iff_odd21
  rw [small_refined_iff21] at h
  exact h

#print axioms nine_final_count21
#print axioms ten_final_count21
#print axioms official_target_iff_refined21
end RectangularH3.SubmissionWave21
