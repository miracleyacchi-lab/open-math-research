import TenRoster23
import ShortSeed10_11_17FinalCached

namespace RectangularH3.SubmissionWave24
open SubmissionWave21 SubmissionWave23

theorem ten_odd_six_key :
    (∀ b u, (b,u)∈after_10_10_1_3_4 → GridSpan 10 b (b+u) (expected 10 b (b+u))) ↔
    (∀ b u, (b,u)∈after_10_10_1_3_4_and_11_6 → GridSpan 10 b (b+u) (expected 10 b (b+u))) :=
  seed_list_drop_iff QuotientBinary.seed_10_11_17

theorem ten_odd_six_key_count : after_10_10_1_3_4_and_11_6.length=30 := by decide +kernel

#print axioms ten_odd_six_key
#print axioms ten_odd_six_key_count
end RectangularH3.SubmissionWave24
