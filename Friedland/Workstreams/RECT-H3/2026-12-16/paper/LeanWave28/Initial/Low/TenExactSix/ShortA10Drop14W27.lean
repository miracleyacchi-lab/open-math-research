import AopRoster10W27
import SeedThin10_14_16Certification

namespace RectangularH3.SubmissionWave27
open SubmissionWave21

abbrev tenAfter14W27 := dropKey tenRemainder27 14 2

theorem ten_after_14_iff27 :
    (∀ b d, (b,d) ∈ tenOld27 → GridSpan 10 b (b+d) (expected 10 b (b+d))) ↔
    (∀ b d, (b,d) ∈ tenAfter14W27 → GridSpan 10 b (b+d) (expected 10 b (b+d))) :=
  ten_roster_iff27.trans (seed_list_drop_iff QuotientBinary.seed_10_14_16)

theorem ten_after_14_exact27 : tenAfter14W27 = [(25, 4), (31, 7), (71, 2), (92, 5), (133, 3), (154, 1)] := by decide +kernel

#print axioms ten_after_14_iff27
#print axioms ten_after_14_exact27
end RectangularH3.SubmissionWave27
