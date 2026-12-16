import ShortA10Drop14W27
import SeedThin10_25_29Certification

namespace RectangularH3.SubmissionWave27
open SubmissionWave21

abbrev tenAfter25W27 := dropKey tenAfter14W27 25 4

theorem ten_after_25_iff27 :
    (∀ b d, (b,d) ∈ tenOld27 → GridSpan 10 b (b+d) (expected 10 b (b+d))) ↔
    (∀ b d, (b,d) ∈ tenAfter25W27 → GridSpan 10 b (b+d) (expected 10 b (b+d))) :=
  ten_after_14_iff27.trans (seed_list_drop_iff (a:=10) (v:=25) (u:=4) (l:=tenAfter14W27) QuotientBinary.seed_10_25_29)

theorem ten_after_25_exact27 : tenAfter25W27 = [(31, 7), (71, 2), (92, 5), (133, 3), (154, 1)] := by decide +kernel

#print axioms ten_after_25_iff27
#print axioms ten_after_25_exact27
end RectangularH3.SubmissionWave27
