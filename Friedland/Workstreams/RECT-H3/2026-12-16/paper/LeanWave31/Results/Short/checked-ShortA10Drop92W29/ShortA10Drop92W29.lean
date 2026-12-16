import ShortA10Drop71W28
import Mixed10_92_97W29Grid

namespace RectangularH3.SubmissionWave29
open SubmissionWave21 SubmissionWave27 SubmissionWave28

abbrev tenAfter92W29 := dropKey tenAfter71W28 92 5

theorem ten_after_92_iff29 :
    (∀ b d, (b,d) ∈ tenOld27 → GridSpan 10 b (b+d) (expected 10 b (b+d))) ↔
    (∀ b d, (b,d) ∈ tenAfter92W29 → GridSpan 10 b (b+d) (expected 10 b (b+d))) :=
  ten_after_71_iff28.trans (seed_list_drop_iff (a:=10) (v:=92) (u:=5)
    (l:=tenAfter71W28) OrbitFixed28.Five.Radix29.radix_grid_10_92_97)

theorem ten_after_92_exact29 :
    tenAfter92W29 = [(133, 3), (154, 1)] := by decide +kernel

#print axioms ten_after_92_iff29
#print axioms ten_after_92_exact29
end RectangularH3.SubmissionWave29
