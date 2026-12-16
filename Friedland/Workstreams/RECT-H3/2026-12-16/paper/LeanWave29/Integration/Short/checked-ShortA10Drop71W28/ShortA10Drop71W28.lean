import ShortA10Drop31W28
import Character10_71_73W28Grid

namespace RectangularH3.SubmissionWave28
open SubmissionWave21 SubmissionWave27

abbrev tenAfter71W28 := dropKey tenAfter31W28 71 2

theorem ten_after_71_iff28 :
    (∀ b d, (b,d) ∈ tenOld27 → GridSpan 10 b (b+d) (expected 10 b (b+d))) ↔
    (∀ b d, (b,d) ∈ tenAfter71W28 → GridSpan 10 b (b+d) (expected 10 b (b+d))) :=
  ten_after_31_iff28.trans (seed_list_drop_iff (a:=10) (v:=71) (u:=2)
    (l:=tenAfter31W28) OrbitFixed28.char_grid_10_71_73)

theorem ten_after_71_exact28 :
    tenAfter71W28 = [(92, 5), (133, 3), (154, 1)] := by decide +kernel

#print axioms ten_after_71_iff28
#print axioms ten_after_71_exact28
end RectangularH3.SubmissionWave28
