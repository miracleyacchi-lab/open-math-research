import ShortA10Drop25W27
import Character10_31_38W28Grid

namespace RectangularH3.SubmissionWave28
open SubmissionWave21 SubmissionWave27

abbrev tenAfter31W28 := dropKey tenAfter25W27 31 7

theorem ten_after_31_iff28 :
    (∀ b d, (b,d) ∈ tenOld27 → GridSpan 10 b (b+d) (expected 10 b (b+d))) ↔
    (∀ b d, (b,d) ∈ tenAfter31W28 → GridSpan 10 b (b+d) (expected 10 b (b+d))) :=
  ten_after_25_iff27.trans (seed_list_drop_iff (a:=10) (v:=31) (u:=7)
    (l:=tenAfter25W27) OrbitFixed28.char_grid_10_31_38)

theorem ten_after_31_exact28 :
    tenAfter31W28 = [(71, 2), (92, 5), (133, 3), (154, 1)] := by decide +kernel

#print axioms ten_after_31_iff28
#print axioms ten_after_31_exact28
end RectangularH3.SubmissionWave28
