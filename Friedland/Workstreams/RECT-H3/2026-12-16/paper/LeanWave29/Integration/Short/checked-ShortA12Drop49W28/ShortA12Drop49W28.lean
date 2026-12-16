import ShortA12Drop46W28
import Five12_49_54W28Grid

namespace RectangularH3.SubmissionWave28
open SubmissionWave21 SubmissionWave27

abbrev twelveAfter49W28 := dropKey twelveAfter46W28 49 5

theorem twelve_after_49_iff28 :
    (∀ b d, (b,d) ∈ twelveOld27 → GridSpan 12 b (b+d) (expected 12 b (b+d))) ↔
    (∀ b d, (b,d) ∈ twelveAfter49W28 → GridSpan 12 b (b+d) (expected 12 b (b+d))) :=
  twelve_after_46_iff28.trans (seed_list_drop_iff (a:=12) (v:=49) (u:=5)
    (l:=twelveAfter46W28) OrbitFixed28.Five.anchored_grid_12_49_54)

theorem twelve_after_49_exact28 :
    twelveAfter49W28 = [(62, 3), (69, 1), (89, 6), (120, 4), (139, 2)] := by decide +kernel

#print axioms twelve_after_49_iff28
#print axioms twelve_after_49_exact28
end RectangularH3.SubmissionWave28
