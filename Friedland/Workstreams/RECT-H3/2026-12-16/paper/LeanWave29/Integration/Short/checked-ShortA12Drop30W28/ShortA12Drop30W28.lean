import ShortA12Drop23W27
import Five12_30_37W28Grid

namespace RectangularH3.SubmissionWave28
open SubmissionWave21 SubmissionWave27

abbrev twelveAfter30W28 := dropKey twelveAfter23W27 30 7

theorem twelve_after_30_iff28 :
    (∀ b d, (b,d) ∈ twelveOld27 → GridSpan 12 b (b+d) (expected 12 b (b+d))) ↔
    (∀ b d, (b,d) ∈ twelveAfter30W28 → GridSpan 12 b (b+d) (expected 12 b (b+d))) :=
  twelve_after_23_iff27.trans (seed_list_drop_iff (a:=12) (v:=30) (u:=7)
    (l:=twelveAfter23W27) OrbitFixed28.Five.anchored_grid_12_30_37)

theorem twelve_after_30_exact28 :
    twelveAfter30W28 = [(46, 8), (49, 5), (62, 3), (69, 1), (89, 6), (120, 4), (139, 2)] := by decide +kernel

#print axioms twelve_after_30_iff28
#print axioms twelve_after_30_exact28
end RectangularH3.SubmissionWave28
