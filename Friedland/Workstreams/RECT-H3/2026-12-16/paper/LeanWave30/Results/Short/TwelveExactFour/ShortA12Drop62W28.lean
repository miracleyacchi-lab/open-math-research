import ShortA12Drop49W28
import Five12_62_65W28Grid

namespace RectangularH3.SubmissionWave28
open SubmissionWave21 SubmissionWave27

abbrev twelveAfter62W28 := dropKey twelveAfter49W28 62 3

theorem twelve_after_62_iff28 :
    (∀ b d, (b,d) ∈ twelveOld27 → GridSpan 12 b (b+d) (expected 12 b (b+d))) ↔
    (∀ b d, (b,d) ∈ twelveAfter62W28 → GridSpan 12 b (b+d) (expected 12 b (b+d))) :=
  twelve_after_49_iff28.trans (seed_list_drop_iff (a:=12) (v:=62) (u:=3)
    (l:=twelveAfter49W28) OrbitFixed28.Five.anchored_grid_12_62_65)

theorem twelve_after_62_exact28 :
    twelveAfter62W28 = [(69, 1), (89, 6), (120, 4), (139, 2)] := by decide +kernel

#print axioms twelve_after_62_iff28
#print axioms twelve_after_62_exact28
end RectangularH3.SubmissionWave28
