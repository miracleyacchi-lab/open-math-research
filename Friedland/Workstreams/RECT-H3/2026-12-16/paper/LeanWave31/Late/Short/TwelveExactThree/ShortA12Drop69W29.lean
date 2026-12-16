import ShortA12Drop62W28
import Zip12_69_70W29Grid

namespace RectangularH3.SubmissionWave29
open SubmissionWave21 SubmissionWave27 SubmissionWave28

abbrev twelveAfter69W29 := dropKey twelveAfter62W28 69 1

theorem twelve_after_69_iff29 :
    (∀ b d, (b,d) ∈ twelveOld27 → GridSpan 12 b (b+d) (expected 12 b (b+d))) ↔
    (∀ b d, (b,d) ∈ twelveAfter69W29 → GridSpan 12 b (b+d) (expected 12 b (b+d))) :=
  twelve_after_62_iff28.trans (seed_list_drop_iff (a:=12) (v:=69) (u:=1)
    (l:=twelveAfter62W28) OrbitFixed28.Five.Packed.zipped_grid_12_69_70)

theorem twelve_after_69_exact29 :
    twelveAfter69W29 = [(89, 6), (120, 4), (139, 2)] := by decide +kernel

#print axioms twelve_after_69_iff29
#print axioms twelve_after_69_exact29
end RectangularH3.SubmissionWave29
