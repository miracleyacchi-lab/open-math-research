import ShortA12Drop69W29
import Zip12_89_95W29Grid

namespace RectangularH3.SubmissionWave29
open SubmissionWave21 SubmissionWave27 SubmissionWave28

abbrev twelveAfter89W29 := dropKey twelveAfter69W29 89 6

theorem twelve_after_89_iff29 :
    (∀ b d, (b,d) ∈ twelveOld27 → GridSpan 12 b (b+d) (expected 12 b (b+d))) ↔
    (∀ b d, (b,d) ∈ twelveAfter89W29 → GridSpan 12 b (b+d) (expected 12 b (b+d))) :=
  twelve_after_69_iff29.trans (seed_list_drop_iff (a:=12) (v:=89) (u:=6)
    (l:=twelveAfter69W29) OrbitFixed28.Five.Packed.zipped_grid_12_89_95)

theorem twelve_after_89_exact29 :
    twelveAfter89W29 = [(120, 4), (139, 2)] := by decide +kernel

#print axioms twelve_after_89_iff29
#print axioms twelve_after_89_exact29
end RectangularH3.SubmissionWave29
