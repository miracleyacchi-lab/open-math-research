import AopRoster12W27
import Character12_23_25W28Grid

namespace RectangularH3.SubmissionWave27
open SubmissionWave21

abbrev twelveAfter23W27 := dropKey twelveRemainder27 23 2

theorem twelve_after_23_iff27 :
    (∀ b d, (b,d) ∈ twelveOld27 → GridSpan 12 b (b+d) (expected 12 b (b+d))) ↔
    (∀ b d, (b,d) ∈ twelveAfter23W27 → GridSpan 12 b (b+d) (expected 12 b (b+d))) :=
  twelve_roster_iff27.trans (seed_list_drop_iff (a:=12) (v:=23) (u:=2) (l:=twelveRemainder27) OrbitFixed28.char_grid_12_23_25)

theorem twelve_after_23_exact27 : twelveAfter23W27 = [(30, 7), (46, 8), (49, 5), (62, 3), (69, 1), (89, 6), (120, 4), (139, 2)] := by decide +kernel

#print axioms twelve_after_23_iff27
#print axioms twelve_after_23_exact27
end RectangularH3.SubmissionWave27
