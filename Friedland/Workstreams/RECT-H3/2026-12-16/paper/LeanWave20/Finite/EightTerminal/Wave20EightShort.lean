import Wave16EightAfterEight
import SeedThin8_33_34Final

namespace RectangularH3.SubmissionWave16
open SubmissionWave15

theorem discharge_8_33_34 : ShortEightAfterEight := by
  intro b u hm
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
  exact QuotientBinary.seed_8_33_34

theorem short_eight {b c : ℕ} (h : Strict 8 b c) (hc : c≤L 8 b) :
    GridSpan 8 b c (expected 8 b c) :=
  short8_from_one discharge_8_33_34 h hc

theorem short_eight_span {b c : ℕ} (h : Strict 8 b c) (hc : c≤L 8 b) :
    SpanAt 8 b c :=
  G59.complex_of_grid (short_eight h hc)

#print axioms discharge_8_33_34
#print axioms short_eight
#print axioms short_eight_span
end RectangularH3.SubmissionWave16
