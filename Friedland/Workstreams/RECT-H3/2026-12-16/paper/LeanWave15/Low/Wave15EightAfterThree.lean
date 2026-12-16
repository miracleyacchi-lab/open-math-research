import Wave14EightAfterTwo
import ShortSeed8_15_16FinalCached

namespace RectangularH3.SubmissionWave15
open SubmissionWave14

abbrev ShortEightAfterThree : Prop :=
  ∀ b u, (b,u)∈[(23,3),(24,3),(28,2),(29,2),(32,1),(33,1)] →
    GridSpan 8 b (b+u) (expected 8 b (b+u))

theorem discharge_8_15_16 (rest : ShortEightAfterThree) : ShortEightAfterTwo := by
  intro b u hm h13 h16
  by_cases h : (b,u)=(15,1)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact QuotientBinary.seed_8_15_16
  · exact rest b u (by simpa only [shortEightOpen,List.mem_cons,h13,h,h16,false_or] using hm)

theorem short8_from_six (rest : ShortEightAfterThree)
    {b c : ℕ} (h : Strict 8 b c) (hc : c≤L 8 b) :
    GridSpan 8 b c (expected 8 b c) :=
  short_eight_of_nine (discharge_8_13_15 (discharge_8_16_20 (discharge_8_15_16 rest))) h hc

#print axioms discharge_8_15_16
#print axioms short8_from_six
end RectangularH3.SubmissionWave15
