import Wave14ShortEight
import ShortSeed8_13_15FinalCached

namespace RectangularH3.SubmissionWave14

abbrev ShortEightAfterOne : Prop :=
  ∀ b u, (b,u)∈shortEightOpen → (b,u)≠(13,2) →
    GridSpan 8 b (b+u) (expected 8 b (b+u))

theorem discharge_8_13_15 (rest : ShortEightAfterOne) : ShortEightRemaining := by
  intro b u hm
  by_cases h : (b,u)=(13,2)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact QuotientBinary.seed_8_13_15
  · exact rest b u hm h

#print axioms discharge_8_13_15
end RectangularH3.SubmissionWave14
