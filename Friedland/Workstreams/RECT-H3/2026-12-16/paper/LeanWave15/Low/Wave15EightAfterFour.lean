import Wave15EightAfterThree
import ShortSeed8_23_26FinalCached

namespace RectangularH3.SubmissionWave15

abbrev ShortEightAfterFour : Prop :=
  ∀ b u, (b,u)∈[(24,3),(28,2),(29,2),(32,1),(33,1)] →
    GridSpan 8 b (b+u) (expected 8 b (b+u))

theorem discharge_8_23_26 (rest : ShortEightAfterFour) : ShortEightAfterThree := by
  intro b u hm
  rcases List.mem_cons.mp hm with h | hm
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact QuotientBinary.seed_8_23_26
  · exact rest b u hm

theorem short8_from_five (rest : ShortEightAfterFour)
    {b c : ℕ} (h : Strict 8 b c) (hc : c≤L 8 b) :
    GridSpan 8 b c (expected 8 b c) :=
  short8_from_six (discharge_8_23_26 rest) h hc

#print axioms discharge_8_23_26
#print axioms short8_from_five
end RectangularH3.SubmissionWave15
