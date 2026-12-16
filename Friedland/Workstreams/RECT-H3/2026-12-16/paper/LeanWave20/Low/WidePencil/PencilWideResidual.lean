import PencilWideGate
import ShortFirstMargin

namespace RectangularH3.ShortPencil.Wide
open ShortPlateau ShortPerfect SubmissionWave14 SubmissionWave10

/-- The old short seed residual with exactly the verified pencil gate removed. -/
def NarrowRemaining (n : ℕ) : Prop :=
  ∀ a b u, n<a → 4≤a → a≤b → 0<u → u+2<a →
    (b≤a+1 ∨ excess a b u < slope a b u (expected a b (b+u))) →
    ¬ Boundary.Matching.Covers a b (b+u) → ¬ SlicedZero a b (b+u) →
    ¬ Certified a b (b+u) → GridSpan a b (b+u) (expected a b (b+u))

theorem narrow_iff (n : ℕ) : ShortPerfect.NarrowAbove n ↔ NarrowRemaining n := by
  constructor
  · intro h a b u hn ha hb hu hg he hc hz _
    exact h a b u hn ha hb hu hg he hc hz
  · intro h a b u hn ha hb hu hg he hc hz
    by_cases hp : Certified a b (b+u)
    · exact certified_grid hp
    · exact h a b u hn ha hb hu hg he hc hz hp

#print axioms narrow_iff
end RectangularH3.ShortPencil.Wide
