import Wave10Routes
import CriticalLiftG59

namespace RectangularH3.SubmissionWave10

abbrev ShortSeedsAbove (n : ℕ) : Prop :=
  ∀ a u, n<a → 4≤a → 0<u → u+2<a →
    ∀ e t, (e=a ∨ e=a+1) → t≤expected a e (e+u) →
      0 < ShortPlateau.slope a e u t →
      let j := ShortPlateau.firstTick (a*ShortPlateau.D a u*ShortPlateau.J a u)
        (2*e+ShortPlateau.J a u) (ShortPlateau.slope a e u t).toNat
      expected a (e+2*j) (e+2*j+u)=t+a*j → ComplexSpan a (e+2*j) (e+2*j+u)
        (expected a (e+2*j) (e+2*j+u))

/-- Checked small-first-axis coverage removes exactly those seed families
from the remaining assertion. The arithmetic enumerator is not rerun. -/
theorem short_of_low_and_seeds {n : ℕ}
    (low : ∀ a b c, a≤n → Strict a b c → c≤L a b → GridSpan a b c (expected a b c))
    (seeds : ShortSeedsAbove n) :
    ∀ a b c, Strict a b c → c≤L a b → GridSpan a b c (expected a b c) := by
  intro a b c h hc
  by_cases han : a≤n
  · exact low a b c han h hc
  by_cases he : c=L a b
  · exact ShortJoint.diagonal_all (by have := h.first; omega) (by
        have := h.first; have := h.ordered₁; omega) he
  let u := c-b
  have hp : 0<u := by have := h.ordered₂; dsimp [u]; omega
  have hlt : u+2<a := by have := h.ordered₂; unfold L at hc he; dsimp [u]; omega
  have cval : c=b+u := by have := h.ordered₂; dsimp [u]; omega
  rw [cval]
  exact G59.short_of_direct_seeds h.first h.ordered₁ hp hlt (seeds a u (by omega) h.first hp hlt)

#print axioms short_of_low_and_seeds
end RectangularH3.SubmissionWave10
