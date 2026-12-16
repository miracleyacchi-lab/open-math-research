import Early48AtlasPair
import Early45Terminal
import MiddleEndpoint29
import PairWingLight39

/-!
# First exact integrated narrow-wing complement

Inputs:
* MiddleEndpoint29 discharges the three previously verified interior regions.
* PairWingLight39 closes every strict narrow-wing c ≤ L+4.
* Early48AtlasPair discharges the ranked upper-wing endpoints detected
  by the five checked chart batches, in addition to the prior geometric gates.
* Early45Terminal discharges the sixth excess on all strict axes.

No input is a hypothesis about the ranks of the remaining formats. Both
parts below are retained as proof obligations in an equivalence, not
asserted.  The presence of a key is not evidence of a rank defect.
-/
namespace RectangularH3.Middle53
open Middle29 Middle48 Middle48.AtlasPair SplitBatch27.Upper35
variable {a b c : ℕ}

theorem strip (w : Wing a b) : (∀ c, Strict a b c → GridSpan a b c (expected a b c)) ↔
    ∀ d ∈ left atlas a b, GridSpan a b (endFor a b d) (expected a b (endFor a b d)) := by
  rw [wing_iff_endpoints w]
  exact ⟨fun h => (remainder w).mp h.2,
    fun h => ⟨fun _ hs h₀ _ _ => Early.first_band39 w hs h₀,(remainder w).mpr h⟩⟩

theorem covered (w : Wing a b) (h : Strict a b c)
    (hf : deficit a b c ∉ left atlas a b) :
    GridSpan a b c (expected a b c) := by
  by_cases he : c ≤ L a b + 4
  · exact Early.first_band39 w h he
  by_cases hi : c + 6 ≤ 2 * L a b ∨ 3*b < deficit a b c
  · exact interior w c h (by omega) hi
  exact external w h (by omega) (by omega) hf

theorem outside (h : Strict a b c)
    (h₀ : a = 4 ∨ deficit a b c ≤ L a b + 6) :
    GridSpan a b c (expected a b c) := by
  rcases h₀ with rfl|hd
  · exact Four.Jet.four_complete _ _ h
  exact AxisGraph.Many.strict_through_sixth h hd

def ClosedInside : Prop :=
  ∀ a b, Wing a b → ∀ d ∈ left atlas a b,
    GridSpan a b (endFor a b d) (expected a b (endFor a b d))

def ClosedOutside : Prop :=
  ∀ a b, ¬Wing a b → 5 ≤ a → ∀ c, Strict a b c →
    L a b + 6 < deficit a b c → GridSpan a b c (expected a b c)

theorem official : H3Exact ↔ ClosedInside ∧ ClosedOutside := by
  rw [exact_iff_grid]
  constructor
  · intro all
    exact ⟨fun a b w => (strip w).mp (all a b),fun a b _ _ c hs _ => all a b c hs⟩
  rintro ⟨fin,rest⟩ a b c hs
  by_cases w : Wing a b
  · exact (strip w).mpr (fin a b w) c hs
  by_cases hx : a = 4 ∨ deficit a b c ≤ L a b + 6
  · exact outside hs hx
  have ha := hs.first
  exact rest a b w (by omega) c hs (by omega)

#print axioms strip
#print axioms covered
#print axioms outside
#print axioms official
end RectangularH3.Middle53
