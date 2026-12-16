import MiddleSurface29
import MiddleFinal28

namespace RectangularH3.Middle29

/-- Feed the three completed branches into the endpoint reduction, using
only the typed tangent/grid results, not a table of cell counts. -/
theorem interior {a b : ℕ} (w : Wing a b) : Interior a b := by
  rcases w with ⟨ha,ha',_,hb⟩
  intro c hs hl hp
  by_cases low : c + 6 ≤ 2 * L a b
  · exact Packet.Lower26.lower_grid hs ha ha' hb hl low
  have he := hp.resolve_left low
  have hu : 2 * L a b ≤ c + 5 := by omega
  by_cases hn : b ≤ 34
  · exact grid_of_complex (SplitBatch27.Narrow.smallUpper34 hs ha ha' hn hu he)
  exact SplitBatch27.Upper35.grid13to24 hs ha ha' (by omega) hb hu he

theorem wing_iff_endpoints {a b : ℕ} (w : Wing a b) :
    (∀ c, Strict a b c → GridSpan a b c (expected a b c)) ↔
      ShortEnds a b ∧ DeficitEnds a b :=
  two_strips w.1 (interior w)

/-- A disjoint split by (a,b). This is an equivalence, not a proof of
either outstanding family of witnesses. -/
theorem official_iff_endpoints :
    H3Exact ↔
      (∀ a b, Wing a b → ShortEnds a b ∧ DeficitEnds a b) ∧
      (∀ a b, ¬ Wing a b → ∀ c, Strict a b c → GridSpan a b c (expected a b c)) := by
  rw [exact_iff_grid]
  constructor
  · intro h
    exact ⟨fun a b w => (wing_iff_endpoints w).mp (h a b), fun a b _ => h a b⟩
  rintro ⟨inside,outside⟩ a b
  by_cases w : Wing a b
  · exact (wing_iff_endpoints w).mpr (inside a b w)
  · exact outside a b w

#print axioms interior
#print axioms wing_iff_endpoints
#print axioms official_iff_endpoints
end RectangularH3.Middle29
