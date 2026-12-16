import U35Endpoint
import U35Routes13to24

namespace RectangularH3.SplitBatch27.Upper35

/-- Exact expected-rank grid witness, at the original format. -/
theorem grid13to24 {a b c : ℕ} (hs : Strict a b c)
    (hal : 13 ≤ a) (hau : a ≤ 24) (hb : 35 ≤ b) (hu : b ≤ 64)
    (hc : 2 * L a b ≤ c + 5) (hd : 3 * b < deficit a b c) :
    GridSpan a b c (expected a b c) :=
  grid (routes13to24 hal hau) hs (by omega) hb hu hc hd

/-- The complex span assertion in the corresponding manuscript branch. -/
theorem smallUpper35 {a b c : ℕ} (hs : Strict a b c)
    (hal : 13 ≤ a) (hau : a ≤ 24) (hb : 35 ≤ b) (hu : b ≤ 64)
    (hc : 2 * L a b ≤ c + 5) (hd : 3 * b < deficit a b c) :
    SpanAt a b c :=
  complex_of_grid (grid13to24 hs hal hau hb hu hc hd)

#print axioms grid13to24
#print axioms smallUpper35
end RectangularH3.SplitBatch27.Upper35
