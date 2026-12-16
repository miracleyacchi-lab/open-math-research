import U35Endpoint
import U35Reg14
import U35Reg15

namespace RectangularH3.SplitBatch27.Upper35
set_option maxHeartbeats 3000000

theorem grid13to15 {a b c : ℕ} (hs : Strict a b c)
    (hal : 13≤a) (hau : a≤15) (hb : 35≤b) (hu : b≤64)
    (hc : 2 * L a b ≤ c + 5) (hd : 3*b < deficit a b c) :
    GridSpan a b c (expected a b c) := by
  have ha : a=13 ∨ a=14 ∨ a=15 := by omega
  rcases ha with rfl|rfl|rfl
  · exact grid routed13 hs (by decide) hb hu hc hd
  · exact grid routed14 hs (by decide) hb hu hc hd
  · exact grid routed15 hs (by decide) hb hu hc hd

theorem span13to15 {a b c : ℕ} (hs : Strict a b c)
    (hal : 13≤a) (hau : a≤15) (hb : 35≤b) (hu : b≤64)
    (hc : 2 * L a b ≤ c + 5) (hd : 3*b < deficit a b c) :
    SpanAt a b c :=
  complex_of_grid (grid13to15 hs hal hau hb hu hc hd)

#print axioms grid13to15
#print axioms span13to15
end RectangularH3.SplitBatch27.Upper35
