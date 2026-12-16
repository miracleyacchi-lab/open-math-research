import NarrowGeom28
import NarrowRoster28

/-! Exact reduction for the smallUpper34 interface. In particular, this
is not an implication to the merely sufficient AOP split predicate. -/
namespace RectangularH3.SplitBatch27.Narrow
open Packet
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def SmallUpper34Goal : Prop :=
  ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 34 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c

def Residual28 : Prop :=
  ∀ ⦃a⦄, 19 ≤ a → a ≤ 24 → Close a (todo28 a)

theorem strip_grid_13_18 {a b c : ℕ} (h : Strict a b c) (ha : 13 ≤ a) (hb : a ≤ 18)
    (hu : b ≤ 34) (hc : 2 * L a b ≤ c + 5) (hd : 3*b < deficit a b c) :
    GridSpan a b c (expected a b c) :=
  upper_grid (paid_left ha hb) h (by omega) hu hc hd

theorem strip_span_13_18 {a b c : ℕ} (h : Strict a b c) (ha : 13 ≤ a) (hb : a ≤ 18)
    (hu : b ≤ 34) (hc : 2 * L a b ≤ c + 5) (hd : 3*b < deficit a b c) :
    SpanAt a b c := complex_of_grid (strip_grid_13_18 h ha hb hu hc hd)

theorem smallUpper34_iff_residual28 : SmallUpper34Goal ↔ Residual28 := by
  constructor
  · intro goal a ha ha' b c h hu hc hd _
    exact goal h (by omega) ha' hu hc hd
  intro rest a b c h ha ha' hu hc hd
  by_cases h18 : a ≤ 18
  · exact strip_span_13_18 h ha h18 hu hc hd
  have h19 : 19 ≤ a := by omega
  exact complex_of_grid (upper_except (paid_right h19 ha') (rest h19 ha') h ha' hu hc hd)

#print axioms strip_grid_13_18
#print axioms strip_span_13_18
#print axioms smallUpper34_iff_residual28
end RectangularH3.SplitBatch27.Narrow
