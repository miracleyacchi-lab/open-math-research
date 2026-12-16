import NarrowReduce28
import NarrowLeaf28N3
import NarrowNodes28

/-! Completion of the exact PaperInputs.smallUpper34 field. The three
residual certificates use one extra 27 by 27 integer leaf each. -/
namespace RectangularH3.PureRoute28
open Split26

theorem sound {a b c r x y z : ℕ} (m : Route a b c r x y z) :
    NatRealized a b c r x y z := by
  induction m with
  | owner => exact route_sound small_realized .owner
  | arm => exact route_sound small_realized .arm
  | two => exact route_sound small_realized .two
  | small => exact small_realized
  | triple => exact Pure28.Leaf3.realized
  | ab _ ih => exact realized_ab ih
  | bc _ ih => exact realized_bc ih
  | split a b c d r s x p y q z _ _ il ir =>
    exact realized_nat_split a b c d r s x p y q z il ir

theorem grid188 : GridSpan 19 19 188 303 := grid_of_realized (sound case188)
theorem grid231 : GridSpan 21 21 231 376 := grid_of_realized (sound case231)
theorem grid235 : GridSpan 21 21 235 377 := grid_of_realized (sound case235)

#print axioms sound
#print axioms grid188
#print axioms grid231
#print axioms grid235
end RectangularH3.PureRoute28

namespace RectangularH3.SplitBatch27.Narrow
open PureRoute28
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem three_closed : Three28 := by
  refine ⟨complex_of_grid ?_, complex_of_grid ?_, complex_of_grid ?_⟩
  · rw [←rank_eq]
    exact grid188
  · rw [←rank_eq]
    exact grid231
  · rw [←rank_eq]
    exact grid235

/-- Exactly the smallUpper34 field (no residual parameter or witness). -/
theorem smallUpper34 {a b c : ℕ} (h : Strict a b c) (ha : 13 ≤ a)
    (ha' : a ≤ 24) (hb : b ≤ 34) (hc : 2 * L a b ≤ c + 5)
    (he : 3 * b < deficit a b c) : SpanAt a b c :=
  (smallUpper34_iff_three.mpr three_closed) h ha ha' hb hc he

#print axioms three_closed
#print axioms smallUpper34
end RectangularH3.SplitBatch27.Narrow
