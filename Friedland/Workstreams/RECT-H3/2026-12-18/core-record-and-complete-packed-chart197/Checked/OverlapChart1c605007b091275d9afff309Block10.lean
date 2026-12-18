import OverlapChart1c605007b091275d9afff309Data

namespace RectangularH3.SmallWide.Split188.OverlapChart1c605007b091275d9afff309
open Matrix RectangularH3.SmallWide.Split186 RectangularH3.SmallWide.RepChart153

set_option maxHeartbeats 5000000 in
theorem inverse10 : ∀ i : Fin 42, i.val/4 = 10 → ∀ j : Fin 42,
    mulPackedOverlap196 42 pivot inv i.val j.val = if i = j then 1 else 0 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem normal10 : ∀ i : Fin 42, i.val/4 = 10 → ∀ j : Fin 29,
    (mulPackedOverlap196 42 pivot upper i.val j.val + rest.digit i.val j.val) % 65521 = 0 := by
  decide +kernel

#print axioms inverse10
#print axioms normal10
end RectangularH3.SmallWide.Split188.OverlapChart1c605007b091275d9afff309
