import PairedBindA17B71C128R1S37ReceiverRaw198

namespace RectangularH3.SmallWide.Paired186.InputA17B71C128.R1.Overlap37.Receiver
open Matrix RectangularH3.SmallWide.Split186 RectangularH3.SmallWide.Split188 RectangularH3.SmallWide.RepChart153 RectangularH3.SmallWide.Split158

set_option maxRecDepth 2048 in
set_option maxHeartbeats 5000000 in
theorem literal_left_0 : ∀ i : Fin 42, i.val/4=0 →
    ∀ j : Fin 42, ZMod.val (pivotLeft source frame i j) = OverlapChart1c605007b091275d9afff309.pivot.digit i.val j.val % 65521 := by
  decide +kernel

#print axioms literal_left_0
set_option maxRecDepth 2048 in
set_option maxHeartbeats 5000000 in
theorem literal_right_0 : ∀ i : Fin 42, i.val/4=0 →
    ∀ j : Fin 29, ZMod.val (pivotRight source frame i j) = OverlapChart1c605007b091275d9afff309.rest.digit i.val j.val % 65521 := by
  decide +kernel

#print axioms literal_right_0
end RectangularH3.SmallWide.Paired186.InputA17B71C128.R1.Overlap37.Receiver
