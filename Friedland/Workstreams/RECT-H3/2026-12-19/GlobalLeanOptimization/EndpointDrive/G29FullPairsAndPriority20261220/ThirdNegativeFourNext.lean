import MidSpareCritical
import PencilWideGate

namespace RectangularH3

theorem third_grid_13_27_41_next : GridSpan 13 27 41 (expected 13 27 41) :=
  Packet.Multi.Spare.grid_slice (by constructor <;> decide) (by unfold Packet.Multi.Spare.Slice; decide)
theorem third_grid_14_49_64_next : GridSpan 14 49 64 (expected 14 49 64) :=
  ShortPencil.Wide.certified_grid (by decide)
theorem third_grid_15_31_47_next : GridSpan 15 31 47 (expected 15 31 47) :=
  Packet.Multi.Spare.grid_slice (by constructor <;> decide) (by unfold Packet.Multi.Spare.Slice; decide)
theorem third_grid_18_37_56_next : GridSpan 18 37 56 (expected 18 37 56) :=
  Packet.Multi.Spare.grid_slice (by constructor <;> decide) (by unfold Packet.Multi.Spare.Slice; decide)

#print axioms third_grid_13_27_41_next
#print axioms third_grid_14_49_64_next
#print axioms third_grid_15_31_47_next
#print axioms third_grid_18_37_56_next
end RectangularH3
