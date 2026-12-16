import NarrowCheck27
import Narrow27U0
import Narrow27U1
import Narrow27Y0
import Narrow27Z0

namespace RectangularH3.SplitBatch27.Narrow
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
def roster14 := (merge 3500 (part 14 Narrow27Z0Keys) (merge 3500 (part 14 Narrow27Y0Keys) (merge 3500 (part 14 Narrow27U1Keys) (part 14 Narrow27U0Keys))))
theorem checked14 : (roster14 == needed 14) = true := by kernel_bool_refl
theorem all14 : Sat (needed 14) :=
  sat_complete (xs:=roster14) (sat_merge 3500 (sat_part 14 Narrow27Z0Proof) (sat_merge 3500 (sat_part 14 Narrow27Y0Proof) (sat_merge 3500 (sat_part 14 Narrow27U1Proof) (sat_part 14 Narrow27U0Proof)))) checked14
#print axioms checked14
#print axioms all14
end RectangularH3.SplitBatch27.Narrow
