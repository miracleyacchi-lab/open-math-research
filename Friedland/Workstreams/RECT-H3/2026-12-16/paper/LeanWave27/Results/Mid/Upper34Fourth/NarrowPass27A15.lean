import NarrowCheck27
import Narrow27U1
import Narrow27U2
import Narrow27Y0
import Narrow27Z0

namespace RectangularH3.SplitBatch27.Narrow
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
def roster15 := (merge 3500 (part 15 Narrow27Z0Keys) (merge 3500 (part 15 Narrow27Y0Keys) (merge 3500 (part 15 Narrow27U2Keys) (part 15 Narrow27U1Keys))))
theorem checked15 : (roster15 == needed 15) = true := by kernel_bool_refl
theorem all15 : Sat (needed 15) :=
  sat_complete (xs:=roster15) (sat_merge 3500 (sat_part 15 Narrow27Z0Proof) (sat_merge 3500 (sat_part 15 Narrow27Y0Proof) (sat_merge 3500 (sat_part 15 Narrow27U2Proof) (sat_part 15 Narrow27U1Proof)))) checked15
#print axioms checked15
#print axioms all15
end RectangularH3.SplitBatch27.Narrow
