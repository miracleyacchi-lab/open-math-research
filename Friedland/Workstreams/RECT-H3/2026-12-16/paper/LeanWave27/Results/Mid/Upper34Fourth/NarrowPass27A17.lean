import NarrowCheck27
import Narrow27U3
import Narrow27V0
import Narrow27V1
import Narrow27Y0
import Narrow27Z0

namespace RectangularH3.SplitBatch27.Narrow
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
def roster17 := (merge 3500 (part 17 Narrow27Z0Keys) (merge 3500 (part 17 Narrow27Y0Keys) (merge 3500 (part 17 Narrow27V1Keys) (merge 3500 (part 17 Narrow27V0Keys) (part 17 Narrow27U3Keys)))))
theorem checked17 : (roster17 == needed 17) = true := by kernel_bool_refl
theorem all17 : Sat (needed 17) :=
  sat_complete (xs:=roster17) (sat_merge 3500 (sat_part 17 Narrow27Z0Proof) (sat_merge 3500 (sat_part 17 Narrow27Y0Proof) (sat_merge 3500 (sat_part 17 Narrow27V1Proof) (sat_merge 3500 (sat_part 17 Narrow27V0Proof) (sat_part 17 Narrow27U3Proof))))) checked17
#print axioms checked17
#print axioms all17
end RectangularH3.SplitBatch27.Narrow
