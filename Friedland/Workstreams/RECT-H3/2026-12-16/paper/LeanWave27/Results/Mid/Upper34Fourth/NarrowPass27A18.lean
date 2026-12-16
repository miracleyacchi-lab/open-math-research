import NarrowCheck27
import Narrow27V1
import Narrow27V2
import Narrow27Y0
import Narrow27Y1
import Narrow27F0
import Narrow27G0

namespace RectangularH3.SplitBatch27.Narrow
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
def roster18 := (merge 3500 (part 18 Narrow27G0Keys) (merge 3500 (part 18 Narrow27F0Keys) (merge 3500 (part 18 Narrow27Y1Keys) (merge 3500 (part 18 Narrow27Y0Keys) (merge 3500 (part 18 Narrow27V2Keys) (part 18 Narrow27V1Keys))))))
theorem checked18 : (roster18 == needed 18) = true := by kernel_bool_refl
theorem all18 : Sat (needed 18) :=
  sat_complete (xs:=roster18) (sat_merge 3500 (sat_part 18 Narrow27G0Proof) (sat_merge 3500 (sat_part 18 Narrow27F0Proof) (sat_merge 3500 (sat_part 18 Narrow27Y1Proof) (sat_merge 3500 (sat_part 18 Narrow27Y0Proof) (sat_merge 3500 (sat_part 18 Narrow27V2Proof) (sat_part 18 Narrow27V1Proof)))))) checked18
#print axioms checked18
#print axioms all18
end RectangularH3.SplitBatch27.Narrow
