import NarrowCheck27
import Narrow27U2
import Narrow27U3
import Narrow27V0
import Narrow27Y0
import Narrow27Z0

namespace RectangularH3.SplitBatch27.Narrow
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
def roster16 := (merge 3500 (part 16 Narrow27Z0Keys) (merge 3500 (part 16 Narrow27Y0Keys) (merge 3500 (part 16 Narrow27V0Keys) (merge 3500 (part 16 Narrow27U3Keys) (part 16 Narrow27U2Keys)))))
theorem checked16 : (roster16 == needed 16) = true := by kernel_bool_refl
theorem all16 : Sat (needed 16) :=
  sat_complete (xs:=roster16) (sat_merge 3500 (sat_part 16 Narrow27Z0Proof) (sat_merge 3500 (sat_part 16 Narrow27Y0Proof) (sat_merge 3500 (sat_part 16 Narrow27V0Proof) (sat_merge 3500 (sat_part 16 Narrow27U3Proof) (sat_part 16 Narrow27U2Proof))))) checked16
#print axioms checked16
#print axioms all16
end RectangularH3.SplitBatch27.Narrow
