import NarrowCheck27
import Narrow27U0
import Narrow27W0
import Narrow27X0

namespace RectangularH3.SplitBatch27.Narrow
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
def roster13 := (merge 3500 (part 13 Narrow27X0Keys) (merge 3500 (part 13 Narrow27W0Keys) (part 13 Narrow27U0Keys)))
theorem checked13 : (roster13 == needed 13) = true := by kernel_bool_refl
theorem all13 : Sat (needed 13) :=
  sat_complete (xs:=roster13) (sat_merge 3500 (sat_part 13 Narrow27X0Proof) (sat_merge 3500 (sat_part 13 Narrow27W0Proof) (sat_part 13 Narrow27U0Proof))) checked13
#print axioms checked13
#print axioms all13
end RectangularH3.SplitBatch27.Narrow
