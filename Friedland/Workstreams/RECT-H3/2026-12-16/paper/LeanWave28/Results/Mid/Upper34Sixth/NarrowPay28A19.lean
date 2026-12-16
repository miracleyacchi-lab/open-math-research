import NarrowResidual27
import Narrow27V2
import Narrow27V3
import Narrow27V4
import Narrow27Y1
import Narrow27T1
import Narrow27P0
import Narrow27M0
import Narrow27H0

namespace RectangularH3.SplitBatch27.Narrow
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
def roster19 := (merge 3500 (part 19 Narrow27H0Keys) (merge 3500 (part 19 Narrow27M0Keys) (merge 3500 (part 19 Narrow27P0Keys) (merge 3500 (part 19 Narrow27T1Keys) (merge 3500 (part 19 Narrow27Y1Keys) (merge 3500 (part 19 Narrow27V4Keys) (merge 3500 (part 19 Narrow27V3Keys) (part 19 Narrow27V2Keys))))))))
def todo19 : List Nat := [770675, 754291, 725619]
theorem checked19 : (merge 3500 roster19 todo19 == needed 19) = true := by kernel_bool_refl
theorem pay19 : Pay 19 todo19 :=
  pay_of_merge (n:=3500) (xs:=roster19) (sat_merge 3500 (sat_part 19 Narrow27H0Proof) (sat_merge 3500 (sat_part 19 Narrow27M0Proof) (sat_merge 3500 (sat_part 19 Narrow27P0Proof) (sat_merge 3500 (sat_part 19 Narrow27T1Proof) (sat_merge 3500 (sat_part 19 Narrow27Y1Proof) (sat_merge 3500 (sat_part 19 Narrow27V4Proof) (sat_merge 3500 (sat_part 19 Narrow27V3Proof) (sat_part 19 Narrow27V2Proof)))))))) checked19
#print axioms checked19
#print axioms pay19
end RectangularH3.SplitBatch27.Narrow
