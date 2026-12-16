import NarrowResidual27
import Narrow27V5
import Narrow27V6
import Narrow27V7
import Narrow27Y2
import Narrow27T1
import Narrow27P0
import Narrow27H0

namespace RectangularH3.SplitBatch27.Narrow
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
def roster21 := (merge 3500 (part 21 Narrow27H0Keys) (merge 3500 (part 21 Narrow27P0Keys) (merge 3500 (part 21 Narrow27T1Keys) (merge 3500 (part 21 Narrow27Y2Keys) (merge 3500 (part 21 Narrow27V7Keys) (merge 3500 (part 21 Narrow27V6Keys) (part 21 Narrow27V5Keys)))))))
def todo21 : List Nat := [963253, 946869, 930485, 914101, 840373]
theorem checked21 : (merge 3500 roster21 todo21 == needed 21) = true := by kernel_bool_refl
theorem pay21 : Pay 21 todo21 :=
  pay_of_merge (n:=3500) (xs:=roster21) (sat_merge 3500 (sat_part 21 Narrow27H0Proof) (sat_merge 3500 (sat_part 21 Narrow27P0Proof) (sat_merge 3500 (sat_part 21 Narrow27T1Proof) (sat_merge 3500 (sat_part 21 Narrow27Y2Proof) (sat_merge 3500 (sat_part 21 Narrow27V7Proof) (sat_merge 3500 (sat_part 21 Narrow27V6Proof) (sat_part 21 Narrow27V5Proof))))))) checked21
#print axioms checked21
#print axioms pay21
end RectangularH3.SplitBatch27.Narrow
