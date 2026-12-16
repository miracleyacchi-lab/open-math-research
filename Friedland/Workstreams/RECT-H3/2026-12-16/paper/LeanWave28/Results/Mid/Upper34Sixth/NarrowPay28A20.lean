import NarrowResidual27
import Narrow27V4
import Narrow27V5
import Narrow27Y1
import Narrow27Y2
import Narrow27T1
import Narrow27P0
import Narrow27H0

namespace RectangularH3.SplitBatch27.Narrow
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
def roster20 := (merge 3500 (part 20 Narrow27H0Keys) (merge 3500 (part 20 Narrow27P0Keys) (merge 3500 (part 20 Narrow27T1Keys) (merge 3500 (part 20 Narrow27Y2Keys) (merge 3500 (part 20 Narrow27Y1Keys) (merge 3500 (part 20 Narrow27V5Keys) (part 20 Narrow27V4Keys)))))))
def todo20 : List Nat := [848532, 832148]
theorem checked20 : (merge 3500 roster20 todo20 == needed 20) = true := by kernel_bool_refl
theorem pay20 : Pay 20 todo20 :=
  pay_of_merge (n:=3500) (xs:=roster20) (sat_merge 3500 (sat_part 20 Narrow27H0Proof) (sat_merge 3500 (sat_part 20 Narrow27P0Proof) (sat_merge 3500 (sat_part 20 Narrow27T1Proof) (sat_merge 3500 (sat_part 20 Narrow27Y2Proof) (sat_merge 3500 (sat_part 20 Narrow27Y1Proof) (sat_merge 3500 (sat_part 20 Narrow27V5Proof) (sat_part 20 Narrow27V4Proof))))))) checked20
#print axioms checked20
#print axioms pay20
end RectangularH3.SplitBatch27.Narrow
