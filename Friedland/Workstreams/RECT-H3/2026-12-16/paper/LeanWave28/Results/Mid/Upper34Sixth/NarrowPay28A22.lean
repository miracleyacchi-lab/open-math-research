import NarrowResidual27
import Narrow27V7
import Narrow27V8
import Narrow27Y2
import Narrow27Y3
import Narrow27T1
import Narrow27P0
import Narrow27K0

namespace RectangularH3.SplitBatch27.Narrow
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
def roster22 := (merge 3500 (part 22 Narrow27K0Keys) (merge 3500 (part 22 Narrow27P0Keys) (merge 3500 (part 22 Narrow27T1Keys) (merge 3500 (part 22 Narrow27Y3Keys) (merge 3500 (part 22 Narrow27Y2Keys) (merge 3500 (part 22 Narrow27V8Keys) (part 22 Narrow27V7Keys)))))))
def todo22 : List Nat := [1061622, 1045238, 1028854, 1069782, 1000150]
theorem checked22 : (merge 3500 roster22 todo22 == needed 22) = true := by kernel_bool_refl
theorem pay22 : Pay 22 todo22 :=
  pay_of_merge (n:=3500) (xs:=roster22) (sat_merge 3500 (sat_part 22 Narrow27K0Proof) (sat_merge 3500 (sat_part 22 Narrow27P0Proof) (sat_merge 3500 (sat_part 22 Narrow27T1Proof) (sat_merge 3500 (sat_part 22 Narrow27Y3Proof) (sat_merge 3500 (sat_part 22 Narrow27Y2Proof) (sat_merge 3500 (sat_part 22 Narrow27V8Proof) (sat_part 22 Narrow27V7Proof))))))) checked22
#print axioms checked22
#print axioms pay22
end RectangularH3.SplitBatch27.Narrow
