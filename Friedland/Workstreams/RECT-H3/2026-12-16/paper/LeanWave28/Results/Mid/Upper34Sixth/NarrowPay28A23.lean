import NarrowResidual27
import Narrow27V10
import Narrow27V8
import Narrow27V9
import Narrow27Y3
import Narrow27T1
import Narrow27P0
import Narrow27K0

namespace RectangularH3.SplitBatch27.Narrow
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
def roster23 := (merge 3500 (part 23 Narrow27K0Keys) (merge 3500 (part 23 Narrow27P0Keys) (merge 3500 (part 23 Narrow27T1Keys) (merge 3500 (part 23 Narrow27Y3Keys) (merge 3500 (part 23 Narrow27V9Keys) (merge 3500 (part 23 Narrow27V8Keys) (part 23 Narrow27V10Keys)))))))
def todo23 : List Nat := [1319831, 1291127, 1274743, 1237815, 1200951, 1209111, 1180407, 1159927, 1143543, 1123063, 537335]
theorem checked23 : (merge 3500 roster23 todo23 == needed 23) = true := by kernel_bool_refl
theorem pay23 : Pay 23 todo23 :=
  pay_of_merge (n:=3500) (xs:=roster23) (sat_merge 3500 (sat_part 23 Narrow27K0Proof) (sat_merge 3500 (sat_part 23 Narrow27P0Proof) (sat_merge 3500 (sat_part 23 Narrow27T1Proof) (sat_merge 3500 (sat_part 23 Narrow27Y3Proof) (sat_merge 3500 (sat_part 23 Narrow27V9Proof) (sat_merge 3500 (sat_part 23 Narrow27V8Proof) (sat_part 23 Narrow27V10Proof))))))) checked23
#print axioms checked23
#print axioms pay23
end RectangularH3.SplitBatch27.Narrow
