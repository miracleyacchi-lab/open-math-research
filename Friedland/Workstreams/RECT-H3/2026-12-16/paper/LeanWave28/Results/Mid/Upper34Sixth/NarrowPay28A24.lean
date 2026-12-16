import NarrowResidual27
import Narrow27V10
import Narrow27V11
import Narrow27V12
import Narrow27Y3
import Narrow27Y4
import Narrow27T1
import Narrow27P0
import Narrow27K0

namespace RectangularH3.SplitBatch27.Narrow
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
def roster24 := (merge 3500 (part 24 Narrow27K0Keys) (merge 3500 (part 24 Narrow27P0Keys) (merge 3500 (part 24 Narrow27T1Keys) (merge 3500 (part 24 Narrow27Y4Keys) (merge 3500 (part 24 Narrow27Y3Keys) (merge 3500 (part 24 Narrow27V12Keys) (merge 3500 (part 24 Narrow27V11Keys) (part 24 Narrow27V10Keys))))))))
def todo24 : List Nat := [1586264, 1512472, 1491992, 1483768, 1471448, 1389496, 1364856, 1315672, 1278808, 1327928, 1307448, 1286968, 1266488, 1250104, 1233720, 1295128, 1278744, 1258264, 1237784, 1221400, 1200920, 1184536]
theorem checked24 : (merge 3500 roster24 todo24 == needed 24) = true := by kernel_bool_refl
theorem pay24 : Pay 24 todo24 :=
  pay_of_merge (n:=3500) (xs:=roster24) (sat_merge 3500 (sat_part 24 Narrow27K0Proof) (sat_merge 3500 (sat_part 24 Narrow27P0Proof) (sat_merge 3500 (sat_part 24 Narrow27T1Proof) (sat_merge 3500 (sat_part 24 Narrow27Y4Proof) (sat_merge 3500 (sat_part 24 Narrow27Y3Proof) (sat_merge 3500 (sat_part 24 Narrow27V12Proof) (sat_merge 3500 (sat_part 24 Narrow27V11Proof) (sat_part 24 Narrow27V10Proof)))))))) checked24
#print axioms checked24
#print axioms pay24
end RectangularH3.SplitBatch27.Narrow
