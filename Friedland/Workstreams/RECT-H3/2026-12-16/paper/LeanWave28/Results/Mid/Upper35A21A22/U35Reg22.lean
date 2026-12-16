import U35Compact
import U35A22S14
import U35A22S13
import U35A22S12
import U35A22S11
import U35A22S10
import U35A22S9
import U35A22S8
import U35A22S7
import U35A22S6
import U35A22S5
import U35A22S4
import U35A22S3
import U35A22S2
import U35A22S1
import U35A22S0

namespace RectangularH3.SplitBatch27.Upper35
set_option maxHeartbeats 128000000
set_option maxRecDepth 131072

def index22 := (U35A22S14Keys ++ (U35A22S13Keys ++ (U35A22S12Keys ++ (U35A22S11Keys ++ (U35A22S10Keys ++ (U35A22S9Keys ++ (U35A22S8Keys ++ (U35A22S7Keys ++ (U35A22S6Keys ++ (U35A22S5Keys ++ (U35A22S4Keys ++ (U35A22S3Keys ++ (U35A22S2Keys ++ (U35A22S1Keys ++ U35A22S0Keys))))))))))))))
def extra22 : List Nat := []

theorem main22 : Batch index22 :=
  (append_batch U35A22S14Proof (append_batch U35A22S13Proof (append_batch U35A22S12Proof (append_batch U35A22S11Proof (append_batch U35A22S10Proof (append_batch U35A22S9Proof (append_batch U35A22S8Proof (append_batch U35A22S7Proof (append_batch U35A22S6Proof (append_batch U35A22S5Proof (append_batch U35A22S4Proof (append_batch U35A22S3Proof (append_batch U35A22S2Proof (append_batch U35A22S1Proof U35A22S0Proof))))))))))))))
theorem batch22 : Batch extra22 :=
  Batch.empty

theorem checked22 : matchMerged (compact 22 30) index22 extra22 = true := by decide +kernel

theorem routed22 {z : Nat} (h : z ∈ compact 22 30) : Routed z :=
  compact_routes main22 batch22 checked22 h

#print axioms main22
#print axioms batch22
#print axioms checked22
#print axioms routed22
end RectangularH3.SplitBatch27.Upper35
