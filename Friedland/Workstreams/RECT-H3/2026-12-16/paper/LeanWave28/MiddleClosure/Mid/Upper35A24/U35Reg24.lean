import U35Compact
import U35A24S19
import U35A24S18
import U35A24S17
import U35A24S16
import U35A24S15
import U35A24S14
import U35A24S13
import U35A24S12
import U35A24S11
import U35A24S10
import U35A24S9
import U35A24S8
import U35A24S7
import U35A24S6
import U35A24S5
import U35A24S4
import U35A24S3
import U35A24S2
import U35A24S1
import U35A24S0

namespace RectangularH3.SplitBatch27.Upper35
set_option maxHeartbeats 128000000
set_option maxRecDepth 131072

def index24 := (U35A24S19Keys ++ (U35A24S18Keys ++ (U35A24S17Keys ++ (U35A24S16Keys ++ (U35A24S15Keys ++ (U35A24S14Keys ++ (U35A24S13Keys ++ (U35A24S12Keys ++ (U35A24S11Keys ++ (U35A24S10Keys ++ (U35A24S9Keys ++ (U35A24S8Keys ++ (U35A24S7Keys ++ (U35A24S6Keys ++ (U35A24S5Keys ++ (U35A24S4Keys ++ (U35A24S3Keys ++ (U35A24S2Keys ++ (U35A24S1Keys ++ U35A24S0Keys)))))))))))))))))))
def extra24 : List Nat := []

theorem main24 : Batch index24 :=
  (append_batch U35A24S19Proof (append_batch U35A24S18Proof (append_batch U35A24S17Proof (append_batch U35A24S16Proof (append_batch U35A24S15Proof (append_batch U35A24S14Proof (append_batch U35A24S13Proof (append_batch U35A24S12Proof (append_batch U35A24S11Proof (append_batch U35A24S10Proof (append_batch U35A24S9Proof (append_batch U35A24S8Proof (append_batch U35A24S7Proof (append_batch U35A24S6Proof (append_batch U35A24S5Proof (append_batch U35A24S4Proof (append_batch U35A24S3Proof (append_batch U35A24S2Proof (append_batch U35A24S1Proof U35A24S0Proof)))))))))))))))))))
theorem batch24 : Batch extra24 :=
  Batch.empty

theorem checked24 : matchMerged (compact 24 30) index24 extra24 = true := by decide +kernel

theorem routed24 {z : Nat} (h : z ∈ compact 24 30) : Routed z :=
  compact_routes main24 batch24 checked24 h

#print axioms main24
#print axioms batch24
#print axioms checked24
#print axioms routed24
end RectangularH3.SplitBatch27.Upper35
