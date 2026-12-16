import U35Compact
import U35A23S19
import U35A23S18
import U35A23S17
import U35A23S16
import U35A23S15
import U35A23S14
import U35A23S13
import U35A23S12
import U35A23S11
import U35A23S10
import U35A23S9
import U35A23S8
import U35A23S7
import U35A23S6
import U35A23S5
import U35A23S4
import U35A23S3
import U35A23S2
import U35A23S1
import U35A23S0

namespace RectangularH3.SplitBatch27.Upper35
set_option maxHeartbeats 128000000
set_option maxRecDepth 131072

def index23 := (U35A23S19Keys ++ (U35A23S18Keys ++ (U35A23S17Keys ++ (U35A23S16Keys ++ (U35A23S15Keys ++ (U35A23S14Keys ++ (U35A23S13Keys ++ (U35A23S12Keys ++ (U35A23S11Keys ++ (U35A23S10Keys ++ (U35A23S9Keys ++ (U35A23S8Keys ++ (U35A23S7Keys ++ (U35A23S6Keys ++ (U35A23S5Keys ++ (U35A23S4Keys ++ (U35A23S3Keys ++ (U35A23S2Keys ++ (U35A23S1Keys ++ U35A23S0Keys)))))))))))))))))))
def extra23 : List Nat := []

theorem main23 : Batch index23 :=
  (append_batch U35A23S19Proof (append_batch U35A23S18Proof (append_batch U35A23S17Proof (append_batch U35A23S16Proof (append_batch U35A23S15Proof (append_batch U35A23S14Proof (append_batch U35A23S13Proof (append_batch U35A23S12Proof (append_batch U35A23S11Proof (append_batch U35A23S10Proof (append_batch U35A23S9Proof (append_batch U35A23S8Proof (append_batch U35A23S7Proof (append_batch U35A23S6Proof (append_batch U35A23S5Proof (append_batch U35A23S4Proof (append_batch U35A23S3Proof (append_batch U35A23S2Proof (append_batch U35A23S1Proof U35A23S0Proof)))))))))))))))))))
theorem batch23 : Batch extra23 :=
  Batch.empty

theorem checked23 : matchMerged (compact 23 30) index23 extra23 = true := by decide +kernel

theorem routed23 {z : Nat} (h : z ∈ compact 23 30) : Routed z :=
  compact_routes main23 batch23 checked23 h

#print axioms main23
#print axioms batch23
#print axioms checked23
#print axioms routed23
end RectangularH3.SplitBatch27.Upper35
