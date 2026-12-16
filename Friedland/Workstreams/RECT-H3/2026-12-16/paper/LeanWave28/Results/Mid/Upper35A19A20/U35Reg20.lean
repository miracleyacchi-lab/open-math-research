import U35Compact
import U35A20S15
import U35A20S14
import U35A20S13
import U35A20S12
import U35A20S11
import U35A20S10
import U35A20S9
import U35A20S8
import U35A20S7
import U35A20S6
import U35A20S5
import U35A20S4
import U35A20S3
import U35A20S2
import U35A20S1
import U35A20S0
import U35A20S16

namespace RectangularH3.SplitBatch27.Upper35
set_option maxHeartbeats 128000000
set_option maxRecDepth 131072

def index20 := (U35A20S15Keys ++ (U35A20S14Keys ++ (U35A20S13Keys ++ (U35A20S12Keys ++ (U35A20S11Keys ++ (U35A20S10Keys ++ (U35A20S9Keys ++ (U35A20S8Keys ++ (U35A20S7Keys ++ (U35A20S6Keys ++ (U35A20S5Keys ++ (U35A20S4Keys ++ (U35A20S3Keys ++ (U35A20S2Keys ++ (U35A20S1Keys ++ U35A20S0Keys)))))))))))))))
def extra20 := U35A20S16Keys

theorem main20 : Batch index20 :=
  (append_batch U35A20S15Proof (append_batch U35A20S14Proof (append_batch U35A20S13Proof (append_batch U35A20S12Proof (append_batch U35A20S11Proof (append_batch U35A20S10Proof (append_batch U35A20S9Proof (append_batch U35A20S8Proof (append_batch U35A20S7Proof (append_batch U35A20S6Proof (append_batch U35A20S5Proof (append_batch U35A20S4Proof (append_batch U35A20S3Proof (append_batch U35A20S2Proof (append_batch U35A20S1Proof U35A20S0Proof)))))))))))))))
theorem batch20 : Batch extra20 :=
  U35A20S16Proof

theorem checked20 : matchMerged (compact 20 30) index20 extra20 = true := by decide +kernel

theorem routed20 {z : Nat} (h : z ∈ compact 20 30) : Routed z :=
  compact_routes main20 batch20 checked20 h

#print axioms main20
#print axioms batch20
#print axioms checked20
#print axioms routed20
end RectangularH3.SplitBatch27.Upper35
