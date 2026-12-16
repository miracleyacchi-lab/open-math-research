import U35Compact
import U35A15S4
import U35A15S3
import U35A15S2
import U35A15S1
import U35A15S0
import U35A15S5

namespace RectangularH3.SplitBatch27.Upper35
set_option maxHeartbeats 128000000
set_option maxRecDepth 131072

def index15 := (U35A15S4Keys ++ (U35A15S3Keys ++ (U35A15S2Keys ++ (U35A15S1Keys ++ U35A15S0Keys))))
def extra15 := U35A15S5Keys

theorem main15 : Batch index15 :=
  (append_batch U35A15S4Proof (append_batch U35A15S3Proof (append_batch U35A15S2Proof (append_batch U35A15S1Proof U35A15S0Proof))))
theorem batch15 : Batch extra15 :=
  U35A15S5Proof

theorem checked15 : matchMerged (compact 15 30) index15 extra15 = true := by decide +kernel

theorem routed15 {z : Nat} (h : z ∈ compact 15 30) : Routed z :=
  compact_routes main15 batch15 checked15 h

#print axioms main15
#print axioms batch15
#print axioms checked15
#print axioms routed15
end RectangularH3.SplitBatch27.Upper35
