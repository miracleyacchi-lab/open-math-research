import U35Compact
import U35A18S11
import U35A18S10
import U35A18S9
import U35A18S8
import U35A18S7
import U35A18S6
import U35A18S5
import U35A18S4
import U35A18S3
import U35A18S2
import U35A18S1
import U35A18S0
import U35A18S12

namespace RectangularH3.SplitBatch27.Upper35
set_option maxHeartbeats 128000000
set_option maxRecDepth 131072

def index18 := (U35A18S11Keys ++ (U35A18S10Keys ++ (U35A18S9Keys ++ (U35A18S8Keys ++ (U35A18S7Keys ++ (U35A18S6Keys ++ (U35A18S5Keys ++ (U35A18S4Keys ++ (U35A18S3Keys ++ (U35A18S2Keys ++ (U35A18S1Keys ++ U35A18S0Keys)))))))))))
def extra18 := U35A18S12Keys

theorem main18 : Batch index18 :=
  (append_batch U35A18S11Proof (append_batch U35A18S10Proof (append_batch U35A18S9Proof (append_batch U35A18S8Proof (append_batch U35A18S7Proof (append_batch U35A18S6Proof (append_batch U35A18S5Proof (append_batch U35A18S4Proof (append_batch U35A18S3Proof (append_batch U35A18S2Proof (append_batch U35A18S1Proof U35A18S0Proof)))))))))))
theorem batch18 : Batch extra18 :=
  U35A18S12Proof

theorem checked18 : matchMerged (compact 18 30) index18 extra18 = true := by decide +kernel

theorem routed18 {z : Nat} (h : z ∈ compact 18 30) : Routed z :=
  compact_routes main18 batch18 checked18 h

#print axioms main18
#print axioms batch18
#print axioms checked18
#print axioms routed18
end RectangularH3.SplitBatch27.Upper35
