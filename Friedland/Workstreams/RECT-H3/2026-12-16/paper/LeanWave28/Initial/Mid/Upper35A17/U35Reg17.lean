import U35Compact
import U35A17S8
import U35A17S7
import U35A17S6
import U35A17S5
import U35A17S4
import U35A17S3
import U35A17S2
import U35A17S1
import U35A17S0
import U35A17S9

namespace RectangularH3.SplitBatch27.Upper35
set_option maxHeartbeats 128000000
set_option maxRecDepth 131072

def index17 := (U35A17S8Keys ++ (U35A17S7Keys ++ (U35A17S6Keys ++ (U35A17S5Keys ++ (U35A17S4Keys ++ (U35A17S3Keys ++ (U35A17S2Keys ++ (U35A17S1Keys ++ U35A17S0Keys))))))))
def extra17 := U35A17S9Keys

theorem main17 : Batch index17 :=
  (append_batch U35A17S8Proof (append_batch U35A17S7Proof (append_batch U35A17S6Proof (append_batch U35A17S5Proof (append_batch U35A17S4Proof (append_batch U35A17S3Proof (append_batch U35A17S2Proof (append_batch U35A17S1Proof U35A17S0Proof))))))))
theorem batch17 : Batch extra17 :=
  U35A17S9Proof

theorem checked17 : matchMerged (compact 17 30) index17 extra17 = true := by decide +kernel

theorem routed17 {z : Nat} (h : z ∈ compact 17 30) : Routed z :=
  compact_routes main17 batch17 checked17 h

#print axioms main17
#print axioms batch17
#print axioms checked17
#print axioms routed17
end RectangularH3.SplitBatch27.Upper35
