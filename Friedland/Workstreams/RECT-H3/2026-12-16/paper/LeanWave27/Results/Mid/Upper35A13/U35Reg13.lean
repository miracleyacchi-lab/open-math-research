import U35Compact
import U35A13S7
import U35A13S6
import U35A13S5
import U35A13S4
import U35A13S3
import U35A13S2
import U35A13S1
import U35A13S0
import U35A13S8

namespace RectangularH3.SplitBatch27.Upper35
set_option maxHeartbeats 128000000
set_option maxRecDepth 131072

def index13 := (U35A13S7Keys ++ (U35A13S6Keys ++ (U35A13S5Keys ++ (U35A13S4Keys ++ (U35A13S3Keys ++ (U35A13S2Keys ++ (U35A13S1Keys ++ U35A13S0Keys)))))))
def extra13 := U35A13S8Keys

theorem main13 : Batch index13 :=
  (append_batch U35A13S7Proof (append_batch U35A13S6Proof (append_batch U35A13S5Proof (append_batch U35A13S4Proof (append_batch U35A13S3Proof (append_batch U35A13S2Proof (append_batch U35A13S1Proof U35A13S0Proof)))))))
theorem batch13 : Batch extra13 :=
  U35A13S8Proof

theorem checked13 : matchMerged (compact 13 30) index13 extra13 = true := by decide +kernel

theorem routed13 {z : Nat} (h : z ∈ compact 13 30) : Routed z :=
  compact_routes main13 batch13 checked13 h

#print axioms main13
#print axioms batch13
#print axioms checked13
#print axioms routed13
end RectangularH3.SplitBatch27.Upper35
