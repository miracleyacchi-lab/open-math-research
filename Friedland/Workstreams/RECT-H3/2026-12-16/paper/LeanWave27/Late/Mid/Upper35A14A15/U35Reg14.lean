import U35Compact
import U35A14S3
import U35A14S2
import U35A14S1
import U35A14S0
import U35A14S4

namespace RectangularH3.SplitBatch27.Upper35
set_option maxHeartbeats 128000000
set_option maxRecDepth 131072

def index14 := (U35A14S3Keys ++ (U35A14S2Keys ++ (U35A14S1Keys ++ U35A14S0Keys)))
def extra14 := U35A14S4Keys

theorem main14 : Batch index14 :=
  (append_batch U35A14S3Proof (append_batch U35A14S2Proof (append_batch U35A14S1Proof U35A14S0Proof)))
theorem batch14 : Batch extra14 :=
  U35A14S4Proof

theorem checked14 : matchMerged (compact 14 30) index14 extra14 = true := by decide +kernel

theorem routed14 {z : Nat} (h : z ∈ compact 14 30) : Routed z :=
  compact_routes main14 batch14 checked14 h

#print axioms main14
#print axioms batch14
#print axioms checked14
#print axioms routed14
end RectangularH3.SplitBatch27.Upper35
