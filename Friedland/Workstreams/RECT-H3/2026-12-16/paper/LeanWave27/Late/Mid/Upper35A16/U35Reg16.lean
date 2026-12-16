import U35Compact
import U35A16S5
import U35A16S4
import U35A16S3
import U35A16S2
import U35A16S1
import U35A16S0
import U35A16S6

namespace RectangularH3.SplitBatch27.Upper35
set_option maxHeartbeats 128000000
set_option maxRecDepth 131072

def index16 := (U35A16S5Keys ++ (U35A16S4Keys ++ (U35A16S3Keys ++ (U35A16S2Keys ++ (U35A16S1Keys ++ U35A16S0Keys)))))
def extra16 := U35A16S6Keys

theorem main16 : Batch index16 :=
  (append_batch U35A16S5Proof (append_batch U35A16S4Proof (append_batch U35A16S3Proof (append_batch U35A16S2Proof (append_batch U35A16S1Proof U35A16S0Proof)))))
theorem batch16 : Batch extra16 :=
  U35A16S6Proof

theorem checked16 : matchMerged (compact 16 30) index16 extra16 = true := by decide +kernel

theorem routed16 {z : Nat} (h : z ∈ compact 16 30) : Routed z :=
  compact_routes main16 batch16 checked16 h

#print axioms main16
#print axioms batch16
#print axioms checked16
#print axioms routed16
end RectangularH3.SplitBatch27.Upper35
