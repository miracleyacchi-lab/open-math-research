import U35Compact
import U35A19S8
import U35A19S7
import U35A19S6
import U35A19S5
import U35A19S4
import U35A19S3
import U35A19S2
import U35A19S1
import U35A19S0

namespace RectangularH3.SplitBatch27.Upper35
set_option maxHeartbeats 128000000
set_option maxRecDepth 131072

def index19 := (U35A19S8Keys ++ (U35A19S7Keys ++ (U35A19S6Keys ++ (U35A19S5Keys ++ (U35A19S4Keys ++ (U35A19S3Keys ++ (U35A19S2Keys ++ (U35A19S1Keys ++ U35A19S0Keys))))))))
def extra19 : List Nat := []

theorem main19 : Batch index19 :=
  (append_batch U35A19S8Proof (append_batch U35A19S7Proof (append_batch U35A19S6Proof (append_batch U35A19S5Proof (append_batch U35A19S4Proof (append_batch U35A19S3Proof (append_batch U35A19S2Proof (append_batch U35A19S1Proof U35A19S0Proof))))))))
theorem batch19 : Batch extra19 :=
  Batch.empty

theorem checked19 : matchMerged (compact 19 30) index19 extra19 = true := by decide +kernel

theorem routed19 {z : Nat} (h : z ∈ compact 19 30) : Routed z :=
  compact_routes main19 batch19 checked19 h

#print axioms main19
#print axioms batch19
#print axioms checked19
#print axioms routed19
end RectangularH3.SplitBatch27.Upper35
