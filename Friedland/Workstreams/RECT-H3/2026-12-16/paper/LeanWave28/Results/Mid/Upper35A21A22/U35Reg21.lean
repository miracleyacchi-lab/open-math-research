import U35Compact
import U35A21S13
import U35A21S12
import U35A21S11
import U35A21S10
import U35A21S9
import U35A21S8
import U35A21S7
import U35A21S6
import U35A21S5
import U35A21S4
import U35A21S3
import U35A21S2
import U35A21S1
import U35A21S0

namespace RectangularH3.SplitBatch27.Upper35
set_option maxHeartbeats 128000000
set_option maxRecDepth 131072

def index21 := (U35A21S13Keys ++ (U35A21S12Keys ++ (U35A21S11Keys ++ (U35A21S10Keys ++ (U35A21S9Keys ++ (U35A21S8Keys ++ (U35A21S7Keys ++ (U35A21S6Keys ++ (U35A21S5Keys ++ (U35A21S4Keys ++ (U35A21S3Keys ++ (U35A21S2Keys ++ (U35A21S1Keys ++ U35A21S0Keys)))))))))))))
def extra21 : List Nat := []

theorem main21 : Batch index21 :=
  (append_batch U35A21S13Proof (append_batch U35A21S12Proof (append_batch U35A21S11Proof (append_batch U35A21S10Proof (append_batch U35A21S9Proof (append_batch U35A21S8Proof (append_batch U35A21S7Proof (append_batch U35A21S6Proof (append_batch U35A21S5Proof (append_batch U35A21S4Proof (append_batch U35A21S3Proof (append_batch U35A21S2Proof (append_batch U35A21S1Proof U35A21S0Proof)))))))))))))
theorem batch21 : Batch extra21 :=
  Batch.empty

theorem checked21 : matchMerged (compact 21 30) index21 extra21 = true := by decide +kernel

theorem routed21 {z : Nat} (h : z ∈ compact 21 30) : Routed z :=
  compact_routes main21 batch21 checked21 h

#print axioms main21
#print axioms batch21
#print axioms checked21
#print axioms routed21
end RectangularH3.SplitBatch27.Upper35
