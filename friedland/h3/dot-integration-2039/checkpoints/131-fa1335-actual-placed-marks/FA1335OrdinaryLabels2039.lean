import FA1335ReceiverRowsData2039
import FA1335LocalPhysicalData2039
namespace RectangularH3.FAActual13352039
open FAHall2039.FAFullPacket1335 (M ell Owner ownerLabel)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
theorem ordinaryLabel : ∀g i j w,rowTransferNat g i j w=0→
    ownerLabel ⟨reverseTag g i.succ,rowPivot g i j w⟩=rowEval g i j w := by decide +kernel

#print axioms ordinaryLabel
end RectangularH3.FAActual13352039
