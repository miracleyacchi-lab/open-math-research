import FA1335ReceiverPlacedIndex2039

namespace RectangularH3.FAActual13352039
open RectangularH3.FA2039S
open FAHall2039.FAFullPacket1335 (M ng p K ell prev Owner Label ownerLabel ownerLabelFn ownerLabel_surj groupEmbedding ReservedSite FillerSite reserveLabel fillLabel seat active ActiveGroup OwnerGroup loadLiteral reserveEmbedding fillEmbedding fillDisjointReserve)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem placedEval : ∀g i j w,placedFn g (rowPlaced g i j w)=rowEval g i j w := by decide +kernel
theorem placedSeat : ∀g i j w,seatMap g (rowPlaced g i j w)=j := by decide +kernel
theorem evalSeat (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j)) :
    ∃v,placed g v=rowEval g i j w ∧ seatMap g v=j :=
  ⟨rowPlaced g i j w,placedEval g i j w,placedSeat g i j w⟩

#print axioms placedEval
#print axioms placedSeat
#print axioms evalSeat
end RectangularH3.FAActual13352039
