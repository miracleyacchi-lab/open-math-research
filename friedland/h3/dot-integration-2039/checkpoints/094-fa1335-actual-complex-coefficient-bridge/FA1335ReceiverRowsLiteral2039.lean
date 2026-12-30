import FA1335ReceiverRawRows2039

namespace RectangularH3.FAActual13352039
open RectangularH3.FA2039S Matrix
open FAHall2039.FAFullPacket1335 (M d K ell prev Owner Label ReservedSite FillerSite reserveLabel fillLabel seat)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
theorem rowEvalBound : ∀g i j u,rowEvalNat g i j u<r := by decide +kernel
theorem rowPivotBound : ∀g i j u,rowPivotNat g i j u<m g i.succ := by decide +kernel
theorem rowTransferBound : ∀g i j u,rowTransferNat g i j u≤ntr := by decide +kernel
def rowEval (g : Owner) (i : Fin 11) (j : Fin (ell g)) (u : Fin (n g i j)) : Fin r := ⟨rowEvalNat g i j u,rowEvalBound g i j u⟩
def rowPivot (g : Owner) (i : Fin 11) (j : Fin (ell g)) (u : Fin (n g i j)) : Fin (m g i.succ) := ⟨rowPivotNat g i j u,rowPivotBound g i j u⟩
def transferIdx (g : Owner) (i : Fin 11) (j : Fin (ell g)) (u : Fin (n g i j)) (h : rowTransferNat g i j u≠0) : Fin ntr := ⟨rowTransferNat g i j u-1, by have hb:=rowTransferBound g i j u;omega⟩
#print axioms rowEvalBound
#print axioms rowPivotBound
#print axioms rowTransferBound
end RectangularH3.FAActual13352039
