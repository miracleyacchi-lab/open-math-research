import FA1335ReceiverRowsData2039
import FA1335LocalPhysicalData2039

namespace RectangularH3.FAActual13352039
open RectangularH3.FA2039S
open FAHall2039.FAFullPacket1335 (M d Owner ell)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
theorem rowTransferOwner : ∀g i j w h,
    reverseTag g i.succ=physOwner (transferIdx g i j w h) := by decide +kernel
theorem rowTransferEval : ∀g i j w h,
    rowEval g i j w=evalMark (transferIdx g i j w h) := by decide +kernel
theorem rowTransferDest : ∀g i j w h,
    dest (transferIdx g i j w h)=g := by decide +kernel

theorem rowN_eq (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j))
    (h : rowTransferNat g i j w≠0) : m g i.succ=pm (transferIdx g i j w h) :=
  congrArg M (rowTransferOwner g i j w h)
theorem rowS_eq (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j))
    (h : rowTransferNat g i j w≠0) : m g i.castSucc=ps (transferIdx g i j w h) := by
  change M (reverseTag g i.castSucc)=M (next (physOwner (transferIdx g i j w h)))
  rw [←next_tag g i,rowTransferOwner g i j w h]
theorem rowD_eq (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j))
    (h : rowTransferNat g i j w≠0) : dk g i=pd (transferIdx g i j w h) :=
  congrArg d (rowTransferOwner g i j w h)
theorem rowK_eq (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j))
    (h : rowTransferNat g i j w≠0) : ks g i=pk (transferIdx g i j w h) :=
  congrArg (fun x=>b-x) (rowS_eq g i j w h)

#print axioms rowTransferOwner
#print axioms rowTransferEval
#print axioms rowTransferDest
#print axioms rowN_eq
#print axioms rowS_eq
#print axioms rowD_eq
#print axioms rowK_eq
end RectangularH3.FAActual13352039
