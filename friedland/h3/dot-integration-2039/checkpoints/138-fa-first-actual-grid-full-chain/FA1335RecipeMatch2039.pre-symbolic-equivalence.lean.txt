import FA1335TransferTransport2039
import FA1335ReceiverRowsRecipes2039
namespace RectangularH3.FAActual13352039
open RectangularH3.FA2039S
open FAHall2039.FAFullPacket1335 (M d Owner ell)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
noncomputable section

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

theorem rowEMatch : ∀g i j w h x,
    Fin.cast (rowN_eq g i j w h) (Efn g i j w x)=
      localEquiv (transferIdx g i j w h)
        (Sum.map (Fin.cast (rowK_eq g i j w h)) (Fin.cast (rowD_eq g i j w h)) x) := by decide +kernel

theorem rowSelMatch : ∀g i j w h,
    Fin.cast (rowD_eq g i j w h) (rowSel g i j w)=localSel (transferIdx g i j w h) := by decide +kernel

theorem rowMaskMatch : ∀g i j w h x,
    rowMask g i j w x=physMask (transferIdx g i j w h) (Fin.cast (rowN_eq g i j w h) x) := by decide +kernel

/-- The same physical transfer row in the receiver's true source
owner matrix, with its literal chosen-coordinate map and terminal mask. -/
theorem rowRecipeMatch (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j))
    (h : rowTransferNat g i j w≠0) :
    castRecipe2039 (rowN_eq g i j w h) (rowK_eq g i j w h) (rowD_eq g i j w h) (rows g i j w)=
      trueRecipe (transferIdx g i j w h) := by
  classical
  unfold rows trueRecipe
  rw [if_neg h]
  have hk : rowKind g i j w=kind (transferIdx g i j w h) := by simp [rowKind,h]
  rw [hk]
  apply transferRecipe_congr_cast2039
  · exact rowEMatch g i j w h
  · exact rowSelMatch g i j w h
  · exact rowMaskMatch g i j w h

#print axioms rowTransferOwner
#print axioms rowTransferEval
#print axioms rowTransferDest
#print axioms rowEMatch
#print axioms rowSelMatch
#print axioms rowMaskMatch
#print axioms rowRecipeMatch
end
end RectangularH3.FAActual13352039
