import FA1335TransferTransport2039
import FA1335ReceiverRowsRecipes2039
namespace RectangularH3.FAActual13352039
open RectangularH3.FA2039S
open FAHall2039.FAFullPacket1335 (M d Owner ell)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
noncomputable section

theorem rowEMatch (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j))
    (h : rowTransferNat g i j w≠0) (x : Fin (ks g i)⊕Fin (dk g i)) :
    Fin.cast (rowN_eq g i j w h) (Efn g i j w x)=
      localEquiv (transferIdx g i j w h)
        (Sum.map (Fin.cast (rowK_eq g i j w h)) (Fin.cast (rowD_eq g i j w h)) x) := by
  unfold Efn rowEquiv
  rw [dif_neg h]
  exact castRowEquiv_eq2039 _ _ _ _ x

theorem rowSelMatch (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j))
    (h : rowTransferNat g i j w≠0) :
    Fin.cast (rowD_eq g i j w h) (rowSel g i j w)=localSel (transferIdx g i j w h) := by
  unfold rowSel
  rw [dif_neg h] <;> apply Fin.ext <;> rfl

private theorem sigma_owner_cast2039 {i j : Owner} (h : i=j) (v : Fin (M i)) :
    (⟨i,v⟩ : Σ i:Owner,Fin (M i))=⟨j,Fin.cast (congrArg M h) v⟩ := by
  subst j
  rfl

theorem rowMaskMatch (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j))
    (h : rowTransferNat g i j w≠0) (x : Fin (m g i.succ)) :
    rowMask g i j w x=physMask (transferIdx g i j w h) (Fin.cast (rowN_eq g i j w h) x) := by
  unfold rowMask physMask mark
  rw [dif_neg h]
  rw [sigma_owner_cast2039 (rowTransferOwner g i j w h) x] <;> rfl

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
