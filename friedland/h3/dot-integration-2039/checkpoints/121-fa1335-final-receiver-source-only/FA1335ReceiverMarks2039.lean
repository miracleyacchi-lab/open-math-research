import FA1335ReceiverLabelMaps2039

namespace RectangularH3.FAActual13352039
open RectangularH3.FA2039S
open FAHall2039.FAFullPacket1335 (M ng p K ell prev Owner Label ownerLabel ownerLabelFn ownerLabel_surj groupEmbedding ReservedSite FillerSite reserveLabel fillLabel seat active ActiveGroup OwnerGroup loadLiteral reserveEmbedding fillEmbedding fillDisjointReserve)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem rawReservedOwnerBound : ∀g i j w,rowReserved g i j w=true→rowReservedOwner g i j w<a := by decide +kernel
def rowROwner (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j))
    (h : rowReserved g i j w=true) : Owner := ⟨rowReservedOwner g i j w,rawReservedOwnerBound g i j w h⟩
theorem rawReservedGroupBound : ∀g i j w h,rowReservedGroup g i j w<ng (rowROwner g i j w h) := by decide +kernel
def rowRGroup (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j))
    (h : rowReserved g i j w=true) : OwnerGroup :=
  ⟨rowROwner g i j w h,⟨rowReservedGroup g i j w,rawReservedGroupBound g i j w h⟩⟩
theorem rowActive : ∀g i j w h,active g (rowRGroup g i j w h)=true := by decide +kernel
theorem rowReservedPos : ∀g i j w h,rowSitePos g i j w<
    p (rowRGroup g i j w h).1 (rowRGroup g i j w h).2 := by decide +kernel
theorem rowFillerPos : ∀g i j w,rowReserved g i j w=false→rowSitePos g i j w<K g-loadLiteral g j := by decide +kernel
def rowPlaced (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j)) : Placed g :=
  if h:rowReserved g i j w=true then
    .inl ⟨⟨rowRGroup g i j w h,rowActive g i j w h⟩,⟨rowSitePos g i j w,rowReservedPos g i j w h⟩⟩
  else .inr ⟨j,⟨rowSitePos g i j w,rowFillerPos g i j w (by cases hr:rowReserved g i j w <;> simp_all)⟩⟩
theorem placedEval : ∀g i j w,placedFn g (rowPlaced g i j w)=rowEval g i j w := by decide +kernel
theorem placedSeat : ∀g i j w,seatMap g (rowPlaced g i j w)=j := by decide +kernel
theorem evalSeat (g : Owner) (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j)) :
    ∃v,placed g v=rowEval g i j w ∧ seatMap g v=j :=
  ⟨rowPlaced g i j w,placedEval g i j w,placedSeat g i j w⟩

#print axioms rawReservedOwnerBound
#print axioms rawReservedGroupBound
#print axioms rowActive
#print axioms rowReservedPos
#print axioms rowFillerPos
#print axioms placedEval
#print axioms placedSeat
#print axioms evalSeat
end RectangularH3.FAActual13352039
