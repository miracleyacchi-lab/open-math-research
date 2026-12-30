import FA1335ReceiverRowsRecipes2039
namespace RectangularH3.FAActual13352039
open RectangularH3.FA2039S
open FAHall2039.FAFullPacket1335 (M ng p K ell prev Owner Label ownerLabel ownerLabelFn ownerLabel_surj groupEmbedding ReservedSite FillerSite reserveLabel fillLabel seat active ActiveGroup OwnerGroup loadLiteral reserveEmbedding fillEmbedding fillDisjointReserve)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def labelFn (g : Owner) :
    Fin (M g) ⊕ (Σi:Fin 12,Fin (m g i))→Label
| .inl v => ownerLabel ⟨g,v⟩
| .inr z => ownerLabel ⟨reverseTag g z.1,z.2⟩

/-- Symbolic injection of the same physical labels in the actual
receiver-specific reverse owner order. -/
theorem labelFn_inj (g : Owner) : Function.Injective (labelFn g) := by
  intro x y h
  rcases x with x|⟨i,x⟩ <;> rcases y with y|⟨j,y⟩
  · have h' := ownerLabel.injective h
    exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
  · have h' := ownerLabel.injective h
    exact False.elim (reverseOwner_other2039 g j (Sigma.mk.inj_iff.mp h').1.symm)
  · have h' := ownerLabel.injective h
    exact False.elim (reverseOwner_other2039 g i (Sigma.mk.inj_iff.mp h').1)
  · have h' := ownerLabel.injective h
    have hij : i=j := reverseOwner_inj2039 g (Sigma.mk.inj_iff.mp h').1
    subst j
    exact congrArg Sum.inr (congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj_iff.mp h').2))

theorem labelFn_surj (g : Owner) : Function.Surjective (labelFn g) := by
  intro t
  obtain ⟨⟨i,v⟩,h⟩ := ownerLabel_surj t
  by_cases hi:i=g
  · subst i
    exact ⟨.inl v,h⟩
  · obtain ⟨j,hj⟩ := reverseOwner_cover2039 g i hi
    have eq : reverseTag g j=i := hj
    subst i
    exact ⟨.inr ⟨j,v⟩,h⟩

noncomputable def labels (g : Owner) :
    Fin (M g) ⊕ (Σi:Fin 12,Fin (m g i))≃Label :=
  Equiv.ofBijective (labelFn g) ⟨labelFn_inj g,labelFn_surj g⟩

abbrev Placed (g : Owner) := ReservedSite g⊕FillerSite g
def placedFn (g : Owner) : Placed g→Label :=
  Sum.elim (reserveLabel g) (fillLabel g)
theorem placedFn_inj (g : Owner) : Function.Injective (placedFn g) := by
  intro x y h
  rcases x with x|x <;> rcases y with y|y
  · exact congrArg Sum.inl ((reserveEmbedding g).injective h)
  · exact False.elim (fillDisjointReserve g y x h.symm)
  · exact False.elim (fillDisjointReserve g x y h)
  · exact congrArg Sum.inr ((fillEmbedding g).injective h)
def placed (g : Owner) : Placed g↪Label := ⟨placedFn g,placedFn_inj g⟩
def seatMap (g : Owner) : Placed g→Fin (ell g) := Sum.elim (seat g) (fun x=>x.1)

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

theorem reserveOwnerCorrect (g : Owner) (v : ReservedSite g) :
    owner (reserveLabel g v)=v.1.val.1 :=
  localOwnerCorrect v.1.val.1 (groupEmbedding v.1.val.1 ⟨v.1.val.2,v.2⟩)

private theorem predecessorLabelCast {i j : Owner} (h : i=j) (v : Fin (M i)) :
    (⟨i,v⟩ : Σ i:Owner,Fin (M i))=⟨j,Fin.cast (congrArg M h) v⟩ := by
  subst j
  rfl

/-- Placed labels are precisely the actual outside subset. The fixed
two-owner set is the same g and predecessor used by the exact seat data. -/
theorem placedOutside (g : Owner) :
    ∀v j,placed g v≠fixedReceiverMarks2039 (m g) (labels g) j := by
  intro v j
  rcases v with v|v
  · change reserveLabel g v≠_
    have h := FAHall2039.FAFullPacket1335.reservedOwnerAway g v
    -- Exact physical label discrepancy; use ownerLabel injection and fixed label grouping.
    unfold fixedReceiverMarks2039
    cases e : finSumFinEquiv.symm j with
    | inl w =>
      change reserveLabel g v≠labelFn g (.inl w)
      intro eq
      -- reserveLabel is an ownerLabel on the reserved group's original actual owner.
      have hh := reserveOwnerCorrect g v
      have hg : owner (labelFn g (.inl w))=g := localOwnerCorrect g w
      rw [eq,hg] at hh
      exact h.1 hh.symm
    | inr w =>
      change reserveLabel g v≠labelFn g (.inr ⟨0,w⟩)
      intro eq
      have hh := reserveOwnerCorrect g v
      have hg : owner (labelFn g (.inr ⟨0,w⟩))=prev g :=
        (localOwnerCorrect (reverseTag g 0) w).trans (prev_tag g)
      rw [eq,hg] at hh
      exact h.2 hh.symm
  · change fillLabel g v≠_
    unfold fixedReceiverMarks2039
    cases e : finSumFinEquiv.symm j with
    | inl w =>
      change fillLabel g v≠ownerLabel ⟨g,w⟩
      exact FAHall2039.FAFullPacket1335.fillAwayCurrent g v w
    | inr w =>
      change fillLabel g v≠ownerLabel ⟨reverseTag g 0,w⟩
      have hp := prev_tag g
      -- Transport the exact same predecessor owner's coordinates.
      rw [predecessorLabelCast hp w]
      exact FAHall2039.FAFullPacket1335.fillAwayPrev g v (Fin.cast (congrArg M hp) w)

#print axioms labelFn_inj
#print axioms labelFn_surj
#print axioms placedFn_inj
#print axioms placedEval
#print axioms placedSeat
#print axioms placedOutside
end RectangularH3.FAActual13352039
