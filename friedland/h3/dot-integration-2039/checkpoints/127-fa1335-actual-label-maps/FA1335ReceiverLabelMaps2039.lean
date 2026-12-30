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
    change reserveLabel g v≠Sum.elim (fun x=>labelFn g (.inl x))
      (fun x=>labelFn g (.inr ⟨0,x⟩)) (finSumFinEquiv.symm j)
    cases e : finSumFinEquiv.symm j with
    | inl w =>
      intro eq
      -- reserveLabel is an ownerLabel on the reserved group's original actual owner.
      have hh := reserveOwnerCorrect g v
      have hg : owner (labelFn g (.inl w))=g := localOwnerCorrect g w
      have eq' : reserveLabel g v=labelFn g (.inl w) := eq
      exact h.1 (hh.symm.trans ((congrArg owner eq').trans hg))
    | inr w =>
      intro eq
      have hh := reserveOwnerCorrect g v
      have hg : owner (labelFn g (.inr ⟨0,w⟩))=prev g :=
        (localOwnerCorrect (reverseTag g 0) w).trans (prev_tag g)
      have eq' : reserveLabel g v=labelFn g (.inr ⟨0,w⟩) := eq
      exact h.2 (hh.symm.trans ((congrArg owner eq').trans hg))
  · change fillLabel g v≠_
    change fillLabel g v≠Sum.elim (fun x=>labelFn g (.inl x))
      (fun x=>labelFn g (.inr ⟨0,x⟩)) (finSumFinEquiv.symm j)
    cases e : finSumFinEquiv.symm j with
    | inl w =>
      exact FAHall2039.FAFullPacket1335.fillAwayCurrent g v w
    | inr w =>
      have hp := prev_tag g
      -- Transport the exact same predecessor owner's coordinates.
      have eqLabel : ownerLabel ⟨reverseTag g 0,w⟩ =
          ownerLabel ⟨prev g,Fin.cast (congrArg M hp) w⟩ :=
        congrArg ownerLabel (predecessorLabelCast hp w)
      intro h
      exact FAHall2039.FAFullPacket1335.fillAwayPrev g v (Fin.cast (congrArg M hp) w) (h.trans eqLabel)

#print axioms labelFn_inj
#print axioms labelFn_surj
#print axioms placedFn_inj
#print axioms reserveOwnerCorrect
#print axioms placedOutside
end RectangularH3.FAActual13352039
