import FA1335LocalPhysicalTable2039

namespace RectangularH3.FAActual13352039
open RectangularH3.FA2039S
open FAHall2039.FAFullPacket1335 (M d ownerLabel)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
def localPairFn (p : Fin ntr) (i : Fin (pm p)) : Pair :=
  ⟨(mark p i,evalMark p),localOwnerCorrect (physOwner p) i⟩
theorem localPair_inj (p : Fin ntr) : Function.Injective (localPairFn p) := by
  intro i j h
  have h' := congrArg (fun q:Pair=>q.val.1) h
  change ownerLabel ⟨physOwner p,i⟩=ownerLabel ⟨physOwner p,j⟩ at h'
  have eq := ownerLabel.injective h'
  exact eq_of_heq (Sigma.mk.inj_iff.mp eq).2
def localPair (p : Fin ntr) : Fin (pm p)↪Pair := ⟨localPairFn p,localPair_inj p⟩
theorem basisEquivValue (p : Fin ntr) (z : Fin b) :
    (finSumFinEquiv (basisEquiv p z)).val=z.val := by
  have h := finSumFinEquiv.apply_symm_apply (Fin.cast (basisSplit p).symm z)
  exact congrArg Fin.val h
theorem srcBasisInl : ∀p z,src p z=true→∃j,basisEquiv p z=.inl j := by
  intro p z h
  change decide (z.val<srcCount p)=true at h
  have hb : z.val<pk p := by rw [←srcCountCorrect p];exact of_decide_eq_true h
  cases he:basisEquiv p z with
  | inl j => exact ⟨j,rfl⟩
  | inr j =>
    have he' := basisEquivValue p z
    rw [he] at he'
    change pk p+j.val=z.val at he'
    omega
theorem srcBasisInr : ∀p z,src p z=false→∃j,basisEquiv p z=.inr j := by
  intro p z h
  change decide (z.val<srcCount p)=false at h
  have hb : ¬z.val<pk p := by rw [←srcCountCorrect p];exact of_decide_eq_false h
  cases he:basisEquiv p z with
  | inl j =>
    have he' := basisEquivValue p z
    rw [he] at he'
    change j.val=z.val at he'
    exact False.elim (hb (he' ▸ j.isLt))
  | inr j => exact ⟨j,rfl⟩
theorem localSelPair (p : Fin ntr) : localPair p (localEquiv p (.inr (localSel p)))=q0 p := by
  apply Subtype.ext
  change (mark p (localEquiv p (.inr (localSel p))),evalMark p)=(source p,evalMark p)
  rw [actualSelLabel]
theorem localBasisPair (p : Fin ntr) (z : Fin b) (h : src p z=true) :
    ∃j:Fin (pk p),qs p z=localPair p (localEquiv p (.inl j)) := by
  obtain ⟨j,hj⟩ := srcBasisInl p z h
  refine ⟨j,?_⟩
  apply Subtype.ext
  simp only [qs,h,dif_pos]
  rw [actualBasisLabel p z,hj]
  rfl
theorem localSupport (p : Fin ntr) (q : Pair) (h : cofactorIndexSupport2039 src q0 qs q p) :
    q∈Set.range (localPair p) := by
  rcases h with h|⟨z,hz,h⟩
  · exact ⟨localEquiv p (.inr (localSel p)),(localSelPair p).trans h.symm⟩
  · obtain ⟨j,hj⟩ := localBasisPair p z hz
    exact ⟨localEquiv p (.inl j),hj.symm.trans h.symm⟩

theorem localComplementDisjoint (p : Fin ntr) (z : Fin b) (h : src p z=true)
    (j : Fin (pd p)) : localPair p (localEquiv p (.inr j))≠qs p z := by
  obtain ⟨i,eq⟩ := localBasisPair p z h
  intro h'
  rw [eq] at h'
  have bad : (Sum.inr j : Fin (pk p)⊕Fin (pd p))=.inl i :=
    (localEquiv p).injective ((localPair p).injective h')
  cases bad

#print axioms sizeSplit
#print axioms localPair_inj
#print axioms localLeft
#print axioms localRight
#print axioms actualSelLabel
#print axioms actualBasisLabel
#print axioms localBasisPair
#print axioms localSupport
#print axioms localComplementDisjoint
end RectangularH3.FAActual13352039
