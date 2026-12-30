import FAV24SpecialRawRoom2039

open RectangularH3
open scoped BigOperators
namespace RectangularH3.FA2039S
namespace RawOwnerPlan2039.RawClasses
variable {a b c r : ℕ} {P : RawOwnerPlan2039 a b r} (C : P.RawClasses)

abbrev Active (g:Fin a) := {h:P.Group//C.active g h=true}

def numericOK (c:ℕ) (maxArm:Fin a→ℕ) : Prop := ∀g:Fin a,
  P.M g+P.M (P.prev g)≤c ∧
  (∀i,P.K g≤P.M i) ∧
  (∀h:C.Active g,P.groupSize h.val≤P.ell c g) ∧
  (∀h:C.Active g,∀u,C.rawArms g h.val u≤maxArm g) ∧
  ((∑h:C.Active g,∑u,(1+C.rawArms g h.val u))+(P.ell c g-1)*maxArm g≤P.K g*P.ell c g) ∧
  P.K g*P.ell c g≤r-P.M g-P.M (P.prev g)+∑h:C.Active g,∑u,C.rawArms g h.val u
instance (c:ℕ) (maxArm:Fin a→ℕ) : Decidable (C.numericOK c maxArm) := by unfold numericOK;infer_instance

noncomputable section

theorem hybridAway (p : C.classData.HybridIndex (c:=c)) :
    C.classData.hybridDest p≠P.system.owner (C.classData.hybridEval p) ∧
    C.classData.hybridDest p≠P.system.next (P.system.owner (C.classData.hybridEval p)) := by
  rcases p with p|p
  · exact P.system.destAway p.val
  · have away := (C.classData.ordered c).deletedAway p.val p.2
    have eq : P.system.owner (P.system.l p.val)=P.system.owner (P.system.u p.val) := p.val.2
    change (C.classData.ordered c).dest p≠P.system.owner (P.system.u p.val) ∧
      (C.classData.ordered c).dest p≠P.system.next (P.system.owner (P.system.u p.val))
    unfold OrderedSpecialData2039.dest
    rw [←eq]
    split
    · exact away.1
    · exact away.2

theorem activeAllSent (g:Fin a) (p:C.classData.HybridIndex (c:=c)) (hd:C.classData.hybridDest p=g) :
    C.active g (C.classData.group (C.classData.hybridEval p))=true := by
  apply decide_eq_true
  let e:=C.classData.hybridEval p
  let pos:=P.system.localPos e
  refine ⟨pos,?_⟩
  change 0<C.rawArms g (P.system.group e) pos
  rw [←C.rawArmsActual (c:=c)]
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨p,hd,(P.system.flattened_right e).symm⟩⟩

theorem activeAway (g:Fin a) (h:C.Active g) : h.val.1≠g ∧ h.val.1≠P.prev g := by
  obtain ⟨u,hu⟩:=of_decide_eq_true h.2
  rw [←C.rawArmsActual (c:=c)] at hu
  obtain ⟨⟨p,hd,he⟩⟩ := Fintype.card_pos_iff.mp hu
  have ha:=C.hybridAway (c:=c) p
  have ho : P.system.owner (C.mark h.val u)=h.val.1 := congrArg Sigma.fst (C.groupRead _ _)
  change C.classData.hybridEval p=C.mark h.val u at he
  rw [hd,he,ho] at ha
  refine ⟨ha.1.symm,?_⟩
  intro eq
  rw [eq,show P.system.next (P.prev g)=g from P.pathFirst g] at ha
  exact ha.2 rfl

theorem actualSentMass (g:Fin a) :
    (∑h:C.Active g,∑u:Fin (P.groupSize h.val),C.groupLabels.arms (c:=c) g h.val u)=
      ∑h:C.Active g,∑u,C.rawArms g h.val u := by
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro u _
  exact C.rawArmsActual (c:=c) g h.val u

theorem actualWeightMass (g:Fin a) :
    (∑h:C.Active g,∑u:Fin (P.groupSize h.val),C.groupLabels.weight (c:=c) g h.val u)=
      ∑h:C.Active g,∑u,(1+C.rawArms g h.val u) := by
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro u _
  exact congrArg (fun n:ℕ=>1+n) (C.rawArmsActual (c:=c) g h.val u)

def packing (c:ℕ) (maxArm:Fin a→ℕ) (ok:C.numericOK c maxArm) (g:Fin a) :
    C.classData.ClassPacking (c:=c) C.groupLabels g := by
  obtain ⟨fixed,sizes,fit,cap,paid,enough⟩:=ok g
  refine {
    t:=a-2
    seq:=P.pathEquiv g
    predecessor:=P.pathFirst g
    nextOnPath:=P.pathEdge g
    fixedBound:=fixed
    ngb:=P.ownerBound g
    sizes:=fun i=>⟨sizes _,P.ownerBound _⟩
    active:=C.active g
    groupAway:=?_
    allSent:=C.activeAllSent (c:=c) g
    fit:=fit
    maxArm:=maxArm g
    weightCap:=?_
    paid:=?_
    enough:=?_
  }
  · intro h u
    have ho : P.system.owner (C.mark h.val u)=h.val.1 := congrArg Sigma.fst (C.groupRead _ _)
    change P.system.owner (C.mark h.val u)≠g ∧ P.system.owner (C.mark h.val u)≠P.prev g
    rw [ho]
    exact C.activeAway (c:=c) g h
  · intro h u
    have he := C.rawArmsActual (c:=c) g h.val u
    exact he.symm ▸ cap h u
  · left
    change (∑h:C.Active g,∑u:Fin (P.groupSize h.val),C.groupLabels.weight (c:=c) g h.val u)+
      (P.ell c g-1)*maxArm g≤P.K g*P.ell c g
    rw [C.actualWeightMass (c:=c) g]
    exact paid
  · have hc : Fintype.card (P.system.OutsideMark g ((P.pathEquiv g) 0).val)=r-P.M g-P.M (P.prev g) :=
      P.system.outsideCard (P.pathEquiv g)
    change P.K g*P.ell c g≤Fintype.card (P.system.OutsideMark g ((P.pathEquiv g) 0).val)+
      ∑h:C.Active g,∑u:Fin (P.groupSize h.val),C.groupLabels.arms (c:=c) g h.val u
    rw [hc,C.actualSentMass (c:=c) g]
    exact enough

/-- Entire ordinary/special physical rank proof from the pure finite
raw class gate, no real coordinate/permutation/minor input. The only
additional route limitation is the stated unrefined dummy-group fit. -/
theorem grid_of_raw_class_numeric (c:ℕ) (maxArm:Fin a→ℕ) (room:C.roomOK c)
    (ok:C.numericOK c maxArm) : GridSpan a b c r :=
  C.classData.grid_of_class_room_packings (C.retainedRoom c room) C.groupLabels (C.packing c maxArm ok)

#print axioms activeAllSent
#print axioms activeAway
#print axioms packing
#print axioms grid_of_raw_class_numeric
end
end RawOwnerPlan2039.RawClasses
end RectangularH3.FA2039S
