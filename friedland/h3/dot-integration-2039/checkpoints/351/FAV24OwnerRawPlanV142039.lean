import FAV24ReceiverArmFormulaV132039
import FAV24OutsideCardV102039
import FAV24ReceiverPackingV112039
import FAV24CycleOrder2039

open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section

/-- Exact finite ordinary V24 donor plan: only lengths, destinations,
original subset masks and scalar equalities/inequalities. The physical
owner and packet-label equivalences are constructed once, uniformly. -/
structure RawOwnerPlan2039 (a b r : ℕ) where
  aBound : 3≤a
  M : Fin a→ℕ
  d : Fin a→ℕ
  ng : Fin a→ℕ
  k : ∀i,Fin (ng i)→ℕ
  q : ∀i,Fin (ng i)→ℕ
  totalOwner : ∑i,M i=r
  totalPacket : ∀i,∑j,(k i j+q i j)=M i
  fit : ∀i j,d i+1≤k i j
  tailFit : ∀i j,q i j≤d i
  sizeEq : ∀i,b-M (nextOwner2039 i)+d i=M i
  ownerBound : ∀i,M i≤b
  sendA : ∀i,Fin (ng i)→Fin a
  sendB : ∀i,Fin (ng i)→Fin a
  awayA : ∀i j,sendA i j≠i ∧ sendA i j≠nextOwner2039 i
  awayB : ∀i j,sendB i j≠i ∧ sendB i j≠nextOwner2039 i
  bits : ∀i,Fin (ng i)→ℕ

namespace RawOwnerPlan2039
variable {a b r : ℕ} (P : RawOwnerPlan2039 a b r)

def labels : (Σi:Fin a,Fin (P.M i))≃Fin r :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_sigma,Fintype.card_fin];exact P.totalOwner)

def packetCoords (i : Fin a) : (Σj:Fin (P.ng i),Fin (P.k i j+P.q i j))≃Fin (P.M i) :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_sigma,Fintype.card_fin];exact P.totalPacket i)

def system : OwnerSystem2039 a b r where
  M:=P.M
  d:=P.d
  ng:=P.ng
  next:=nextOwner2039
  noFix:=nextOwner_noFix2039 (by have h:=P.aBound;omega)
  labels:=P.labels
  partitions:=fun i=>⟨P.k i,P.q i,P.fit i,P.tailFit i,P.packetCoords i⟩
  sizeEq:=P.sizeEq
  nextBound:=fun i=>P.ownerBound (nextOwner2039 i)
  sendA:=P.sendA
  sendB:=P.sendB
  awayA:=P.awayA
  awayB:=P.awayB
  bits:=P.bits

def pathEquiv (g : Fin a) : Fin (a-2+1)≃{i:Fin a//i≠g} := by
  have ha := P.aBound
  let rev (j : Fin (a-1)) : {i:Fin a//i≠g} :=
    ⟨reverseOwner2039 g j,reverseOwner_other2039 g j⟩
  let eq : Fin (a-1)≃{i:Fin a//i≠g} :=
    Equiv.ofBijective rev ⟨fun x y h=>reverseOwner_inj2039 g (congrArg Subtype.val h),
      fun x=>by obtain ⟨j,hj⟩:=reverseOwner_cover2039 g x.val x.2
                exact ⟨j,Subtype.ext hj⟩⟩
  exact (finCongr (show a-2+1=a-1 by omega)).trans eq

theorem pathFirst (g : Fin a) : P.system.next ((P.pathEquiv g) 0).val=g :=
  reverseOwner_first2039 (by have h:=P.aBound;omega) g

theorem pathEdge (g : Fin a) (i : Fin (a-2)) :
    P.system.next ((P.pathEquiv g) i.succ).val=((P.pathEquiv g) i.castSucc).val :=
  reverseOwnerEdge2039 P.aBound g i

def prev (g : Fin a) : Fin a := reverseOwner2039 g ⟨0,by have h:=P.aBound;omega⟩
abbrev ell (c : ℕ) (g : Fin a) := c-(P.M g+P.M (P.prev g))
abbrev K (g : Fin a) := b-P.M g
abbrev Group := Σi:Fin a,Fin (P.ng i)
def groupSize (h : P.Group) := P.k h.1 h.2+P.q h.1 h.2
def rawSendB (h : P.Group) (u : Fin (P.groupSize h)) : ℕ :=
  if u.val<P.k h.1 h.2 then
    FAHall2039.slot34 (P.d h.1) (P.d h.1) 0 (P.bits h.1 h.2) u.val
  else FAHall2039.slot34 (P.d h.1) (P.q h.1 h.2) (P.d h.1)
    (P.bits h.1 h.2) (u.val-P.k h.1 h.2)
def rawArms (g : Fin a) (h : P.Group) (u : Fin (P.groupSize h)) : ℕ :=
  (if P.sendA h.1 h.2=g then P.d h.1-P.rawSendB h u else 0)+
  (if P.sendB h.1 h.2=g then P.rawSendB h u else 0)

theorem rawArms_actual (g : Fin a) (h : P.Group) (u : Fin (P.groupSize h)) :
    P.system.groupArms g h u=P.rawArms g h u :=
  P.system.groupArmFormula g h u

/-- Executable active packet flag, built directly from integer
lengths/slot counts. Actual physical label choices do not enter it. -/
def active (g : Fin a) (h : P.Group) : Bool :=
  decide (∃u:Fin (P.groupSize h),0<P.rawArms g h u)
abbrev Active (g : Fin a) := {h:P.Group//P.active g h=true}

theorem activeAllSent (g : Fin a) (p : P.system.Transfer) (h : P.system.dest p=g) :
    P.active g (P.system.group p.1)=true := by
  apply decide_eq_true
  let j := P.system.localPos p.1
  refine ⟨j,?_⟩
  have hArms : 0<P.system.groupArms g (P.system.group p.1) j := by
    let count (u : Fin r) : ℕ :=
      Fintype.card {w:Fin (P.system.d (P.system.owner u))//
        P.system.dest ⟨u,w⟩=g}
    change 0<count (P.system.flattenGroup ⟨P.system.group p.1,j⟩)
    have he : P.system.flattenGroup ⟨P.system.group p.1,j⟩=p.1 :=
      P.system.flattened_right p.1
    have hp : 0<count p.1 := Fintype.card_pos_iff.mpr ⟨⟨p.2,h⟩⟩
    exact (congrArg count he).symm ▸ hp
  exact lt_of_lt_of_eq hArms (P.rawArms_actual g (show P.Group from P.system.group p.1) j)

/-- All true active donor groups are exterior to this recipient's
fixed pair. The predecessor is the same original physical cyclic one. -/
theorem activeAway (g : Fin a) (h : P.Active g) :
    h.val.1≠g ∧ h.val.1≠P.prev g := by
  obtain ⟨u,hu⟩ := of_decide_eq_true h.2
  rw [←P.rawArms_actual] at hu
  obtain ⟨⟨w,hw⟩⟩ := Fintype.card_pos_iff.mp hu
  let p : P.system.Transfer := ⟨P.system.flattenGroup ⟨h.val,u⟩,w⟩
  have ha := P.system.destAway p
  have ho : P.system.owner p.1=h.val.1 := P.system.owner_mark _ _
  change P.system.dest p=g at hw
  rw [hw,ho] at ha
  refine ⟨ha.1.symm,?_⟩
  intro eq
  rw [eq, show P.system.next (P.prev g)=g from P.pathFirst g] at ha
  exact ha.2 rfl

/-- Every normal-packet arithmetic receiver condition, expressed with
the original actual physical counts. The numeric simplification
groupArmFormula and outsideCard rewrite these to the old paper weights. -/
structure RawReceiverGate (c : ℕ) (g : Fin a) where
  fixedBound : P.M g+P.M (P.prev g)≤c
  sizes : ∀i,P.K g≤P.M i
  fit : ∀h:P.Active g,P.groupSize h.val≤P.ell c g
  maxArm : ℕ
  weightCap : ∀h:P.Active g,∀u,P.rawArms g h.val u≤maxArm
  paid : (∑h:P.Active g,∑u,(1+P.rawArms g h.val u))+
    (P.ell c g-1)*maxArm≤P.K g*P.ell c g
  enough : P.K g*P.ell c g≤r-P.M g-P.M (P.prev g)+
    ∑h:P.Active g,∑u,P.rawArms g h.val u

/-- True literal sums over the same active packet and position labels.
The two type aliases are definitionally equal, transported explicitly
rather than by a dependent rewrite. -/
theorem activeSentMass (g : Fin a) :
    (∑h:P.system.ActivePacket (P.active g),∑u:Fin (P.system.groupSize h.val),
      P.system.groupArms g h.val u)=∑h:P.Active g,∑u:Fin (P.groupSize h.val),P.rawArms g h.val u := by
  change (∑h:P.Active g,∑u:Fin (P.groupSize h.val),P.system.groupArms g h.val u)=_
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro u _
  exact P.rawArms_actual g h.val u

theorem activeWeightMass (g : Fin a) :
    (∑h:P.system.ActivePacket (P.active g),∑u:Fin (P.system.groupSize h.val),
      P.system.groupWeight g h.val u)=∑h:P.Active g,∑u:Fin (P.groupSize h.val),1+P.rawArms g h.val u := by
  change (∑h:P.Active g,∑u:Fin (P.groupSize h.val),P.system.groupWeight g h.val u)=_
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro u _
  exact congrArg (fun n:ℕ=>1+n) (P.rawArms_actual g h.val u)

theorem actualCap {g : Fin a} {m : ℕ}
    (cap : ∀h:P.Active g,∀u:Fin (P.groupSize h.val),P.rawArms g h.val u≤m)
    (h : P.system.ActivePacket (P.active g)) (u : Fin (P.system.groupSize h.val)) :
    P.system.groupArms g h.val u≤m :=
  le_trans (le_of_eq (P.rawArms_actual g (show P.Group from h.val) u))
    (cap (show P.Active g from h) u)

theorem actualEnough (c : ℕ) (g : Fin a)
    (h : P.K g*P.ell c g≤r-P.M g-P.M (P.prev g)+∑x:P.Active g,∑u,P.rawArms g x.val u) :
    (b-P.system.M g)*(c-(P.system.M g+P.system.M ((P.pathEquiv g) 0).val))≤
      Fintype.card (P.system.OutsideMark g ((P.pathEquiv g) 0).val)+
        ∑x:P.system.ActivePacket (P.active g),∑u,P.system.groupArms g x.val u := by
  have hc : Fintype.card (P.system.OutsideMark g ((P.pathEquiv g) 0).val)=
      r-P.M g-P.M (P.prev g) := P.system.outsideCard (P.pathEquiv g)
  change P.K g*P.ell c g≤_
  exact le_trans h (le_of_eq (congrArg₂ Nat.add hc.symm (P.activeSentMass g).symm))

def packing {c : ℕ} {g : Fin a} (U : P.RawReceiverGate c g) : P.system.ReceiverPacking c g where
  t:=a-2
  seq:=P.pathEquiv g
  predecessor:=P.pathFirst g
  nextOnPath:=P.pathEdge g
  fixedBound:=U.fixedBound
  ngb:=P.ownerBound g
  sizes:=fun i=>⟨U.sizes _,P.ownerBound _⟩
  active:=P.active g
  groupAway:=P.activeAway g
  allSent:=P.activeAllSent g
  fit:=U.fit
  maxArm:=U.maxArm
  weightCap:=P.actualCap U.weightCap
  paid:=by
    left
    change (∑h:P.system.ActivePacket (P.active g),∑u,P.system.groupWeight g h.val u)+
      (P.ell c g-1)*U.maxArm≤P.K g*P.ell c g
    exact le_trans (le_of_eq (congrArg (fun n:ℕ=>n+(P.ell c g-1)*U.maxArm) (P.activeWeightMass g))) U.paid
  enough:=P.actualEnough c g U.enough

/-- The ordinary V24 proof consumes finite scalar owner/receiver packet
plans uniformly. No concrete GridSpan matrix transcript or rank scan
is a premise, and all true labels, placements, row rank and common-open
geometry are generated by the same accepted proof chain (once replayed). -/
theorem grid_of_raw_owner_plan (c : ℕ) (ok : ∀g,P.RawReceiverGate c g) :
    GridSpan a b c r :=
  P.system.grid_of_receiver_packings c (fun g=>P.packing (ok g))

/-- Literal finite scalar predicate for a compact donor-plan table.
No noncomputable actual label equivalence appears in this predicate;
the existing physical proof is used once, after exact integer checks. -/
def numericOK (c : ℕ) (maxArm : Fin a→ℕ) : Prop :=
  ∀g:Fin a,
    P.M g+P.M (P.prev g)≤c ∧
    (∀i,P.K g≤P.M i) ∧
    (∀h:P.Active g,P.groupSize h.val≤P.ell c g) ∧
    (∀h:P.Active g,∀u,P.rawArms g h.val u≤maxArm g) ∧
    ((∑h:P.Active g,∑u,(1+P.rawArms g h.val u))+
      (P.ell c g-1)*maxArm g≤P.K g*P.ell c g) ∧
    (P.K g*P.ell c g≤r-P.M g-P.M (P.prev g)+
      ∑h:P.Active g,∑u,P.rawArms g h.val u)

instance numericDecidable (c : ℕ) (maxArm : Fin a→ℕ) : Decidable (P.numericOK c maxArm) := by
  unfold numericOK
  infer_instance

theorem grid_of_numeric_plan (c : ℕ) (maxArm : Fin a→ℕ) (ok : P.numericOK c maxArm) :
    GridSpan a b c r := by
  apply P.grid_of_raw_owner_plan c
  intro g
  obtain ⟨fixed,sizes,fit,cap,paid,enough⟩ := ok g
  exact ⟨fixed,sizes,fit,maxArm g,cap,paid,enough⟩


end RawOwnerPlan2039
#print axioms RawOwnerPlan2039.activeSentMass
#print axioms RawOwnerPlan2039.activeWeightMass
#print axioms RawOwnerPlan2039.actualCap
#print axioms RawOwnerPlan2039.actualEnough
#print axioms RawOwnerPlan2039.grid_of_raw_owner_plan
#print axioms RawOwnerPlan2039.grid_of_numeric_plan
end
end RectangularH3.FA2039S
