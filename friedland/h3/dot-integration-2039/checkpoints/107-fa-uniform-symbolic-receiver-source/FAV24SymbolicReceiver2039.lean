import FAV24SymbolicTransfer2039
import FAV24GeneralReceiverPlan2039
import FAV24GenericSeatPartition2039

namespace RectangularH3.FA2039S
open RectangularH3

namespace OwnerSystem2039
variable {a b r : ℕ} (D : OwnerSystem2039 a b r)
noncomputable section

/-- An actual ordinary or transferred row, with literal source owner,
successor owner and recipient. No row coefficients or ranks are
provided; those are constructed by the uniform symbolic transfer plan. -/
inductive RowCode (g own prev : Fin a) : Type
  | ordinary (z : Fin (D.M own))
  | transfer (p : D.Transfer) (ownerEq : D.owner p.1=own)
      (nextEq : D.next own=prev) (destEq : D.dest p=g)

def rowData (c : ℕ) {g own prev : Fin a} (code : D.RowCode g own prev) :
    Σ ev:Fin r,Σ R:SlotRecipe2039 (D.M own) (b-D.M prev) (D.d own),
      ActualRowPlan2039 (D.physicalChart c) g ev (D.mark own) (D.mark prev) R := by
  cases code with
  | ordinary z =>
    exact ⟨D.mark own z,.single z,.ordinary z rfl rfl⟩
  | transfer p ho hn hg =>
    subst own prev g
    exact ⟨p.1,D.recipe p,.transfer (D.transferPlan c p)⟩

/-- The same true owner label equivalence, only reordered into one
receiver's own owner plus predecessor-to-remote reverse path. -/
def receiverLabelFn (g : Fin a) {t : ℕ}
    (seq : Fin (t+1)≃{i:Fin a//i≠g}) :
    Fin (D.M g)⊕(Σi:Fin (t+1),Fin (D.M (seq i).val))→Fin r
| .inl z => D.mark g z
| .inr z => D.mark (seq z.1).val z.2

theorem receiverLabel_inj (g : Fin a) {t : ℕ}
    (seq : Fin (t+1)≃{i:Fin a//i≠g}) :
    Function.Injective (D.receiverLabelFn g seq) := by
  intro x y h
  rcases x with x|⟨i,x⟩ <;> rcases y with y|⟨j,y⟩
  · have he := D.labels.injective h
    exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  · have he := D.labels.injective h
    exact False.elim ((seq j).2 (Sigma.mk.inj_iff.mp he).1.symm)
  · have he := D.labels.injective h
    exact False.elim ((seq i).2 (Sigma.mk.inj_iff.mp he).1)
  · have he := D.labels.injective h
    have hij : i=j := seq.injective (Subtype.ext (Sigma.mk.inj_iff.mp he).1)
    subst j
    exact congrArg Sum.inr (congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj_iff.mp he).2))

theorem receiverLabel_surj (g : Fin a) {t : ℕ}
    (seq : Fin (t+1)≃{i:Fin a//i≠g}) :
    Function.Surjective (D.receiverLabelFn g seq) := by
  intro u
  obtain ⟨⟨i,v⟩,h⟩ := D.labels.surjective u
  by_cases hi:i=g
  · subst i
    exact ⟨.inl v,h⟩
  · let j := seq.symm ⟨i,hi⟩
    have eq : (seq j).val=i := congrArg Subtype.val (seq.apply_symm_apply ⟨i,hi⟩)
    let z : Fin (D.M (seq j).val) := Fin.cast (congrArg D.M eq.symm) v
    have sigma_cast {x y : Fin a} (h : x=y) (v : Fin (D.M x)) :
        (⟨x,v⟩ : Σi:Fin a,Fin (D.M i))=⟨y,Fin.cast (congrArg D.M h) v⟩ := by
      subst y
      rfl
    have he : (⟨(seq j).val,z⟩ : Σi:Fin a,Fin (D.M i))=⟨i,v⟩ :=
      (sigma_cast eq.symm v).symm
    exact ⟨.inr ⟨j,z⟩,(congrArg D.labels he).trans h⟩

def receiverLabels (g : Fin a) {t : ℕ} (seq : Fin (t+1)≃{i:Fin a//i≠g}) :
    Fin (D.M g)⊕(Σi:Fin (t+1),Fin (D.M (seq i).val))≃Fin r :=
  Equiv.ofBijective (D.receiverLabelFn g seq) ⟨D.receiverLabel_inj g seq,D.receiverLabel_surj g seq⟩

/-- Only the finite seat plan of one receiver remains: real placed
outside labels, cumulative capacities, and exact ordinary/transfer
row codes. The pivot compatibility conditions are finite combinatorial
properties proved uniformly by the packet partition lemma, never rank. -/
structure SeatPlan (c : ℕ) (g : Fin a) (I : Type*) where
  t : ℕ
  seq : Fin (t+1)≃{i:Fin a//i≠g}
  predecessor : D.next (seq 0).val=g
  nextOnPath : ∀i:Fin t,D.next (seq i.succ).val=(seq i.castSucc).val
  placed : I↪Fin r
  fixedBound : D.M g+D.M (seq 0).val≤c
  ngb : D.M g≤b
  outside : ∀v j,placed v≠fixedReceiverMarks2039 (fun i=>D.M (seq i).val) (D.receiverLabels g seq) j
  seat : I→Fin (c-(D.M g+D.M (seq 0).val))
  pref : Fin (t+1)→Fin (c-(D.M g+D.M (seq 0).val))→ℕ
  count : Fin t→Fin (c-(D.M g+D.M (seq 0).val))→ℕ
  codes : ∀i:Fin t,∀j,Fin (count i j)→D.RowCode g (seq i.succ).val (seq i.castSucc).val
  evalSeat : ∀i j w,∃v,placed v=(D.rowData c (codes i j w)).1 ∧ seat v=j
  pivotInj : ∀i j,Function.Injective (fun w=>(D.rowData c (codes i j w)).2.1.pivot)
  compatible : ∀i j w v,(D.rowData c (codes i j w)).2.1.compatible
    (D.rowData c (codes i j v)).2.1.pivot
  countNext : ∀i:Fin t,∀j,pref i.castSucc j+count i j=pref i.succ j
  init : ∀j,pref 0 j=0
  final : ∀j,pref (Fin.last t) j=b-D.M g
  cap : ∀i j,pref i j≤b-D.M g
  sizes : ∀i,b-D.M g≤D.M (seq i).val ∧ D.M (seq i).val≤b

/-- A symbolic integer seat plan automatically provides the genuine
physical receiver plan, via the actual common chart and literal
cofactor recipe. No extra analytic premise exists in this construction. -/
def SeatPlan.toPhysical {c : ℕ} {g : Fin a} {I : Type*} (U : D.SeatPlan c g I) :
    PhysicalReceiverPlan2039 (D.physicalChart c) g I := by
  refine {
    ng := D.M g
    t := U.t
    m := fun i=>D.M (U.seq i).val
    labels := D.receiverLabels g U.seq
    placed := U.placed
    fixedBound := U.fixedBound
    ngb := U.ngb
    outside := U.outside
    seat := U.seat
    pref := U.pref
    count := U.count
    d := fun i=>D.d (U.seq i.succ).val
    rows := fun i j w=>(D.rowData c (U.codes i j w)).2.1
    eval := fun i j w=>(D.rowData c (U.codes i j w)).1
    evalSeat := U.evalSeat
    pivotInj := U.pivotInj
    compatible := U.compatible
    countNext := U.countNext
    init := U.init
    final := U.final
    cap := U.cap
    sizes := U.sizes
    ownerOwn := fun z=>D.owner_mark g z
    predecessorPairs := ?_
    rowPlan := fun i j w=>(D.rowData c (U.codes i j w)).2.2
  }
  intro i j
  let x := D.mark (U.seq 0).val i
  let y := D.mark (U.seq 0).val j
  let q : D.Pair := ⟨(x,y),by unfold x y;rw [D.owner_mark,D.owner_mark]⟩
  refine ⟨q,rfl,rfl,?_⟩
  change D.next (D.owner x)=g
  unfold x
  rw [D.owner_mark]
  exact U.predecessor

/-- The exact V24 physical global conclusion from arbitrary arithmetic
owner-packet and receiver seat plans. Every geometric rank used in this
proof is constructed from the original same physical label matrices. -/
theorem grid_of_symbolic_seats (c : ℕ) {I : Fin a→Type*}
    (plans : ∀g,D.SeatPlan c g (I g)) : GridSpan a b c r :=
  PhysicalReceiverPlan2039.grid_of_physical_plans (fun g=>(plans g).toPhysical)

end
end OwnerSystem2039
#print axioms OwnerSystem2039.receiverLabel_inj
#print axioms OwnerSystem2039.receiverLabel_surj
#print axioms OwnerSystem2039.SeatPlan.toPhysical
#print axioms OwnerSystem2039.grid_of_symbolic_seats
end RectangularH3.FA2039S
