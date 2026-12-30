import FAV24GeneralTransferPlan2039
import FAV24ReceiverPlanWitness2039
import FAV24BaselineKernel2039
import FAV24ReceiverPath2039

namespace RectangularH3.FA2039S
open RectangularH3 Matrix
open scoped BigOperators

/-- A row is literally an ordinary arm at its own mark, or an actual
cofactor packet transfer with all labels retained, never a free arm. -/
inductive ActualRowPlan2039 {a b c r : ℕ} {Q P H : Type*}
    [Fintype Q] [Fintype P] [DecidableEq Q] [DecidableEq H]
    (C : PhysicalChart2039 a b c r Q P H) (g : Fin a) (ev : Fin r)
    {n s d : ℕ} (mark : Fin n → Fin r) (markNext : Fin s → Fin r)
    (R : SlotRecipe2039 n (b-s) d) : Type _
  | ordinary (pivot : Fin n) (recipeEq : R=.single pivot) (labelEq : mark pivot=ev)
  | transfer (plan : TransferRecipePlan2039 C g ev mark markNext R)

/-- Purely combinatorial actual receiver plan. Unused outside marks
are allowed. This is exactly the native plus signed V24 seat geometry:
each placed physical mark has one seat, every reverse-owner row is
one of the two literal kinds above, and each seat has distinct private
pivots and the correct cumulative occupancy. No rank is a field. -/
structure PhysicalReceiverPlan2039 {a b c r : ℕ} {Q P H : Type*}
    [Fintype Q] [Fintype P] [DecidableEq Q] [DecidableEq H]
    (C : PhysicalChart2039 a b c r Q P H) (g : Fin a) (I : Type*) where
  ng : ℕ
  t : ℕ
  m : Fin (t+1)→ℕ
  labels : (Fin ng⊕(Σi:Fin (t+1),Fin (m i)))≃Fin r
  placed : I↪Fin r
  fixedBound : ng+m 0≤c
  ngb : ng≤b
  outside : ∀v j,placed v≠fixedReceiverMarks2039 m labels j
  seat : I → Fin (c-(ng+m 0))
  pref : Fin (t+1) → Fin (c-(ng+m 0))→ℕ
  count : Fin t → Fin (c-(ng+m 0))→ℕ
  d : Fin t→ℕ
  rows : ∀i:Fin t,∀j,Fin (count i j) → SlotRecipe2039 (m i.succ) (b-m i.castSucc) (d i)
  eval : ∀i:Fin t,∀j,Fin (count i j) → Fin r
  evalSeat : ∀i j u,∃v,placed v=eval i j u ∧ seat v=j
  pivotInj : ∀i j,Function.Injective (fun v=>(rows i j v).pivot)
  compatible : ∀i j v v',(rows i j v).compatible (rows i j v').pivot
  countNext : ∀i:Fin t,∀j,pref i.castSucc j+count i j=pref i.succ j
  init : ∀j,pref 0 j=0
  final : ∀j,pref (Fin.last t) j=b-ng
  cap : ∀i:Fin (t+1),∀j,pref i j≤b-ng
  sizes : ∀i,b-ng≤m i ∧ m i≤b
  ownerOwn : ∀i,C.owner (labels (.inl i))=g
  predecessorPairs : ∀i j:Fin (m 0),∃q:Q,
    C.l q=labels (.inr ⟨0,i⟩) ∧
    C.u q=labels (.inr ⟨0,j⟩) ∧
    C.next (C.owner (C.l q))=g
  rowPlan : ∀i j w,ActualRowPlan2039 C g (eval i j w)
    (fun u=>labels (.inr ⟨i.succ,u⟩))
    (fun u=>labels (.inr ⟨i.castSucc,u⟩)) (rows i j w)

namespace PhysicalReceiverPlan2039
noncomputable section
variable {a b c r : ℕ} {Q P H : Type*} [Fintype Q] [Fintype P]
  [DecidableEq Q] [DecidableEq H]
variable {C : PhysicalChart2039 a b c r Q P H} {g : Fin a} {I : Type*}

/-- The same-genuine-label plan gives a surjective actual receiver;
every rank premise is proved by the shared actual reverse path here. -/
theorem receiverFilled (D : PhysicalReceiverPlan2039 C g I) :
    ∃Y : Fin r → Fin b → ℂ,∃Z : Fin r → Fin c → ℂ,
      Function.Surjective (receiverBlock2039 (C.mat Y Z) C.tags g).mulVec := by
  classical
  obtain ⟨Y,Z,P',Q',X,F,hP,hQ,seq,hF,hRaw,hMark,hSeat⟩ :=
    receiver_plan_witness2039 D.m D.labels D.placed (b-D.ng) rfl
      (c-(D.ng+D.m 0)) rfl D.fixedBound D.ngb D.outside D.seat
      D.pref D.count D.d D.rows D.eval D.evalSeat D.pivotInj D.compatible
      D.countNext D.init D.cap D.sizes
  have hPcast : P'.submatrix id (Fin.cast rfl)=P' := by ext; rfl
  have hQcast : Q'.submatrix id (Fin.cast rfl)=Q' := by ext; rfl
  rw [hPcast] at hP
  rw [hQcast] at hQ
  let T := C.mat Y Z
  have ownY : ∀i w,Packet.box (Packet.axis g) (ownRowsAt2039 D.m D.labels Y i) w∈T.mulVecLin.range := by
    intro i w
    have h := physicalOwnY2039 C.owner C.next C.l C.u Y Z C.lead C.source C.basis C.src C.q0 C.qs
      (D.labels (.inl i)) w
    rw [D.ownerOwn i] at h
    exact h
  let Zg : Matrix (Fin D.ng) (Fin c) ℂ := fun i=>Z (D.labels (.inl i))
  let Zp : Matrix (Fin (D.m 0)) (Fin c) ℂ := fun i=>Z (D.labels (.inr ⟨0,i⟩))
  have ownZ : ∀i v,Packet.box (Packet.axis g) v (Zg i)∈T.mulVecLin.range := by
    intro i v
    have h := physicalOwnZ2039 C.owner C.next C.l C.u Y Z C.lead C.source C.basis C.src C.q0 C.qs
      (D.labels (.inl i)) v
    rw [D.ownerOwn i] at h
    exact h
  have pred : ∀i j,Packet.box (Packet.axis g) ((X 0).Y i) (Zp j)∈T.mulVecLin.range := by
    intro i j
    obtain ⟨q,hl,hu,hg⟩ := D.predecessorPairs i j
    have h := physicalNextBox2039 C.owner C.next C.l C.u Y Z C.lead
      C.source C.basis C.src C.q0 C.qs q
    rw [hg,hl,hu] at h
    rw [seq 0]
    exact h
  have hZ : (fun i j=>Z (fixedReceiverMarks2039 D.m D.labels i) j) =
      (fun i j=>Sum.elim (fun t=>Zg t j) (fun t=>Zp t j) (finSumFinEquiv.symm i)) := by
    funext i j
    change Z (Sum.elim (fun x=>D.labels (.inl x))
      (fun x=>D.labels (.inr ⟨0,x⟩)) (finSumFinEquiv.symm i)) j = _
    have read (x : Fin D.ng⊕Fin (D.m 0)) :
        Z (Sum.elim (fun y=>D.labels (.inl y))
          (fun y=>D.labels (.inr ⟨0,y⟩)) x) j =
          Sum.elim (fun y=>Zg y j) (fun y=>Zp y j) x := by
      cases x <;> rfl
    exact read (finSumFinEquiv.symm i)
  rw [hZ] at hQ
  obtain ⟨killY,killZ⟩ := baseline_kernels2039 T.mulVecLin.range g
    (ownRowsAt2039 D.m D.labels Y) (X 0).Y Zg Zp P' Q' hP hQ
    (X 0).far (D.sizes 0).1 ownY ownZ pred
  let new (i : Fin D.t) (j : Fin (c-(D.ng+D.m 0))) :=
    slotMatrix2039 ((X i.succ).Y*F i) (D.rows i j)*(X i.succ).Y
  have newActual (i : Fin D.t) (j : Fin (c-(D.ng+D.m 0))) (w : Fin (D.count i j)) :
      Packet.box (Packet.axis g) (new i j w) (Z (D.eval i j w))∈T.mulVecLin.range := by
    cases D.rowPlan i j w with
    | ordinary pivot req eq =>
      have read : new i j w=(X i.succ).Y pivot := by
        funext v
        unfold new
        rw [Matrix.mul_apply]
        change (∑x,(D.rows i j w).row ((X i.succ).Y*F i) x*(X i.succ).Y x v)=_
        rw [req]
        simp [SlotRecipe2039.row,ite_mul,eq_comm]
      rw [read,seq i.succ]
      change Packet.box (Packet.axis g) (Y (D.labels (.inr ⟨i.succ,pivot⟩)))
        (Z (D.eval i j w))∈T.mulVecLin.range
      change D.labels (.inr ⟨i.succ,pivot⟩)=D.eval i j w at eq
      rw [eq]
      exact physicalOrdinary2039 C.owner C.next C.l C.u Y Z C.lead
        C.source C.basis C.src C.q0 C.qs (D.eval i j w) g
    | transfer plan =>
      have hU : (X i.succ).Y=Matrix.of (fun u v=>Y (D.labels (.inr ⟨i.succ,u⟩)) v) := seq i.succ
      have hV : (X i.castSucc).Y=Matrix.of (fun u v=>Y (D.labels (.inr ⟨i.castSucc,u⟩)) v) := seq i.castSucc
      have quot := (hF i).1
      have ur := (X i.castSucc).rawRank
      have sp := (hF i).2
      rw [hV] at quot ur
      rw [hU] at sp
      have box := plan.physical_box Y Z (F i) quot ur sp
      unfold new
      change Packet.box (Packet.axis g)
        (Matrix.vecMul ((D.rows i j w).row ((X i.succ).Y*F i)) (X i.succ).Y)
          (Z (D.eval i j w))∈T.mulVecLin.range
      rw [hU]
      exact box
  exact ⟨Y,Z,receiver_of_actual_path2039 T C.tags g (C.support Y Z)
    P' Q' Z killY killZ hQ.lifted D.m D.pref D.count X new D.eval D.countNext hRaw hMark
    D.init D.final newActual hSeat⟩

/-- Any complete native or signed finite physical plan, for every
receiver of this single literal chart, gives the unconditional tensor
GridSpan for that shape. No supplied witness remains in the conclusion. -/
theorem grid_of_physical_plans {I : Fin a → Type*}
    (plans : ∀g,PhysicalReceiverPlan2039 C g (I g)) : GridSpan a b c r :=
  C.grid_of_receiver_fills (fun g=>(plans g).receiverFilled)

end
end PhysicalReceiverPlan2039

#print axioms PhysicalReceiverPlan2039.receiverFilled
#print axioms PhysicalReceiverPlan2039.grid_of_physical_plans
end RectangularH3.FA2039S
