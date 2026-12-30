import FA1335RecipeMatch2039
import FA1335ReceiverMarks2039
import FA1335OrdinaryLabels2039
import FAV24BaselineKernel2039
import FAV24ReceiverPath2039

namespace RectangularH3.FAActual13352039
open RectangularH3.FA2039S RectangularH3 Matrix
open FAHall2039.FAFullPacket1335 (M K ell prev Owner ownerLabel)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
noncomputable section

/-- Exact equal-dimension quotient cast. No independent quotient or
additional rank condition is introduced. -/
theorem baseline_kernels_cast2039 {ng np k' ell' : ℕ}
    (S : Submodule ℂ (Packet.Ambient a b c)) (g : Fin a)
    (U : Matrix (Fin ng) (Fin b) ℂ) (V : Matrix (Fin np) (Fin b) ℂ)
    (Zg : Matrix (Fin ng) (Fin c) ℂ) (Zp : Matrix (Fin np) (Fin c) ℂ)
    (P : Matrix (Fin b) (Fin k') ℂ) (Q : Matrix (Fin c) (Fin ell') ℂ)
    (hk' : k'=b-ng) (hell' : ell'=c-(ng+np))
    (hP : Packet.QuotientSplit U (P.submatrix id (Fin.cast hk'.symm)))
    (hQ : Packet.QuotientSplit
      (fun i j=>Sum.elim (fun t=>Zg t j) (fun t=>Zp t j) (finSumFinEquiv.symm i))
      (Q.submatrix id (Fin.cast hell'.symm)))
    (far : Packet.farRank (V*P)) (hk : b-ng≤np)
    (ownY : ∀i w,Packet.box (Packet.axis g) (U i) w∈S)
    (ownZ : ∀i v,Packet.box (Packet.axis g) v (Zg i)∈S)
    (pred : ∀i j,Packet.box (Packet.axis g) (V i) (Zp j)∈S) :
    (∀ v,Matrix.vecMul v P=0→∀w,Packet.box (Packet.axis g) v w∈S) ∧
    (∀ w,Matrix.vecMul w Q=0→∀v,Packet.box (Packet.axis g) v w∈S) ∧
    (∃ L : Matrix (Fin ell') (Fin c) ℂ,L*Q=1) := by
  subst k' ell'
  have hp : P.submatrix id (Fin.cast rfl)=P := by ext; rfl
  have hq : Q.submatrix id (Fin.cast rfl)=Q := by ext; rfl
  rw [hp] at hP
  rw [hq] at hQ
  obtain ⟨hY,hZ⟩:=baseline_kernels2039 S g U V Zg Zp P Q hP hQ far hk ownY ownZ pred
  exact ⟨hY,hZ,hQ.lifted⟩

theorem labelFn_owner (g : Owner) (i : Fin (M g)) : labelFn g (.inl i)=ownerLabel ⟨g,i⟩ := rfl
theorem labelFn_reverse (g : Owner) (i : Fin 12) (v : Fin (m g i)) :
    labelFn g (.inr ⟨i,v⟩)=ownerLabel ⟨reverseTag g i,v⟩ := rfl

/-- Exact dependent label transport when the physical owner is equal. -/
theorem sigma_label_cast2039 {i j : Owner} (h : i=j) (v : Fin (M i)) :
    (⟨i,v⟩ : Σ i:Owner,Fin (M i))=⟨j,Fin.cast (congrArg M h) v⟩ := by
  subst j
  rfl

/-- All actual boxes of one receiver specialization of the original
13×13×35 tensor chart, with exactly its planned 101 physical marks.
No arbitrary row-rank hypothesis; the rank uses the actual reverse-owner
step, literal cofactor transfers, and same physical quotient kernels. -/
theorem actualReceiverFull (g : Owner) :
    ∃Y : Fin r → Fin b → ℂ,∃Z : Fin r → Fin c → ℂ,
      Function.Surjective (receiverBlock2039 (actualT Y Z)
        (physicalColumnOwner2039 (b:=b) (c:=c) owner next l dest) g).mulVec := by
  classical
  let lab := labels g
  obtain ⟨hk,hell,hfixed,hM⟩ := receiverDims g
  obtain ⟨Y,Z,P,Q,X,F,hP,hQ,seq,hF,hRaw,hMark,hSeat⟩ :=
    receiver_plan_witness2039 (m g) lab (placed g) (K g) hk (ell g) hell hfixed hM
      (placedOutside g) (seatMap g) (pref g) (n g) (dk g) (rows g) (rowEval g)
      (evalSeat g) (rowPivotInj g) (rowCompatible g) (count_next g) (pref_init g)
      (pref_cap g) (m_sizes g)
  let T := actualT Y Z
  let tag := physicalColumnOwner2039 (b:=b) (c:=c) owner next l dest
  have support : ∀i j col,tag col≠i → T (i,j) col=0 := by
    apply physicalMatrix_support2039
    intro i q p hi h
    exact actualIsolated p q h i hi
  have ownY : ∀i w,Packet.box (Packet.axis g) (ownRowsAt2039 (m g) lab Y i) w∈T.mulVecLin.range := by
    intro i w
    have h := physicalOwnY2039 owner next l u Y Z actualL source basis src q0 qs
      (ownerLabel ⟨g,i⟩) w
    rw [localOwnerCorrect g i] at h
    exact h
  let Zg : Matrix (Fin (M g)) (Fin c) ℂ := fun i=>Z (ownerLabel ⟨g,i⟩)
  let Zp : Matrix (Fin (m g 0)) (Fin c) ℂ := fun i=>Z (ownerLabel ⟨reverseTag g 0,i⟩)
  have ownZ : ∀i v,Packet.box (Packet.axis g) v (Zg i)∈T.mulVecLin.range := by
    intro i v
    have h := physicalOwnZ2039 owner next l u Y Z actualL source basis src q0 qs
      (ownerLabel ⟨g,i⟩) v
    rw [localOwnerCorrect g i] at h
    exact h
  have pred : ∀i j,Packet.box (Packet.axis g) ((X 0).Y i) (Zp j)∈T.mulVecLin.range := by
    intro i j
    let x := ownerLabel ⟨reverseTag g 0,i⟩
    let y := ownerLabel ⟨reverseTag g 0,j⟩
    have hx : owner x=reverseTag g 0 := localOwnerCorrect (reverseTag g 0) i
    have hy : owner y=reverseTag g 0 := localOwnerCorrect (reverseTag g 0) j
    let q : Pair := ⟨(x,y),hx.trans hy.symm⟩
    have h := physicalNextBox2039 owner next l u Y Z actualL source basis src q0 qs q
    have hn : next (owner (l q))=g :=
      (congrArg next hx).trans (reverseOwner_first2039 (a:=a) (by decide) g)
    rw [hn] at h
    rw [seq 0]
    exact h
  have hZ : (fun i j=>Z (fixedReceiverMarks2039 (m g) lab i) j) =
      (fun i j=>Sum.elim (fun t=>Zg t j) (fun t=>Zp t j) (finSumFinEquiv.symm i)) := by
    funext i j
    change Z (Sum.elim (fun x=>lab (.inl x))
      (fun x=>lab (.inr ⟨0,x⟩)) (finSumFinEquiv.symm i)) j=_
    have read (x : Fin (M g)⊕Fin (m g 0)) :
        Z (Sum.elim (fun x=>lab (.inl x)) (fun x=>lab (.inr ⟨0,x⟩)) x) j =
          Sum.elim (fun t=>Zg t j) (fun t=>Zp t j) x := by
      cases x <;> rfl
    exact read (finSumFinEquiv.symm i)
  rw [hZ] at hQ
  obtain ⟨killY,killZ,split⟩ := baseline_kernels_cast2039 T.mulVecLin.range g
    (ownRowsAt2039 (m g) lab Y) (X 0).Y Zg Zp P Q hk hell hP hQ (X 0).far
    (by rw [←hk];exact (m_sizes g 0).1) ownY ownZ pred
  let new (i : Fin 11) (j : Fin (ell g)) :=
    slotMatrix2039 ((X i.succ).Y*F i) (rows g i j)*(X i.succ).Y
  have newActual (i : Fin 11) (j : Fin (ell g)) (w : Fin (n g i j)) :
      Packet.box (Packet.axis g) (new i j w) (Z (rowEval g i j w))∈T.mulVecLin.range := by
    by_cases h : rowTransferNat g i j w=0
    · have read : new i j w=(X i.succ).Y (rowPivot g i j w) := by
        funext v
        unfold new
        rw [Matrix.mul_apply]
        change (∑x,(rows g i j w).row ((X i.succ).Y*F i) x*(X i.succ).Y x v)=_
        simp [rows,h,SlotRecipe2039.row,ite_mul]
      rw [read,seq i.succ]
      have eq : ownerLabel ⟨reverseTag g i.succ,rowPivot g i j w⟩=rowEval g i j w :=
        ordinaryLabel g i j w h
      have h' := physicalOrdinary2039 owner next l u Y Z actualL source basis src q0 qs
        (rowEval g i j w) g
      change Packet.box (Packet.axis g)
        (Y (ownerLabel ⟨reverseTag g i.succ,rowPivot g i j w⟩))
        (Z (rowEval g i j w))∈T.mulVecLin.range
      rw [eq]
      exact h'
    · let p := transferIdx g i j w h
      have hn := rowN_eq g i j w h
      have hs := rowS_eq g i j w h
      have hd := rowD_eq g i j w h
      have hU (u : Fin (m g i.succ)) :
          (X i.succ).Y u=sourceRows p Y (Fin.cast hn u) := by
        rw [seq i.succ]
        change Y (ownerLabel ⟨reverseTag g i.succ,u⟩)=Y (ownerLabel ⟨physOwner p,Fin.cast hn u⟩)
        have eq : (⟨reverseTag g i.succ,u⟩ : Σ i:Owner,Fin (M i)) =
            ⟨physOwner p,Fin.cast hn u⟩ :=
          sigma_label_cast2039 (rowTransferOwner g i j w h) u
        rw [eq]
      have hV (u : Fin (m g i.castSucc)) :
          (X i.castSucc).Y u=nextRows p Y (Fin.cast hs u) := by
        rw [seq i.castSucc]
        change Y (ownerLabel ⟨reverseTag g i.castSucc,u⟩)=Y (ownerLabel ⟨next (physOwner p),Fin.cast hs u⟩)
        have ho : reverseTag g i.castSucc=next (physOwner p) := by
          rw [←next_tag g i,rowTransferOwner g i j w h]
        have eq : (⟨reverseTag g i.castSucc,u⟩ : Σ i:Owner,Fin (M i)) =
            ⟨next (physOwner p),Fin.cast hs u⟩ := sigma_label_cast2039 ho u
        rw [eq]
      have hb := actualTransferBoxReindexed p hn hs hd Y Z
        (X i.succ).Y (X i.castSucc).Y (F i) hU hV (hF i).1 (X i.castSucc).rawRank (hF i).2
        (rows g i j w) (rowRecipeMatch g i j w h)
      rw [rowTransferDest g i j w h,←rowTransferEval g i j w h] at hb
      exact hb
  refine ⟨Y,Z,receiver_of_actual_path2039 T tag g support P Q Z killY killZ split
    (m g) (pref g) (n g) X new (rowEval g) (count_next g) hRaw hMark
    (pref_init g) (pref_final g) newActual hSeat⟩

#print axioms actualReceiverFull
end
end RectangularH3.FAActual13352039
