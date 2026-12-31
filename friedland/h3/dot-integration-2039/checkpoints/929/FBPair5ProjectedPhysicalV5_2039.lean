import FBPair5ActualSourceV4_2039
import FBProjectedRankOne
import FBCoordinateReceiverQuotientV3
import Mathlib.Tactic.FinCases

/- Literal physical projected columns for hard pair5. No arbitrary normals:
   71 ordinary labels, 18 true marked-row×color private arms, and 2 true
   tail×marked-column0 private arms, each actual owner and source cell. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section
variable {K:Type*} [Field K]

abbrev Pair5Directions := Pair5Rows⊕((Fin 3×Fin 6)⊕Bool)

def pair5ReceiverSelect:Fin 6↪Fin 25:=Fin.castLEEmb (by decide)
def pair5ExtraGroup:Bool→Pair5Targets
  | false=>.inl 4
  | true=>.inr (.inl 4)

def pair5ExtraA:Bool→Fin 25
  | false=>6
  | true=>7

noncomputable def pair5DirV:Pair5Directions→Pair5Rows→K:=by
  classical
  exact fun
    | .inl x,l=>if l=x then 1 else 0
    | .inr (.inl ci),l=>pair5X l (Fin.castLEEmb (by decide:6≤25) ci.2)*pair5Y l ⟨ci.1.val+1,by omega⟩
    | .inr (.inr z),l=>pair5X l (pair5ExtraA z)*pair5Y l 0
noncomputable def pair5DirW:Pair5Directions→Fin 25→K
  | .inl x,a=>pair5X x a
  | .inr (.inl ci),a=>if a=Fin.castLEEmb (by decide:6≤25) ci.2 then 1 else 0
  | .inr (.inr _),a=>if a=0 then 1 else 0

/-- Every group has exactly one class containing a given marked coordinate.
    The group sum of actual X_mark values is one. -/
theorem pair5_indicator_sum (g:Fin 5) (i:Fin 6):
    (∑j:Pair5Nonbase g⊕Unit,(if pair5Rep g i=(actualClassSplit (pair5BaseClass g) j).val then (1:K) else 0))=1 := by
  classical
  rw [Equiv.sum_comp (actualClassSplit (pair5BaseClass g))
    (fun p:Pair5Class g=>if pair5Rep g i=p.val then (1:K) else 0)]
  let p:Pair5Class g:=⟨pair5Rep g i,pair5_rep_idem g i⟩
  rw [Finset.sum_eq_single p]
  · simp [p]
  · intro j _ hj
    have ne:pair5Rep g i≠j.val:=fun h=>hj (Subtype.ext h.symm)
    simp [ne]
  · simp

theorem pair5_third_indicator_sum (g:Fin 4) (i:Fin 6):
    (∑j:Pair5ThirdNonbase g⊕Unit,(if pair5ThirdRep g i=(actualClassSplit (pair5ThirdBaseClass g) j).val then (1:K) else 0))=1 := by
  classical
  rw [Equiv.sum_comp (actualClassSplit (pair5ThirdBaseClass g))
    (fun p:Pair5ThirdClass g=>if pair5ThirdRep g i=p.val then (1:K) else 0)]
  let p:Pair5ThirdClass g:=⟨pair5ThirdRep g i,pair5_third_rep_idem g i⟩
  rw [Finset.sum_eq_single p]
  · simp [p]
  · intro j _ hj
    have ne:pair5ThirdRep g i≠j.val:=fun h=>hj (Subtype.ext h.symm)
    simp [ne]
  · simp

/-- Explicit actual group sum of a source vector, in each of the three
    separate physical colors. -/
theorem pair5_groupSum1 (v:Pair5Rows→K) (g:Fin 5):
    (pair5J (K:=K)).mulVec v (.inl g)=∑l:Pair5Nonbase g⊕Unit,v (.inl ⟨g,l⟩) := by
  classical
  rw [pair5J,physicalDirectSum_left,varGroupJ_eval,Fintype.sum_sum_type]
  simp [varGroupBase]

theorem pair5_groupSum2 (v:Pair5Rows→K) (g:Fin 5):
    (pair5J (K:=K)).mulVec v (.inr (.inl g))=∑l:Pair5Nonbase g⊕Unit,v (.inr (.inl ⟨g,l⟩)) := by
  classical
  rw [pair5J,physicalDirectSum_right,physicalDirectSum_left,varGroupJ_eval,Fintype.sum_sum_type]
  simp [varGroupBase]

theorem pair5_groupSum3 (v:Pair5Rows→K) (g:Fin 4):
    (pair5J (K:=K)).mulVec v (.inr (.inr g))=∑l:Pair5ThirdNonbase g⊕Unit,v (.inr (.inr ⟨g,l⟩)) := by
  classical
  rw [pair5J,physicalDirectSum_right,physicalDirectSum_right,varGroupJ_eval,Fintype.sum_sum_type]
  simp [varGroupBase]

/-- Ordinary B velocity is exactly its actual row-group δ. -/
theorem pair5_J_ord (l:Pair5Rows) (g:Pair5Targets):
    (pair5J (K:=K)).mulVec (pair5DirV (.inl l)) g=if g=pair5RowGroup l then 1 else 0 := by
  classical
  change (∑o:Pair5Rows,pair5J g o*(if o=l then 1 else 0))=_
  rw [Finset.sum_eq_single l]
  · simp [pair5J_read]
  · intro o _ h;simp [h]
  · simp

/-- Each actual marked-row×color source private cell gives a common group
    scalar one exactly in that physical color. No shared cell is moved. -/
theorem pair5_J_private (c:Fin 3) (i:Fin 6) (g:Pair5Targets):
    (pair5J (K:=K)).mulVec (pair5DirV (.inr (.inl (c,i)))) g=
      if pair5TargetColor g=c then 1 else 0 := by
  classical
  rcases g with g|(g|g)
  · rw [pair5_groupSum1]
    fin_cases c <;> simp [pair5DirV,pair5X,pair5XMark,pair5Y,pair5RowColor,pair5TargetColor,
      pair5ReadClass]
    simpa using (pair5_indicator_sum (K:=K) g i)
  · rw [pair5_groupSum2]
    fin_cases c <;> simp [pair5DirV,pair5X,pair5XMark,pair5Y,pair5RowColor,pair5TargetColor,
      pair5ReadClass]
    simpa using (pair5_indicator_sum (K:=K) g i)
  · rw [pair5_groupSum3]
    fin_cases c <;> simp [pair5DirV,pair5X,pair5XMark,pair5Y,pair5RowColor,pair5TargetColor,
      pair5ReadThirdClass]
    simpa using (pair5_third_indicator_sum (K:=K) g i)

/-- The two additional private cells isolate separate true group5 labels. -/
theorem pair5_J_extra (b:Bool) (g:Pair5Targets):
    (pair5J (K:=K)).mulVec (pair5DirV (.inr (.inr b))) g=
      if g=pair5ExtraGroup b then 1 else 0 := by
  classical
  cases b
  · have h:pair5DirV (K:=K) (.inr (.inr false))=pair5DirV (.inl pair5Label1):=by
      funext l
      exact pair5_extra0_actual l
    rw [h,pair5_J_ord]
    rfl
  · have h:pair5DirV (K:=K) (.inr (.inr true))=pair5DirV (.inl pair5Label2):=by
      funext l
      exact pair5_extra1_actual l
    rw [h,pair5_J_ord]
    rfl

theorem pair5_F_ord (l:Pair5Rows) (i:Fin 6):
    (receiverSelect (K:=K) pair5ReceiverSelect).mulVec (pair5DirW (.inl l)) i=pair5XMark l i := by
  classical
  rw [receiverSelect_mulVec]
  simp [pair5DirW,pair5X,pair5ReceiverSelect]

theorem pair5_F_private (c:Fin 3) (i j:Fin 6):
    (receiverSelect (K:=K) pair5ReceiverSelect).mulVec (pair5DirW (.inr (.inl (c,i)))) j=
      if j=i then 1 else 0 := by
  classical
  rw [receiverSelect_mulVec]
  by_cases h:j=i <;> simp [pair5DirW,pair5ReceiverSelect,h,Fin.ext_iff]
  exact fun e=>h (Fin.ext e)

theorem pair5_F_extra (b:Bool) (i:Fin 6):
    (receiverSelect (K:=K) pair5ReceiverSelect).mulVec (pair5DirW (.inr (.inr b))) i=
      if i=0 then 1 else 0 := by
  classical
  rw [receiverSelect_mulVec]
  by_cases h:i=0 <;> simp [pair5DirW,pair5ReceiverSelect,h,Fin.ext_iff]

/-- Actual selected projected column readback. The one owner0 extra is
    always on its original row coordinate, and the shared cells are absent
    from this direction family. -/
theorem pair5_projected_column (h:Pair5Directions) (g:Pair5Targets) (i:Fin 6):
    (pair5J (K:=K)*outer (pair5DirV (K:=K) h) (pair5DirW (K:=K) h)*(receiverSelect (K:=K) pair5ReceiverSelect).transpose) g i=
    match h with
    | .inl l=>(if g=pair5RowGroup l then (1:K) else 0)*pair5XMark (K:=K) l i
    | .inr (.inl ci)=>(if pair5TargetColor g=ci.1 then (1:K) else 0)*(if i=ci.2 then (1:K) else 0)
    | .inr (.inr b)=>(if g=pair5ExtraGroup b then (1:K) else 0)*(if i=0 then (1:K) else 0) := by
  classical
  rw [projected_outer]
  rcases h with l|(⟨c,j⟩|b)
  · rw [pair5_J_ord,pair5_F_ord]
  · rw [pair5_J_private,pair5_F_private]
  · rw [pair5_J_extra,pair5_F_extra]

#print axioms pair5_indicator_sum
#print axioms pair5_third_indicator_sum
#print axioms pair5_groupSum1
#print axioms pair5_groupSum2
#print axioms pair5_groupSum3
#print axioms pair5_J_ord
#print axioms pair5_J_private
#print axioms pair5_J_extra
#print axioms pair5_F_ord
#print axioms pair5_F_private
#print axioms pair5_F_extra
#print axioms pair5_projected_column
end
end RectangularH3.FBOriginalV24
