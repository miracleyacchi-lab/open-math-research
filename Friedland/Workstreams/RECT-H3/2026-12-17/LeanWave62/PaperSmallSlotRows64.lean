import PaperSmallSlotPartial63
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators
namespace RectangularH3.Paper.SmallSeam
abbrev Moves := Fin 20 → SlotC
def moveLabel (j : Fin 20) : Fin 26 := Fin.natAdd 6 j
noncomputable def chosenCore (j : Fin 20) : CoreC := Pi.single (moveLabel j) 1
noncomputable def seedPoint (j : Fin 20) : SpaceC := seedFrame (chosenCore j,0)
def coordX (j : Fin 20) (r : Nat) : ℂ := x (moveLabel j).val r
def coordY (j : Fin 20) (r : Nat) : ℂ := y (moveLabel j).val r
def dx (v : SlotC) (r : Nat) : ℂ :=
  ∑ i : Fin 5, if r=i.val+1 then v (Fin.castAdd 5 i) else 0
def dy (v : SlotC) (r : Nat) : ℂ :=
  ∑ i : Fin 5, if r=i.val+1 then v (Fin.natAdd 5 i) else 0
def crossTerm (v : SlotC) : SpaceC :=
  fun k => dx v ((idx k).val/6)*dy v ((idx k).val%6)
noncomputable def moveDirection (j : Fin 20) (v : SlotC) : SpaceC :=
  directionFrame (moveLabel j) (0,v)
noncomputable def movedPoint (j : Fin 20) (v : SlotC) : SpaceC :=
  seedPoint j+moveDirection j v+crossTerm v
theorem seedPoint_coords (j : Fin 20) : seedFrame.symm (seedPoint j)=(chosenCore j,0) := by
  simp [seedPoint]
theorem seedPoint_pure (j : Fin 20) (k : JS) :
    seedPoint j k=coordX j ((idx k).val/6)*coordY j ((idx k).val%6) := by
  rw [seedPoint,seedFrame,pairFrame_apply]
  have h : Sum.elim (chosenCore j) (0 : SlotC) = Pi.single (Sum.inl (moveLabel j)) 1 := by
    funext i
    rcases i with i|i <;> simp [chosenCore,Pi.single_apply]
  rw [h,Matrix.single_one_vecMul]
  have hi : (idx (Sum.inl (moveLabel j))).val=(moveLabel j).val := rfl
  simp [rawBasis,rawBase36,coordX,coordY,hi]
private theorem headRow (j : Fin 20) (i : Fin 5) (k : JS) :
    ((rawTest (moveLabel j)).map (Int.castRingHom ℂ)) (Sum.inr (Fin.castAdd 5 i)) k =
    if (idx k).val/6=i.val+1 then coordY j ((idx k).val%6) else 0 := by
  have hix : (idx (Sum.inr (Fin.castAdd 5 i))).val=26+i.val := rfl
  have hnot : ¬26+i.val<26 := by omega
  have hsub : 26+i.val-26=i.val := by omega
  have hp : ¬(moveLabel j).val<6 := by change ¬6+j.val<6;omega
  simp [rawTest,rawTest36,hix,hnot,hsub,directionEntry,i.isLt,pivot,hp,omitPivot,coordY]
private theorem tailRow (j : Fin 20) (i : Fin 5) (k : JS) :
    ((rawTest (moveLabel j)).map (Int.castRingHom ℂ)) (Sum.inr (Fin.natAdd 5 i)) k =
    if (idx k).val%6=i.val+1 then coordX j ((idx k).val/6) else 0 := by
  have hix : (idx (Sum.inr (Fin.natAdd 5 i))).val=26+(5+i.val) := rfl
  have hnot : ¬26+(5+i.val)<26 := by omega
  have hsub : 26+(5+i.val)-26=5+i.val := by omega
  have hm : ¬5+i.val<5 := by omega
  have he : 5+i.val-5=i.val := by omega
  have hp : ¬(moveLabel j).val<6 := by change ¬6+j.val<6;omega
  simp only [Matrix.map_apply, Int.coe_castRingHom, rawTest, Matrix.submatrix_apply, rawTest36]
  rw [if_neg (show ¬(idx (Sum.inr (Fin.natAdd 5 i))).val < 26 by rw [hix]; exact hnot)]
  rw [hix,hsub]
  simp [directionEntry,hm,he,pivot,hp,omitPivot,coordX]
theorem direction_pure_diff (j : Fin 20) (v : SlotC) (k : JS) :
    moveDirection j v k =
      dx v ((idx k).val/6)*coordY j ((idx k).val%6) +
      coordX j ((idx k).val/6)*dy v ((idx k).val%6) := by
  rw [moveDirection,directionFrame,pairFrame_apply]
  change (∑ w : JS, Sum.elim (0 : CoreC) v w *
    ((rawTest (moveLabel j)).map (Int.castRingHom ℂ)) w k) = _
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add]
  rw [Fin.sum_univ_add (a:=5) (b:=5),dx,dy,Finset.sum_mul,Finset.mul_sum]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro i _
    rw [headRow]
    by_cases hh : (idx k).val/6=i.val+1 <;> simp [hh]
  · apply Finset.sum_congr rfl
    intro i _
    rw [tailRow]
    by_cases hh : (idx k).val%6=i.val+1 <;> simp [hh,mul_comm]
theorem movedPoint_pure (j : Fin 20) (v : SlotC) (k : JS) :
    movedPoint j v k =
      (coordX j ((idx k).val/6)+dx v ((idx k).val/6))*
      (coordY j ((idx k).val%6)+dy v ((idx k).val%6)) := by
  change seedPoint j k+moveDirection j v k+crossTerm v k=_
  rw [seedPoint_pure,direction_pure_diff]
  unfold crossTerm
  ring
#print axioms movedPoint_pure
end RectangularH3.Paper.SmallSeam
