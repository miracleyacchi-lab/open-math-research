import U2The622ActualTailPairsAreExactlyTheComplementOfThe148SelectedPhysicalCellsOfTheSingleOriginal696MarkingDec27ExactFinCastR2Exact770R3
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
open scoped BigOperators
noncomputable section
def pairOfCell(c:Fin 770):Fin 55×Fin 14:=finProdFinEquiv.symm c
def actualMarkForUnitCell(k:Fin 622):Fin 696:=⟨74+k.val,by omega⟩
def livePair(q:Fin 148):Fin 55×Fin 14:=pairOfCell (activeAt q)
def deadPair(t:Fin 622):Fin 55×Fin 14:=pairOfCell (tailAt t)
def originalSparseEval696 (k:Fin 74)(q:Fin 148):K:=
 headY (mark k) (livePair q).1*headX (mark k) (livePair q).2
theorem each_of_the_final_622_original_696_pairs_is_the_literal_product_of_its_two_coordinate_vectors_dec27
 (t:Fin 622):
 (∀i:Fin 14,headX (actualMarkForUnitCell t) i=if i=(deadPair t).2 then 1 else 0) ∧
 (∀j:Fin 55,headY (actualMarkForUnitCell t) j=if j=(deadPair t).1 then 1 else 0):=by
 have pos:¬74+t.val<74:=by omega
 have sub:74+t.val-74=t.val:=by omega
 constructor
 · intro i
   have v:((deadPair t).2).val=(digit696 originalCells (148+t.val)%770)%14:=rfl
   by_cases e:i=(deadPair t).2
   · have x: (digit696 originalCells (148+t.val)%770)%14=i.val:=by rw[e,v]
     simp [headX,sparseX,actualMarkForUnitCell,pos,sub,x,e]
   · have x: (digit696 originalCells (148+t.val)%770)%14≠i.val:=fun h=>e (Fin.ext (h.symm.trans v.symm))
     have nx:digit696 originalCells (148+t.val)%14≠i.val:=by simpa using x
     simp [headX,sparseX,actualMarkForUnitCell,pos,sub,nx,e]
 · intro j
   have v:((deadPair t).1).val=(digit696 originalCells (148+t.val)%770)/14:=rfl
   by_cases e:j=(deadPair t).1
   · have x:(digit696 originalCells (148+t.val)%770)/14=j.val:=by rw[e,v]
     simp [headY,sparseY,actualMarkForUnitCell,pos,sub,x,e]
   · have x:(digit696 originalCells (148+t.val)%770)/14≠j.val:=fun h=>e (Fin.ext (h.symm.trans v.symm))
     simp [headY,sparseY,actualMarkForUnitCell,pos,sub,x,e]

theorem every_form_in_the_true_global_kernel_of_all_696_original_marks_vanishes_at_the_622_distinct_unit_cells_and_its_remaining_equations_are_the_literal_74_by_148_live_matrix_dec27
 (F:Fin 55→Fin 14→K)
 (full:∀k:Fin 696,∑j:Fin 55,headY k j*(∑i:Fin 14,headX k i*F j i)=0):
 (∀t:Fin 622,F (deadPair t).1 (deadPair t).2=0) ∧
 (∀h:Fin 74,∑q:Fin 148,originalSparseEval696 h q*F (livePair q).1 (livePair q).2=0):=by
 classical
 have zeros(t:Fin 622):F (deadPair t).1 (deadPair t).2=0:=by
  have z:=full (actualMarkForUnitCell t)
  obtain ⟨xx,yy⟩:=each_of_the_final_622_original_696_pairs_is_the_literal_product_of_its_two_coordinate_vectors_dec27 t
  simpa [xx,yy,ite_mul] using z
 refine ⟨zeros,?_⟩
 intro h
 let T(k:Fin 55×Fin 14):K:=headY (mark h) k.1*(headX (mark h) k.2*F k.1 k.2)
 have pre:(∑z:Fin 55×Fin 14,T z)=0:=by
  rw [Fintype.sum_prod_type]
  simpa only [T,Finset.mul_sum] using full (mark h)
 let s:(Fin 148⊕Fin 622)≃(Fin 55×Fin 14):=(finSumFinEquiv.trans actualCellOrder696).trans finProdFinEquiv.symm
 have split:=s.sum_comp T
 rw [Fintype.sum_sum_type,pre] at split
 have dl(t:Fin 622):T (s (.inr t))=0:=by
   change headY (mark h) (deadPair t).1*(headX (mark h) (deadPair t).2*F (deadPair t).1 (deadPair t).2)=0
   rw [zeros,mul_zero,mul_zero]
 have il(q:Fin 148):T (s (.inl q))=headY (mark h) (livePair q).1*(headX (mark h) (livePair q).2*F (livePair q).1 (livePair q).2):=rfl
 simp only [il,dl,Finset.sum_const_zero,add_zero] at split
 simpa only [originalSparseEval696,mul_assoc] using split
end
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
