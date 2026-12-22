import StarLocalRead0411
import StarOddCoreData0338
import StarOddLocalData0338

namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

def oddX (t : Fin 11) (i : Fin 5) : ℂ := fx OddLocal.X t i
def oddY (t : Fin 11) (i : Fin 5) : ℂ := fx OddLocal.Y t i
def oddZ (t : Fin 11) (i : Fin 6) : ℂ := fx OddLocal.Z t i

def oddP : Marks 3 4 6 1 ℂ := oneFrom oddX oddY oddZ

theorem odd_core_nat_read :
    (∀ (t : Fin 6) (i : Fin 5), fx OddLocal.X (finSumFinEquiv (.inl t : Fin 6 ⊕ Fin 5)) i = fx OddCore.X t i) ∧
    (∀ (t : Fin 6) (i : Fin 3), fx OddLocal.Y (finSumFinEquiv (.inl t : Fin 6 ⊕ Fin 5)) (sumCoord 3 (.inl i)) = fx OddCore.Y t i) ∧
    (∀ (t : Fin 6) (i : Fin 4), fx OddLocal.Z (finSumFinEquiv (.inl t : Fin 6 ⊕ Fin 5)) (sumCoord 4 (.inl i)) = fx OddCore.Z t i) := by decide +kernel

theorem odd_core_row_read : ∀ i : TensorIndex 5 3 4, OddCore.row (rowId 5 3 4 i)=i := by decide +kernel

theorem odd_zero_nat :
    (∀ (t : Fin 6) (i : Fin 2), fx OddLocal.Y (finSumFinEquiv (.inl t : Fin 6 ⊕ Fin 5)) (sumCoord 3 (.inr i))=0) ∧
    (∀ (t : Fin 6) (i : Fin 2), fx OddLocal.Z (finSumFinEquiv (.inl t : Fin 6 ⊕ Fin 5)) (sumCoord 4 (.inr i))=0) := by decide +kernel

theorem odd_local_rows : ∀ i : LocRows 3 4, OddLocal.row (localRowEquiv 3 4 i) = localRowIndex i := by decide +kernel

#print axioms odd_core_nat_read
#print axioms odd_core_row_read
#print axioms odd_zero_nat
#print axioms odd_local_rows
end
end RectangularH3.StarBlocks0338
