import StarLocalRead0411
import StarEvenMarks0450

namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem even_zero_nat :
    (∀ (t : Fin 18) (i : Fin 2), fx evenNativeY (finSumFinEquiv (.inl t : Fin 18 ⊕ Fin 5)) (sumCoord 8 (.inr i))=0) ∧
    (∀ (t : Fin 18) (i : Fin 2), fx evenNativeZ (finSumFinEquiv (.inl t : Fin 18 ⊕ Fin 5)) (sumCoord 9 (.inr i))=0) := by decide +kernel


#print axioms even_zero_nat

end
end RectangularH3.StarBlocks0338
