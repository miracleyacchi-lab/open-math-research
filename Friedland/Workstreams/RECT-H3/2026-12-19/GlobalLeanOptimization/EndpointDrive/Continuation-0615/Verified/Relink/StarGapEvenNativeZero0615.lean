import StarLocalRead0411
import StarGapEvenMarks0615

namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem gap_even_zero_nat :
    (∀ (t : Fin 24) (i : Fin 2), fx gap_evenNativeY (finSumFinEquiv (.inl t : Fin 24 ⊕ Fin 5)) (sumCoord 10 (.inr i))=0) ∧
    (∀ (t : Fin 24) (i : Fin 2), fx gap_evenNativeZ (finSumFinEquiv (.inl t : Fin 24 ⊕ Fin 5)) (sumCoord 12 (.inr i))=0) := by decide +kernel


#print axioms gap_even_zero_nat

end
end RectangularH3.StarBlocks0338
