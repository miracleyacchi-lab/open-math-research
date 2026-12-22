import StarLocalRead0411
import StarGapTwoMarks0534

namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem gap_two_zero_nat :
    (∀ (t : Fin 12) (i : Fin 2), fx gap_twoNativeY (finSumFinEquiv (.inl t : Fin 12 ⊕ Fin 5)) (sumCoord 5 (.inr i))=0) ∧
    (∀ (t : Fin 12) (i : Fin 2), fx gap_twoNativeZ (finSumFinEquiv (.inl t : Fin 12 ⊕ Fin 5)) (sumCoord 7 (.inr i))=0) := by decide +kernel


#print axioms gap_two_zero_nat

end
end RectangularH3.StarBlocks0338
