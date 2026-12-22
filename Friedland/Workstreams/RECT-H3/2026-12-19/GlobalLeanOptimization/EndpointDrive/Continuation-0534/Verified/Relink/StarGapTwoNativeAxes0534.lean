import StarLocalRead0411
import StarGapTwoCoreData0534
import StarGapTwoMarks0534

namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem gap_two_X_word (t : Fin 12) : gap_twoNativeX.at t=GapTwoCore.X.at t := by
  revert t
  decide +kernel

theorem gap_two_Y_word (t : Fin 12) : gap_twoNativeY.at t=GapTwoCore.Y.at t := by
  revert t
  decide +kernel

theorem gap_two_Z_word (t : Fin 12) : gap_twoNativeZ.at t=GapTwoCore.Z.at t := by
  revert t
  decide +kernel

theorem gap_two_core_nat_read :
    (∀ (t : Fin 12) (i : Fin 5), fx gap_twoNativeX (finSumFinEquiv (.inl t : Fin 12 ⊕ Fin 5)) i = fx GapTwoCore.X t i) ∧
    (∀ (t : Fin 12) (i : Fin 5), fx gap_twoNativeY (finSumFinEquiv (.inl t : Fin 12 ⊕ Fin 5)) (sumCoord 5 (.inl i)) = fx GapTwoCore.Y t i) ∧
    (∀ (t : Fin 12) (i : Fin 7), fx gap_twoNativeZ (finSumFinEquiv (.inl t : Fin 12 ⊕ Fin 5)) (sumCoord 7 (.inl i)) = fx GapTwoCore.Z t i) := by
  refine ⟨?_,?_,?_⟩
  · intro t i
    change fx gap_twoNativeX t i = fx GapTwoCore.X t i
    unfold fx entry
    rw [gap_two_X_word]
  · intro t i
    change fx gap_twoNativeY t i = fx GapTwoCore.Y t i
    unfold fx entry
    rw [gap_two_Y_word]
  · intro t i
    change fx gap_twoNativeZ t i = fx GapTwoCore.Z t i
    unfold fx entry
    rw [gap_two_Z_word]

#print axioms gap_two_core_nat_read

end
end RectangularH3.StarBlocks0338
