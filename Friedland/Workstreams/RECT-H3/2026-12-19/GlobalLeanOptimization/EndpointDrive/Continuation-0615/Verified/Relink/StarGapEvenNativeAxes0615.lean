import StarLocalRead0411
import StarGapEvenCoreData0615
import StarGapEvenMarks0615

namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem gap_even_X_word (t : Fin 24) : gap_evenNativeX.at t=GapEvenCore.X.at t := by
  revert t
  decide +kernel

theorem gap_even_Y_word (t : Fin 24) : gap_evenNativeY.at t=GapEvenCore.Y.at t := by
  revert t
  decide +kernel

theorem gap_even_Z_word (t : Fin 24) : gap_evenNativeZ.at t=GapEvenCore.Z.at t := by
  revert t
  decide +kernel

theorem gap_even_core_nat_read :
    (∀ (t : Fin 24) (i : Fin 5), fx gap_evenNativeX (finSumFinEquiv (.inl t : Fin 24 ⊕ Fin 5)) i = fx GapEvenCore.X t i) ∧
    (∀ (t : Fin 24) (i : Fin 10), fx gap_evenNativeY (finSumFinEquiv (.inl t : Fin 24 ⊕ Fin 5)) (sumCoord 10 (.inl i)) = fx GapEvenCore.Y t i) ∧
    (∀ (t : Fin 24) (i : Fin 12), fx gap_evenNativeZ (finSumFinEquiv (.inl t : Fin 24 ⊕ Fin 5)) (sumCoord 12 (.inl i)) = fx GapEvenCore.Z t i) := by
  refine ⟨?_,?_,?_⟩
  · intro t i
    change fx gap_evenNativeX t i = fx GapEvenCore.X t i
    unfold fx entry
    rw [gap_even_X_word]
  · intro t i
    change fx gap_evenNativeY t i = fx GapEvenCore.Y t i
    unfold fx entry
    rw [gap_even_Y_word]
  · intro t i
    change fx gap_evenNativeZ t i = fx GapEvenCore.Z t i
    unfold fx entry
    rw [gap_even_Z_word]

#print axioms gap_even_core_nat_read

end
end RectangularH3.StarBlocks0338
