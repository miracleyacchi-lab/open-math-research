import StarLocalRead0411
import StarEvenCoreData0411
import StarEvenMarks0450

namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem even_X_word (t : Fin 18) : evenNativeX.at t=EvenCore.X.at t := by
  revert t
  decide +kernel

theorem even_Y_word (t : Fin 18) : evenNativeY.at t=EvenCore.Y.at t := by
  revert t
  decide +kernel

theorem even_Z_word (t : Fin 18) : evenNativeZ.at t=EvenCore.Z.at t := by
  revert t
  decide +kernel

theorem even_core_nat_read :
    (∀ (t : Fin 18) (i : Fin 5), fx evenNativeX (finSumFinEquiv (.inl t : Fin 18 ⊕ Fin 5)) i = fx EvenCore.X t i) ∧
    (∀ (t : Fin 18) (i : Fin 8), fx evenNativeY (finSumFinEquiv (.inl t : Fin 18 ⊕ Fin 5)) (sumCoord 8 (.inl i)) = fx EvenCore.Y t i) ∧
    (∀ (t : Fin 18) (i : Fin 9), fx evenNativeZ (finSumFinEquiv (.inl t : Fin 18 ⊕ Fin 5)) (sumCoord 9 (.inl i)) = fx EvenCore.Z t i) := by
  refine ⟨?_,?_,?_⟩
  · intro t i
    change fx evenNativeX t i = fx EvenCore.X t i
    unfold fx entry
    rw [even_X_word]
  · intro t i
    change fx evenNativeY t i = fx EvenCore.Y t i
    unfold fx entry
    rw [even_Y_word]
  · intro t i
    change fx evenNativeZ t i = fx EvenCore.Z t i
    unfold fx entry
    rw [even_Z_word]

#print axioms even_core_nat_read

end
end RectangularH3.StarBlocks0338
