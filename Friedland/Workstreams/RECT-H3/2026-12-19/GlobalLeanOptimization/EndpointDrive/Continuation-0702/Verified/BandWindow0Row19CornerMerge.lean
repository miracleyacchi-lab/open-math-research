import BandWindow0Row19LaLeft
import BandWindow0Row19LaRightMerge
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.LowDeficit.BAND
open Matrix

theorem win0_LA_corner4 (j : Fin 9) :
    (win0L * win0A) 19 (Fin.natAdd 15 j |> Fin.castLE (by decide)) =
      (1 : Matrix (Fin 9) (Fin 9) (ZMod 1009)) 4 j := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 4 ⊕ Fin 5 ≃ Fin 9).surjective j
  cases i with
  | inl u => exact win0_row19LaLeft u
  | inr u => exact win0_row19LaRight_split u
#print axioms win0_LA_corner4
end RectangularH3.LowDeficit.BAND
