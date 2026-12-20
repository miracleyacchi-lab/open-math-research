import BandWindow0Row21AnLeft
import BandWindow0Row21AnRight
import BandWindow0Row21LaLeft
import BandWindow0Row21LaRightMerge
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.LowDeficit.BAND
open Matrix

theorem win0_An_row21_split (j : Fin 6) : (win0A * win0N) 21 j = 0 := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective j
  cases i with
  | inl u => exact win0_row21AnLeft u
  | inr u => exact win0_row21AnRight u

theorem win0_LA_corner6 (j : Fin 9) :
    (win0L * win0A) 21 (Fin.natAdd 15 j |> Fin.castLE (by decide)) =
      (1 : Matrix (Fin 9) (Fin 9) (ZMod 1009)) 6 j := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 4 ⊕ Fin 5 ≃ Fin 9).surjective j
  cases i with
  | inl u => exact win0_row21LaLeft u
  | inr u => exact win0_row21LaRight_split u
#print axioms win0_An_row21_split
#print axioms win0_LA_corner6
end RectangularH3.LowDeficit.BAND
