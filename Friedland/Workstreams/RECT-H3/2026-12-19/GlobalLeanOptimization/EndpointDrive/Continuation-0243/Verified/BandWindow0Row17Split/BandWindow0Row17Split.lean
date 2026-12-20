import BandWindow0Row17AnLeft
import BandWindow0Row17AnRight
import BandWindow0Row17LaLeft
import BandWindow0Row17LaRight
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.LowDeficit.BAND
open Matrix

theorem win0_An_row17_split (j : Fin 6) : (win0A * win0N) 17 j = 0 := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective j
  cases i with
  | inl u => exact win0_row17AnLeft u
  | inr u => exact win0_row17AnRight u

theorem win0_LA_corner2 (j : Fin 9) :
    (win0L * win0A) 17 (Fin.natAdd 15 j |> Fin.castLE (by decide)) =
      (1 : Matrix (Fin 9) (Fin 9) (ZMod 1009)) 2 j := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 4 ⊕ Fin 5 ≃ Fin 9).surjective j
  cases i with
  | inl u => exact win0_row17LaLeft u
  | inr u => exact win0_row17LaRight u
#print axioms win0_An_row17_split
#print axioms win0_LA_corner2
end RectangularH3.LowDeficit.BAND
