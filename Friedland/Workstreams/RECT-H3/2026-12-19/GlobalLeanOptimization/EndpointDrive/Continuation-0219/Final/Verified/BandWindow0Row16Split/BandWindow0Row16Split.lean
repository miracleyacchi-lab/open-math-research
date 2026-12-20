import BandWindow0Row16AnLeft
import BandWindow0Row16AnRight
import BandWindow0Row16LaLeft
import BandWindow0Row16LaRight
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.LowDeficit.BAND
open Matrix

theorem win0_An_row16_split (j : Fin 6) : (win0A * win0N) 16 j = 0 := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective j
  cases i with
  | inl u => exact win0_row16AnLeft u
  | inr u => exact win0_row16AnRight u

theorem win0_LA_corner1 (j : Fin 9) :
    (win0L * win0A) 16 (Fin.natAdd 15 j |> Fin.castLE (by decide)) =
      (1 : Matrix (Fin 9) (Fin 9) (ZMod 1009)) 1 j := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 4 ⊕ Fin 5 ≃ Fin 9).surjective j
  cases i with
  | inl u => exact win0_row16LaLeft u
  | inr u => exact win0_row16LaRight u
#print axioms win0_An_row16_split
#print axioms win0_LA_corner1
end RectangularH3.LowDeficit.BAND
