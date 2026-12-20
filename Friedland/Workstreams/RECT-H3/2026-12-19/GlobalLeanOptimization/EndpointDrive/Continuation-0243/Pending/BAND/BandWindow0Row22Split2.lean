import BandWindow0Row22AnLeft
import BandWindow0Row22AnRight
import BandWindow0Row22LaLeft
import BandWindow0Row22LaRightMerge
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.LowDeficit.BAND
open Matrix

theorem win0_An_row22_split (j : Fin 6) : (win0A * win0N) 22 j = 0 := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective j
  cases i with
  | inl u => exact win0_row22AnLeft u
  | inr u => exact win0_row22AnRight u

theorem win0_LA_corner7 (j : Fin 9) :
    (win0L * win0A) 22 (Fin.natAdd 15 j |> Fin.castLE (by decide)) =
      (1 : Matrix (Fin 9) (Fin 9) (ZMod 1009)) 7 j := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 4 ⊕ Fin 5 ≃ Fin 9).surjective j
  cases i with
  | inl u => exact win0_row22LaLeft u
  | inr u => exact win0_row22LaRight_split u
#print axioms win0_An_row22_split
#print axioms win0_LA_corner7
end RectangularH3.LowDeficit.BAND
