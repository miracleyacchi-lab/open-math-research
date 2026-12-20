import BandWindow0Row18AnLeft
import BandWindow0Row18AnRight
import BandWindow0Row18LaLeft
import BandWindow0Row18LaRightMerge
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.LowDeficit.BAND
open Matrix

theorem win0_An_row18_split (j : Fin 6) : (win0A * win0N) 18 j = 0 := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective j
  cases i with
  | inl u => exact win0_row18AnLeft u
  | inr u => exact win0_row18AnRight u

theorem win0_LA_corner3 (j : Fin 9) :
    (win0L * win0A) 18 (Fin.natAdd 15 j |> Fin.castLE (by decide)) =
      (1 : Matrix (Fin 9) (Fin 9) (ZMod 1009)) 3 j := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 4 ⊕ Fin 5 ≃ Fin 9).surjective j
  cases i with
  | inl u => exact win0_row18LaLeft u
  | inr u => exact win0_row18LaRight_split u
#print axioms win0_An_row18_split
#print axioms win0_LA_corner3
end RectangularH3.LowDeficit.BAND
