import BandWindow0Row20AnLeft
import BandWindow0Row20AnRight
import BandWindow0Row20LaLeft
import BandWindow0Row20LaRightMerge
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.LowDeficit.BAND
open Matrix

theorem win0_An_row20_split (j : Fin 6) : (win0A * win0N) 20 j = 0 := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective j
  cases i with
  | inl u => exact win0_row20AnLeft u
  | inr u => exact win0_row20AnRight u

theorem win0_LA_corner5 (j : Fin 9) :
    (win0L * win0A) 20 (Fin.natAdd 15 j |> Fin.castLE (by decide)) =
      (1 : Matrix (Fin 9) (Fin 9) (ZMod 1009)) 5 j := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 4 ⊕ Fin 5 ≃ Fin 9).surjective j
  cases i with
  | inl u => exact win0_row20LaLeft u
  | inr u => exact win0_row20LaRight_split u
#print axioms win0_An_row20_split
#print axioms win0_LA_corner5
end RectangularH3.LowDeficit.BAND
