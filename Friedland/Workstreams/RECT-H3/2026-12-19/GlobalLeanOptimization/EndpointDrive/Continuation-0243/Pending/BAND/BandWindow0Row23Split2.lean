import BandWindow0Row23AnLeft
import BandWindow0Row23AnRight
import BandWindow0Row23LaLeft
import BandWindow0Row23LaRightMerge
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.LowDeficit.BAND
open Matrix

theorem win0_An_row23_split (j : Fin 6) : (win0A * win0N) 23 j = 0 := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective j
  cases i with
  | inl u => exact win0_row23AnLeft u
  | inr u => exact win0_row23AnRight u

theorem win0_LA_corner8 (j : Fin 9) :
    (win0L * win0A) 23 (Fin.natAdd 15 j |> Fin.castLE (by decide)) =
      (1 : Matrix (Fin 9) (Fin 9) (ZMod 1009)) 8 j := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 4 ⊕ Fin 5 ≃ Fin 9).surjective j
  cases i with
  | inl u => exact win0_row23LaLeft u
  | inr u => exact win0_row23LaRight_split u
#print axioms win0_An_row23_split
#print axioms win0_LA_corner8
end RectangularH3.LowDeficit.BAND
