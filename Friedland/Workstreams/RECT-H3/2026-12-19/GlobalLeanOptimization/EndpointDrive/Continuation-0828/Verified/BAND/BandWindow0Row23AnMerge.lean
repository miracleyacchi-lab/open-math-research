import BandWindow0Row23AnLeft
import BandWindow0Row23AnRight
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.LowDeficit.BAND
open Matrix

theorem win0_An_row23_split (j : Fin 6) : (win0A * win0N) 23 j = 0 := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective j
  cases i with
  | inl u => exact win0_row23AnLeft u
  | inr u => exact win0_row23AnRight u

#print axioms win0_An_row23_split
end RectangularH3.LowDeficit.BAND
