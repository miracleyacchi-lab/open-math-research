import BandWindow0Row19AnLeft
import BandWindow0Row19AnRight
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.LowDeficit.BAND
open Matrix

theorem win0_An_row19_split (j : Fin 6) : (win0A * win0N) 19 j = 0 := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective j
  cases i with
  | inl u => exact win0_row19AnLeft u
  | inr u => exact win0_row19AnRight u

#print axioms win0_An_row19_split
end RectangularH3.LowDeficit.BAND
