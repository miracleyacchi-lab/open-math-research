import BandWindow0Row22AnLeft
import BandWindow0Row22AnRight
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.LowDeficit.BAND
open Matrix

theorem win0_An_row22_split (j : Fin 6) : (win0A * win0N) 22 j = 0 := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective j
  cases i with
  | inl u => exact win0_row22AnLeft u
  | inr u => exact win0_row22AnRight u

#print axioms win0_An_row22_split
end RectangularH3.LowDeficit.BAND
