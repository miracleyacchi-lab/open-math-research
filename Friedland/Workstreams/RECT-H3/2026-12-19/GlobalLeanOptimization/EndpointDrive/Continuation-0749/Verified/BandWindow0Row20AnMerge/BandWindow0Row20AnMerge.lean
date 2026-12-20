import BandWindow0Row20AnLeft
import BandWindow0Row20AnRight
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.LowDeficit.BAND
open Matrix

theorem win0_An_row20_split (j : Fin 6) : (win0A * win0N) 20 j = 0 := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).surjective j
  cases i with
  | inl u => exact win0_row20AnLeft u
  | inr u => exact win0_row20AnRight u

#print axioms win0_An_row20_split
end RectangularH3.LowDeficit.BAND
