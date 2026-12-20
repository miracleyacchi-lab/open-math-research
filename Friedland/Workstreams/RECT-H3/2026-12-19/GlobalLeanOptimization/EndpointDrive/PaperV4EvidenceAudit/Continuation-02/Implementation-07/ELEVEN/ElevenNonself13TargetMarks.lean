import ElevenNonself13Cert

namespace RectangularH3.ElevenCore
open Matrix
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

/-- The seed-2001 target has the original five independent products and
its three-dimensional quotient does not kill any marked row. -/
theorem e13_target_products_right : e13D * e13FD = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem e13_target_quotient : e13D * e13F = 0 ∧ e13FS * e13F = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

theorem e13_target_selected_row (i : Fin 6) :
    e13F (Fin.castLE (by decide) i) 0≠0 := by
  fin_cases i <;> decide

#print axioms e13_target_products_right
#print axioms e13_target_quotient
#print axioms e13_target_selected_row
end RectangularH3.ElevenCore
