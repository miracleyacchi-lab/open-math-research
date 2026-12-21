import GaleUniformPeriod2258

namespace RectangularH3.SmallDeficit
open Gale
open scoped BigOperators

def bandPeriodWidth2258 (i : Fin 8) : ℕ := if i.val < 7 then 17 else 16

/-- Coefficient-flexible M.2 aggregate: no fixed donor-pivot form needed.
The actual same-pair local Gale witness remains the substantive input. -/
theorem grid_13_13_95_of_gale17_2258
    (e : Fin 17 ↪ Fin 135) (x y : Fin 135 → Fin 13 → ℂ)
    (G : Matrix (Fin 5) (Fin 17) ℂ)
    (h : GaleDirect e G x y) : GridSpan 13 13 95 135 :=
  grid_of_gale_uniform_period2258 (q := 8) (by decide) bandPeriodWidth2258
    (by decide +kernel) (by decide +kernel) e x y G h

#print axioms grid_13_13_95_of_gale17_2258
end RectangularH3.SmallDeficit
