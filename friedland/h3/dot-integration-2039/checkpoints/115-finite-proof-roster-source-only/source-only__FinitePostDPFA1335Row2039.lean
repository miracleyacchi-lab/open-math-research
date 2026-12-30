import FinitePostDPDirectGridShards2039
import FA1335ActualGrid2039

/-! SOURCE-ONLY actual row consumer. `FA1335ActualGrid2039` was not accepted
    at this source preparation time. Do not run before exact original
    `grid_actual_1335_2039` strict/type/K acceptance. No claim of true FA
    residual membership, merely a conditional exact row-grid consumer. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem FA1335_actualHigh2039 : smallRankHigh0225 13 13 101=35 := by
  rw [←rankHighNumeric_eq2039]
  decide

/-- Literal (13,13,cHigh=35,r=101), no strengthening or scope substitution. -/
theorem FA1335_exactGridRow2039 : ExactGridRowCover2039 PostDPFA2039 ⟨13,13,101⟩ := by
  intro _
  change GridSpan 13 13 (smallRankHigh0225 13 13 101) 101
  rw [FA1335_actualHigh2039]
  exact RectangularH3.FAActual13352039.grid_actual_1335_2039

#print axioms FA1335_actualHigh2039
#print axioms FA1335_exactGridRow2039
end RectangularH3.DotFiniteNarrow2039
