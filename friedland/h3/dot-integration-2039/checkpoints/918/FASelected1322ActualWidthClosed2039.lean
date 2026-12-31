import FASelected1322AllBut219RankBand2039
import FAV24R219IncidenceFinalLocalFillV4_2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem r219CoverActual2039 : ExactGridRowCover2039 PostDPFA2039 ⟨13,22,219⟩ := by
  intro _
  change GridSpan 13 22 (smallRankHigh0225 13 22 219) 219
  rw [←rankHighNumeric_eq2039]
  have hh : rankHighNumeric2039 13 22 219=107 := by decide +kernel
  rw [hh]
  exact RectangularH3.FA2039S.R219Incidence2039.grid_r219

theorem FA1322WidthClosed2039 : Box193 (AtWidth2039 PostDPFA2039 13 22) :=
  FA1322AllBut2192039.widthIff2192039.mpr r219CoverActual2039

#print axioms r219CoverActual2039
#print axioms FA1322WidthClosed2039
end RectangularH3.DotFiniteNarrow2039
