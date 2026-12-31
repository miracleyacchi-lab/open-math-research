import FASelected1322AllBut219RankBand2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem r219CoverFromGrid2039 (grid:GridSpan 13 22 107 219) : ExactGridRowCover2039 PostDPFA2039 ⟨13,22,219⟩ := by
  intro _
  change GridSpan 13 22 (smallRankHigh0225 13 22 219) 219
  rw [←rankHighNumeric_eq2039]
  have hh : rankHighNumeric2039 13 22 219=107 := by decide +kernel
  rw [hh]
  exact grid

theorem FA1322WidthFromGrid2039 (grid:GridSpan 13 22 107 219) : Box193 (AtWidth2039 PostDPFA2039 13 22) :=
  FA1322AllBut2192039.widthIff2192039.mpr (r219CoverFromGrid2039 grid)

#print axioms r219CoverFromGrid2039
#print axioms FA1322WidthFromGrid2039
end RectangularH3.DotFiniteNarrow2039
