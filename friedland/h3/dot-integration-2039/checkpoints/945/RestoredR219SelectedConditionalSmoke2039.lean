import SelectedActualFAR219Stage0042039
import FA1322WidthTrimFromGridV2_2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980 RectangularH3.DotFiniteNarrow2039 RectangularH3.DotFiniteCoverage2039
example : GridSpan 13 22 107 219 :=
  RectangularH3.FA2039S.R219Incidence2039.grid_r219
example : GridSpan 13 22 107 219 → Box193 (AtWidth2039 PostDPFA2039 13 22) :=
  FA1322WidthFromGrid2039
example : GridSpan 13 22 107 219 →
    (finite1275 ↔ Box193 PostDPFAMinus13222039 ∧ Box193 PostDPFBMinusRow1252039) :=
  finite1275_postDP_row125_width1322_trimFromGrid2039
#check @RectangularH3.FA2039S.R219Incidence2039.grid_r219
#print axioms RectangularH3.FA2039S.R219Incidence2039.grid_r219
#check @FA1322WidthFromGrid2039
#print axioms FA1322WidthFromGrid2039
#check @finite1275_postDP_row125_width1322_trimFromGrid2039
#print axioms finite1275_postDP_row125_width1322_trimFromGrid2039
