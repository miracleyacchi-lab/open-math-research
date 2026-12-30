import FA1313JDirect93ActualPaid2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
open RectangularH3.DotFiniteCoverage2039 RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteNarrow2039.FA1313JDirect93ActualPaid2039
#check (FACombo.j13 : GridSpan 13 13 29 93)
#check (rowCover932039 : ExactGridRowCover2039 PostDPFA2039 ⟨13,13,93⟩)
#check (paid932039 : GridPaidSoundChecker2039 PostDPFA2039)
#print axioms FACombo.j13
#print axioms rowCover932039
#print axioms paid932039
