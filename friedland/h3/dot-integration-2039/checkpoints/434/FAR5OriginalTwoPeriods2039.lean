import FAR5PeriodAssembly2039

open RectangularH3
namespace FACombo.R5
/-- Exact original R.5 literal period decomposition, conditioned only
on the two actual modular-derived Part proofs. -/
theorem grid_r192_2039 (main:Part 13 21 192 81 49) (last:Part 13 21 192 30 19) : GridSpan 13 21 75 192 :=
  periodPlusRemainder2039 (t:=2) (by decide) (by decide) main last

/-- Exact original P.4 literal period decomposition. -/
theorem grid_r207_2039 (main:Part 13 21 207 33 17) (last:Part 13 21 207 9 5) : GridSpan 13 21 100 207 :=
  periodPlusRemainder2039 (t:=6) (by decide) (by decide) main last

#print axioms grid_r192_2039
#print axioms grid_r207_2039
end FACombo.R5
