import FBConversionDone1161

/- SOURCE ONLY UNTESTED. Single parent-approved analytically chosen tuple.
No new rank claim: only exact positive original done1161 membership AND old
deterministic checker false at the same j. No broad finite table. -/
namespace RectangularH3.DotFBWeighted
set_option maxRecDepth 120000 in
theorem pilot_conversion_positive2039 : convertedHallRowsCheck 18 23 138 5 1=true := by decide
set_option maxRecDepth 120000 in
theorem pilot_old_false_same_j2039 : autoHallRowsCheck 18 23 138 5=false := by decide

theorem pilot_actual_expected2039 : RectangularH3.expected 18 24 85=294 := by decide
theorem pilot_actual_deficit2039 : RectangularH3.deficit 18 24 85=138 := by decide
set_option maxRecDepth 120000 in
theorem pilot_actual_scanV2039 : RectangularH3.Upper.Ridge.WideV24.scanV 40 138 85 294 5 3=true := by decide

/-- Exact old guard positive witness, no proof of true old Box membership,
and no claim that other existing branches previously failed. -/
theorem pilot_actual_conversion_done1161_2039 : RectangularH3.Reduction980.done1161 18 24 85 := by
  apply convertedHallRowsCheck_done1161_b (j:=5) (t:=3) (level:=1)
  · rw [pilot_actual_deficit2039]
    exact pilot_conversion_positive2039
  all_goals first
    | exact pilot_actual_scanV2039
    | decide

end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.pilot_conversion_positive2039
#print axioms RectangularH3.DotFBWeighted.pilot_old_false_same_j2039
#print axioms RectangularH3.DotFBWeighted.pilot_actual_expected2039
#print axioms RectangularH3.DotFBWeighted.pilot_actual_deficit2039
#print axioms RectangularH3.DotFBWeighted.pilot_actual_scanV2039
#print axioms RectangularH3.DotFBWeighted.pilot_actual_conversion_done1161_2039
