import FBConversionSinglePilot2039
open RectangularH3.DotFBWeighted
example : convertedHallRowsCheck 18 23 138 5 1=true := pilot_conversion_positive2039
example : autoHallRowsCheck 18 23 138 5=false := pilot_old_false_same_j2039
example : RectangularH3.expected 18 24 85=294 := pilot_actual_expected2039
example : RectangularH3.deficit 18 24 85=138 := pilot_actual_deficit2039
example : RectangularH3.Upper.Ridge.WideV24.scanV 40 138 85 294 5 3=true := pilot_actual_scanV2039
example : RectangularH3.Reduction980.done1161 18 24 85 := pilot_actual_conversion_done1161_2039
#check @pilot_conversion_positive2039
#check @pilot_old_false_same_j2039
#check @pilot_actual_expected2039
#check @pilot_actual_deficit2039
#check @pilot_actual_scanV2039
#check @pilot_actual_conversion_done1161_2039
#print axioms pilot_conversion_positive2039
#print axioms pilot_old_false_same_j2039
#print axioms pilot_actual_expected2039
#print axioms pilot_actual_deficit2039
#print axioms pilot_actual_scanV2039
#print axioms pilot_actual_conversion_done1161_2039
