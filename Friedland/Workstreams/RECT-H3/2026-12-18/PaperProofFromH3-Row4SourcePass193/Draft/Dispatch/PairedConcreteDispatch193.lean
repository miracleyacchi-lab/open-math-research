import PairedExactCatalog193
import PairedCatalogGridA17B71C128FromExceptional
import PairedCatalogGridA19B72C128FromExceptional
import PairedCatalogGridA19B75C136FromExceptional
import PairedCatalogGridA22B88C157FromExceptional
import PairedCatalogGridA22B91C163FromExceptional

namespace RectangularH3.SmallWide.Caps148

/-- Five disjoint lists of exact receiver obligations; twenty indices in total. -/
structure PairedExceptional193 : Prop where
  d17_71_128 : RectangularH3.SmallWide.Paired186.InputA17B71C128.ExceptionalReceivers
  d19_72_128 : RectangularH3.SmallWide.Paired186.InputA19B72C128.ExceptionalReceivers
  d19_75_136 : RectangularH3.SmallWide.Paired186.InputA19B75C136.ExceptionalReceivers
  d22_88_157 : RectangularH3.SmallWide.Paired186.InputA22B88C157.ExceptionalReceivers
  d22_91_163 : RectangularH3.SmallWide.Paired186.InputA22B91C163.ExceptionalReceivers

theorem PairedExceptional193.gridInputs (p : PairedExceptional193) : PairedDualInputs193 where
  d17_71_128 := RectangularH3.SmallWide.Paired186.InputA17B71C128.pilot1771128_grid_of_exceptional p.d17_71_128
  d19_72_128 := RectangularH3.SmallWide.Paired186.InputA19B72C128.pilot1972128_grid_of_exceptional p.d19_72_128
  d19_75_136 := RectangularH3.SmallWide.Paired186.InputA19B75C136.pilot1975136_grid_of_exceptional p.d19_75_136
  d22_88_157 := RectangularH3.SmallWide.Paired186.InputA22B88C157.pilot2288157_grid_of_exceptional p.d22_88_157
  d22_91_163 := RectangularH3.SmallWide.Paired186.InputA22B91C163.pilot2291163_grid_of_exceptional p.d22_91_163

theorem PairedExceptional193.catalog (p : PairedExceptional193) : PairedProofs192 :=
  pairedProofs193 p.gridInputs

#print axioms PairedExceptional193.catalog
end RectangularH3.SmallWide.Caps148
