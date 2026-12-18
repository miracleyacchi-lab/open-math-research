import PairedExactCatalog193
import PairedExactOverlapGridA17B71C128195
import PairedExactOverlapGridA19B72C128195
import PairedExactOverlapGridA19B75C136195
import PairedExactOverlapGridA22B88C157195
import PairedExactOverlapGridA22B91C163195

/-! Integrate all exact mixed formats with the existing single-ticket
catalog. The surrounding finiteNear classifier and the other five
smallWide dispatch branches are separate. -/
namespace RectangularH3.SmallWide.Caps148

theorem pairedDualInputs195 : PairedDualInputs193 where
  d17_71_128 := Paired186.InputA17B71C128.exact_overlap_grid195
  d19_72_128 := Paired186.InputA19B72C128.exact_overlap_grid195
  d19_75_136 := Paired186.InputA19B75C136.exact_overlap_grid195
  d22_88_157 := Paired186.InputA22B88C157.exact_overlap_grid195
  d22_91_163 := Paired186.InputA22B91C163.exact_overlap_grid195

theorem complete_paired_catalog_candidate195 : PairedProofs192 :=
  pairedProofs193 pairedDualInputs195

#print axioms complete_paired_catalog_candidate195
end RectangularH3.SmallWide.Caps148
