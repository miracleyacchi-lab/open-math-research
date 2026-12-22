import Band91BlockSystemR41858
import Band91FirstBlockExit1858
import Band91SecondBlockExit2033
import Band91Block3Exit2159
import Band91Block4Exit2159
namespace RectangularH3.LowDeficit.BAND
theorem band91_grid2333 : GridSpan 13 13 91 134 := by
  apply band91_grid_of_four_coeff_blocks1858
  intro b z hz hout k hk
  fin_cases b
  · exact band91_first_block_zero1858 z hz k hk
  · exact band91_second_block_zero2033 z hz hout k hk
  · exact band91_block3_zero_2159 z hz hout k hk
  · exact band91_block4_zero_2159 z hz hout k hk
#print axioms band91_grid2333
end RectangularH3.LowDeficit.BAND
