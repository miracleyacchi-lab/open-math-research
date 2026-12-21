import D8LinkedAlt02123
import D8LinkedAlt12123
import D8LinkedAlt22123
import D8LinkedAlt32123
import D8LinkedAlt42123
import D8LinkedAlt52123
import D8LinkedAlt62123
import D8LinkedAlt72123
namespace RectangularH3.D8Arm1552
open Gale D8Coordinate1522 Matrix
open scoped BigOperators

theorem linked_alt_injective_all2123 (i : Fin 8) :
    Function.Injective (linkedQ2018 * linkedAlt1920 i).mulVec := by
  fin_cases i
  · exact linked_alt0_injective2123
  · exact linked_alt1_injective2123
  · exact linked_alt2_injective2123
  · exact linked_alt3_injective2123
  · exact linked_alt4_injective2123
  · exact linked_alt5_injective2123
  · exact linked_alt6_injective2123
  · exact linked_alt7_injective2123
theorem linked_alt_annihilation_all2123 (i k : Fin 8) :
    (linkedL2123 * (linkedQ2018 * linkedAlt1920 i)) i k = 0 := by
  fin_cases i
  · exact linked_alt0_annihilate2123 k
  · exact linked_alt1_annihilate2123 k
  · exact linked_alt2_annihilate2123 k
  · exact linked_alt3_annihilate2123 k
  · exact linked_alt4_annihilate2123 k
  · exact linked_alt5_annihilate2123 k
  · exact linked_alt6_annihilate2123 k
  · exact linked_alt7_annihilate2123 k

#print axioms linked_alt_injective_all2123
#print axioms linked_alt_annihilation_all2123
end RectangularH3.D8Arm1552
