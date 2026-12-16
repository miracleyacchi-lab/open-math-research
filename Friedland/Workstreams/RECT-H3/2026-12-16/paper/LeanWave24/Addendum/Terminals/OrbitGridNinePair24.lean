import CyclicMultiBlock24
import CyclicRootFacts24
import MultiBlockGrid24
import OrbitField9_63_65
import OrbitField9_85_88

namespace RectangularH3.CyclicMultiBlock24
open CyclicMultiRoots24

/-- Literal official grid from the modular prototype, through checked Fourier gluing. -/
theorem grid_9_63_65 : GridSpan 9 63 65 273 := by
  let := prime547
  exact MultiBlock23.existsGridMod_of_local _ _ _
    (local_of_pow_proto OrbitField9_63_65.A OrbitField9_63_65.B OrbitField9_63_65.C
      9 46 root547_7_ne root547_13_ne root547_7_pow root547_13_pow
      root547_7_inj root547_13_inj OrbitField9_63_65.U OrbitField9_63_65.V OrbitField9_63_65.Z OrbitField9_63_65.W OrbitField9_63_65.proto)

#print axioms grid_9_63_65

/-- Literal official grid from the modular prototype, through checked Fourier gluing. -/
theorem grid_9_85_88 : GridSpan 9 85 88 374 := by
  let := prime1123
  exact MultiBlock23.existsGridMod_of_local _ _ _
    (local_of_pow_proto OrbitField9_85_88.A OrbitField9_85_88.B OrbitField9_85_88.C
      6 7 root1123_17_ne root1123_11_ne root1123_17_pow root1123_11_pow
      root1123_17_inj root1123_11_inj OrbitField9_85_88.U OrbitField9_85_88.V OrbitField9_85_88.Z OrbitField9_85_88.W OrbitField9_85_88.proto)

#print axioms grid_9_85_88

end RectangularH3.CyclicMultiBlock24

