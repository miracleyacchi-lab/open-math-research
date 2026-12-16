import CyclicMultiBlock24
import CyclicRootFacts24
import MultiBlockGrid24
import OrbitField7_70_72

namespace RectangularH3.CyclicMultiBlock24
open CyclicMultiRoots24

/-- Literal official grid from the modular prototype, through checked Fourier gluing. -/
theorem grid_7_70_72 : GridSpan 7 70 72 240 := by
  let := prime241
  exact MultiBlock23.existsGridMod_of_local _ _ _
    (local_of_pow_proto OrbitField7_70_72.A OrbitField7_70_72.B OrbitField7_70_72.C
      36 2 root241_10_ne root241_24_ne root241_10_pow root241_24_pow
      root241_10_inj root241_24_inj OrbitField7_70_72.U OrbitField7_70_72.V OrbitField7_70_72.Z OrbitField7_70_72.W OrbitField7_70_72.proto)

#print axioms grid_7_70_72

end RectangularH3.CyclicMultiBlock24

