import CyclicMultiBlock24
import CyclicRootFacts25
import MultiBlockGrid24
import OrbitField9_104_105
import OrbitField9_143_147
import OrbitField9_198_200

namespace RectangularH3.CyclicMultiBlock24
open CyclicMultiRoots25

/-- Literal official grid from the modular prototype, through checked Fourier gluing. -/
theorem grid_9_104_105 : GridSpan 9 104 105 455 := by
  let := prime911
  exact MultiBlock23.existsGridMod_of_local _ _ _
    (local_of_pow_proto OrbitField9_104_105.A OrbitField9_104_105.B OrbitField9_104_105.C
      30 20 root911_13_ne root911_35_ne root911_13_pow root911_35_pow
      root911_13_inj root911_35_inj OrbitField9_104_105.U OrbitField9_104_105.V OrbitField9_104_105.Z OrbitField9_104_105.W OrbitField9_104_105.proto)

#print axioms grid_9_104_105

/-- Literal official grid from the modular prototype, through checked Fourier gluing. -/
theorem grid_9_143_147 : GridSpan 9 143 147 637 := by
  let := prime2549
  exact MultiBlock23.existsGridMod_of_local _ _ _
    (local_of_pow_proto OrbitField9_143_147.A OrbitField9_143_147.B OrbitField9_143_147.C
      325 63 root2549_13_ne root2549_49_ne root2549_13_pow root2549_49_pow
      root2549_13_inj root2549_49_inj OrbitField9_143_147.U OrbitField9_143_147.V OrbitField9_143_147.Z OrbitField9_143_147.W OrbitField9_143_147.proto)

#print axioms grid_9_143_147

/-- Literal official grid from the modular prototype, through checked Fourier gluing. -/
theorem grid_9_198_200 : GridSpan 9 198 200 880 := by
  let := prime881
  exact MultiBlock23.existsGridMod_of_local _ _ _
    (local_of_pow_proto OrbitField9_198_200.A OrbitField9_198_200.B OrbitField9_198_200.C
      215 18 root881_22_ne root881_40_ne root881_22_pow root881_40_pow
      root881_22_inj root881_40_inj OrbitField9_198_200.U OrbitField9_198_200.V OrbitField9_198_200.Z OrbitField9_198_200.W OrbitField9_198_200.proto)

#print axioms grid_9_198_200

end RectangularH3.CyclicMultiBlock24
