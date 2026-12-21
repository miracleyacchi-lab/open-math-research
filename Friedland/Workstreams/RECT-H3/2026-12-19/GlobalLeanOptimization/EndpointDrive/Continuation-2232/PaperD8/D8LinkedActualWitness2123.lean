import D8LinkedCoreRest2018
import D8LinkedShared2123
import D8LinkedCoreDone2123
import D8LinkedAltDone2123
namespace RectangularH3.D8Arm1552
open Gale D8Coordinate1522 Matrix
open scoped BigOperators

theorem linked_actual_15_2123 :
    GaleDirect (rawMark ∘ linkedPos1920) (fun t j => (linkedL1920 t j : ℂ))
      (fun p i => (actualX p i : ℂ)) (fun p j => (actualY p j : ℂ)) :=
  linked_actual_gale_of_quotient1920 linkedQ2018 linkedL2123
    linked_core_injective2123 linked_Q_core_zero2018 linked_alt_injective_all2123
    linked_alt_annihilation_all2123 linked_shared_injective2123

#print axioms linked_actual_15_2123
end RectangularH3.D8Arm1552
