import Band91ArmFast991858Physical
import BandW8Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW8Donor1858FastLabel : Fin 134 := 99

theorem bandW8Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW8Physical1858A i j : ZMod 1009) = armPhysical1818 bandW8Donor1858FastLabel i j :=
  (ArmFast991858PhysicalExact i j).symm

#print axioms bandW8Donor1858FastRead
end RectangularH3.LowDeficit.BAND
