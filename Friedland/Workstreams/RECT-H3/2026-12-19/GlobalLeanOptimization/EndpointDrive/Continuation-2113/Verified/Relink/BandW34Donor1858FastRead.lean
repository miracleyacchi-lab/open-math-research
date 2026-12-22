import Band91ArmFast1251858Physical
import BandW34Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW34Donor1858FastLabel : Fin 134 := 125

theorem bandW34Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW34Physical1858A i j : ZMod 1009) = armPhysical1818 bandW34Donor1858FastLabel i j :=
  (ArmFast1251858PhysicalExact i j).symm

#print axioms bandW34Donor1858FastRead
end RectangularH3.LowDeficit.BAND
