import Band91ArmFast981858Physical
import BandW7Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW7Donor1858FastLabel : Fin 134 := 98

theorem bandW7Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW7Physical1858A i j : ZMod 1009) = armPhysical1818 bandW7Donor1858FastLabel i j :=
  (ArmFast981858PhysicalExact i j).symm

#print axioms bandW7Donor1858FastRead
end RectangularH3.LowDeficit.BAND
