import Band91ArmFast1311858Physical
import BandW40Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW40Donor1858FastLabel : Fin 134 := 131

theorem bandW40Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW40Physical1858A i j : ZMod 1009) = armPhysical1818 bandW40Donor1858FastLabel i j :=
  (ArmFast1311858PhysicalExact i j).symm

#print axioms bandW40Donor1858FastRead
end RectangularH3.LowDeficit.BAND
