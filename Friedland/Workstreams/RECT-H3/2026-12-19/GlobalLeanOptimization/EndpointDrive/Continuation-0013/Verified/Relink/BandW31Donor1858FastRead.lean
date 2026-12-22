import Band91ArmFast1221858Physical
import BandW31Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW31Donor1858FastLabel : Fin 134 := 122

theorem bandW31Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW31Physical1858A i j : ZMod 1009) = armPhysical1818 bandW31Donor1858FastLabel i j :=
  (ArmFast1221858PhysicalExact i j).symm

#print axioms bandW31Donor1858FastRead
end RectangularH3.LowDeficit.BAND
