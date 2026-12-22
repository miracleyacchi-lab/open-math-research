import Band91ArmFast1131858Physical
import BandW22Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW22Donor1858FastLabel : Fin 134 := 113

theorem bandW22Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW22Physical1858A i j : ZMod 1009) = armPhysical1818 bandW22Donor1858FastLabel i j :=
  (ArmFast1131858PhysicalExact i j).symm

#print axioms bandW22Donor1858FastRead
end RectangularH3.LowDeficit.BAND
