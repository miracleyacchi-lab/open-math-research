import Band91ArmFast1171858Physical
import BandW26Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW26Donor1858FastLabel : Fin 134 := 117

theorem bandW26Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW26Physical1858A i j : ZMod 1009) = armPhysical1818 bandW26Donor1858FastLabel i j :=
  (ArmFast1171858PhysicalExact i j).symm

#print axioms bandW26Donor1858FastRead
end RectangularH3.LowDeficit.BAND
