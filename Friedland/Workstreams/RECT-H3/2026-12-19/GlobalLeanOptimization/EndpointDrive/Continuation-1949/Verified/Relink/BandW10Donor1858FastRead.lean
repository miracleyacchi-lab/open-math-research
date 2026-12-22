import Band91ArmFast1011858Physical
import BandW10Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW10Donor1858FastLabel : Fin 134 := 101

theorem bandW10Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW10Physical1858A i j : ZMod 1009) = armPhysical1818 bandW10Donor1858FastLabel i j :=
  (ArmFast1011858PhysicalExact i j).symm

#print axioms bandW10Donor1858FastRead
end RectangularH3.LowDeficit.BAND
