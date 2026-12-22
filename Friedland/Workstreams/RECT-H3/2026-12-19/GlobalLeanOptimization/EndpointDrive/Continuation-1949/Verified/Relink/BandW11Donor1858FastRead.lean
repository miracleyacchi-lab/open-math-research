import Band91ArmFast1021858Physical
import BandW11Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW11Donor1858FastLabel : Fin 134 := 102

theorem bandW11Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW11Physical1858A i j : ZMod 1009) = armPhysical1818 bandW11Donor1858FastLabel i j :=
  (ArmFast1021858PhysicalExact i j).symm

#print axioms bandW11Donor1858FastRead
end RectangularH3.LowDeficit.BAND
