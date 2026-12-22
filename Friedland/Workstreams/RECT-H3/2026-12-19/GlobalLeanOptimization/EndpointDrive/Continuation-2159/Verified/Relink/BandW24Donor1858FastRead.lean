import Band91ArmFast1151858Physical
import BandW24Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW24Donor1858FastLabel : Fin 134 := 115

theorem bandW24Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW24Physical1858A i j : ZMod 1009) = armPhysical1818 bandW24Donor1858FastLabel i j :=
  (ArmFast1151858PhysicalExact i j).symm

#print axioms bandW24Donor1858FastRead
end RectangularH3.LowDeficit.BAND
