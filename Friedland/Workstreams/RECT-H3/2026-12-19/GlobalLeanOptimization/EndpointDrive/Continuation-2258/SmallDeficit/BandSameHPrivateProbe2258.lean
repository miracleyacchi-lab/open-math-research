import BandMixedData1522

namespace RectangularH3.SmallDeficit
open RectangularH3.BandCoordinate.Mixed1522 Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def m2Private0Physical2258 (i : Fin 34) (j : Fin 30) : ZMod 1009 :=
  H (.inl ⟨j.val/10, by have := j.isLt; omega⟩) i ⟨j.val%10, Nat.mod_lt _ (by decide)⟩
def m2Private0Left29_2258 (i : Fin 34) : ZMod 1009 :=
  (readWord 0x58f5be71254d7ca8b3bb5ff8893b54a23705c5be48dbca13c1cda3efbbbb8eea0b20f7f3d1e 10 i.val : Nat)

theorem m2_private0_last_row2258 (j : Fin 30) :
    (∑ i : Fin 34, m2Private0Left29_2258 i * m2Private0Physical2258 i j)
    = if j=29 then 1 else 0 := by
  revert j
  decide +kernel

#print axioms m2_private0_last_row2258
end RectangularH3.SmallDeficit
