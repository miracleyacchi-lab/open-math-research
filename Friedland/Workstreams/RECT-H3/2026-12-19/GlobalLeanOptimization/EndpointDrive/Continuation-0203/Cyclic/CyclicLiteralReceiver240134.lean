import CyclicReceiverData0134
import G29OneTargetLiteralFill24

namespace RectangularH3.G29OneTarget

theorem receiver_bound_24_0134 :
    ∀ v : Fin (ell 24), (((reserved 24).filter fun z => z.coordinate == v.val).map
      Reserved.cost).sum ≤ K 24 := by decide +kernel

theorem receiver_unique_24_0134 :
    ((reserved 24).map (fun z => (z.donor,z.coordinate))).Nodup := by decide +kernel

theorem receiver_codes_24_0134 :
    increasing (nativeCodes (excluded 24)) = true := by decide +kernel

def actualReceiverData240134 : ActualReceiverData0134 24 where
  fill := fillerLiteral24
  checked := filler_literal_ok_24
  bound := receiver_bound_24_0134
  unique := receiver_unique_24_0134
  codes := (increasing_pairwise _ receiver_codes_24_0134).imp Nat.ne_of_lt

#print axioms actualReceiverData240134
end RectangularH3.G29OneTarget
