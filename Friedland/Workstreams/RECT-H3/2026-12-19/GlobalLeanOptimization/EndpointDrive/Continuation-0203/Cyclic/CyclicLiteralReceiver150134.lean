import CyclicReceiverData0134
import G29OneTargetLiteralFill15

namespace RectangularH3.G29OneTarget

theorem receiver_bound_15_0134 :
    ∀ v : Fin (ell 15), (((reserved 15).filter fun z => z.coordinate == v.val).map
      Reserved.cost).sum ≤ K 15 := by decide +kernel

theorem receiver_unique_15_0134 :
    ((reserved 15).map (fun z => (z.donor,z.coordinate))).Nodup := by decide +kernel

theorem receiver_codes_15_0134 :
    increasing (nativeCodes (excluded 15)) = true := by decide +kernel

def actualReceiverData150134 : ActualReceiverData0134 15 where
  fill := fillerLiteral15
  checked := filler_literal_ok_15
  bound := receiver_bound_15_0134
  unique := receiver_unique_15_0134
  codes := (increasing_pairwise _ receiver_codes_15_0134).imp Nat.ne_of_lt

#print axioms actualReceiverData150134
end RectangularH3.G29OneTarget
