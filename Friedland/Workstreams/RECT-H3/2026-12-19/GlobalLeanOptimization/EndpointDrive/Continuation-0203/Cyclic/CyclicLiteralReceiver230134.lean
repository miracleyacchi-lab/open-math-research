import CyclicReceiverData0134
import G29OneTargetLiteralFill23

namespace RectangularH3.G29OneTarget

theorem receiver_bound_23_0134 :
    ∀ v : Fin (ell 23), (((reserved 23).filter fun z => z.coordinate == v.val).map
      Reserved.cost).sum ≤ K 23 := by decide +kernel

theorem receiver_unique_23_0134 :
    ((reserved 23).map (fun z => (z.donor,z.coordinate))).Nodup := by decide +kernel

theorem receiver_codes_23_0134 :
    increasing (nativeCodes (excluded 23)) = true := by decide +kernel

def actualReceiverData230134 : ActualReceiverData0134 23 where
  fill := fillerLiteral23
  checked := filler_literal_ok_23
  bound := receiver_bound_23_0134
  unique := receiver_unique_23_0134
  codes := (increasing_pairwise _ receiver_codes_23_0134).imp Nat.ne_of_lt

#print axioms actualReceiverData230134
end RectangularH3.G29OneTarget
