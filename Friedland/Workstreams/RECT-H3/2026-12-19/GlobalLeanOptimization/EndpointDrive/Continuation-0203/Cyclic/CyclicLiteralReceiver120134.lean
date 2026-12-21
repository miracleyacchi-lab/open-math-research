import CyclicReceiverData0134
import G29OneTargetLiteralFill12

namespace RectangularH3.G29OneTarget

theorem receiver_bound_12_0134 :
    ∀ v : Fin (ell 12), (((reserved 12).filter fun z => z.coordinate == v.val).map
      Reserved.cost).sum ≤ K 12 := by decide +kernel

theorem receiver_unique_12_0134 :
    ((reserved 12).map (fun z => (z.donor,z.coordinate))).Nodup := by decide +kernel

theorem receiver_codes_12_0134 :
    increasing (nativeCodes (excluded 12)) = true := by decide +kernel

def actualReceiverData120134 : ActualReceiverData0134 12 where
  fill := fillerLiteral12
  checked := filler_literal_ok_12
  bound := receiver_bound_12_0134
  unique := receiver_unique_12_0134
  codes := (increasing_pairwise _ receiver_codes_12_0134).imp Nat.ne_of_lt

#print axioms actualReceiverData120134
end RectangularH3.G29OneTarget
