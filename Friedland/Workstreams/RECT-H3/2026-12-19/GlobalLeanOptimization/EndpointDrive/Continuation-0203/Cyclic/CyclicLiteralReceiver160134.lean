import CyclicReceiverData0134
import G29OneTargetLiteralFill16

namespace RectangularH3.G29OneTarget

theorem receiver_bound_16_0134 :
    ∀ v : Fin (ell 16), (((reserved 16).filter fun z => z.coordinate == v.val).map
      Reserved.cost).sum ≤ K 16 := by decide +kernel

theorem receiver_unique_16_0134 :
    ((reserved 16).map (fun z => (z.donor,z.coordinate))).Nodup := by decide +kernel

theorem receiver_codes_16_0134 :
    increasing (nativeCodes (excluded 16)) = true := by decide +kernel

def actualReceiverData160134 : ActualReceiverData0134 16 where
  fill := fillerLiteral16
  checked := filler_literal_ok_16
  bound := receiver_bound_16_0134
  unique := receiver_unique_16_0134
  codes := (increasing_pairwise _ receiver_codes_16_0134).imp Nat.ne_of_lt

#print axioms actualReceiverData160134
end RectangularH3.G29OneTarget
