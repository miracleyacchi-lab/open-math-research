import CyclicReceiverData0134
import G29OneTargetLiteralFill20

namespace RectangularH3.G29OneTarget

theorem receiver_bound_20_0134 :
    ∀ v : Fin (ell 20), (((reserved 20).filter fun z => z.coordinate == v.val).map
      Reserved.cost).sum ≤ K 20 := by decide +kernel

theorem receiver_unique_20_0134 :
    ((reserved 20).map (fun z => (z.donor,z.coordinate))).Nodup := by decide +kernel

theorem receiver_codes_20_0134 :
    increasing (nativeCodes (excluded 20)) = true := by decide +kernel

def actualReceiverData200134 : ActualReceiverData0134 20 where
  fill := fillerLiteral20
  checked := filler_literal_ok_20
  bound := receiver_bound_20_0134
  unique := receiver_unique_20_0134
  codes := (increasing_pairwise _ receiver_codes_20_0134).imp Nat.ne_of_lt

#print axioms actualReceiverData200134
end RectangularH3.G29OneTarget
