import CyclicReceiverData0134
import G29OneTargetLiteralFill17

namespace RectangularH3.G29OneTarget

theorem receiver_bound_17_0134 :
    ∀ v : Fin (ell 17), (((reserved 17).filter fun z => z.coordinate == v.val).map
      Reserved.cost).sum ≤ K 17 := by decide +kernel

theorem receiver_unique_17_0134 :
    ((reserved 17).map (fun z => (z.donor,z.coordinate))).Nodup := by decide +kernel

theorem receiver_codes_17_0134 :
    increasing (nativeCodes (excluded 17)) = true := by decide +kernel

def actualReceiverData170134 : ActualReceiverData0134 17 where
  fill := fillerLiteral17
  checked := filler_literal_ok_17
  bound := receiver_bound_17_0134
  unique := receiver_unique_17_0134
  codes := (increasing_pairwise _ receiver_codes_17_0134).imp Nat.ne_of_lt

#print axioms actualReceiverData170134
end RectangularH3.G29OneTarget
