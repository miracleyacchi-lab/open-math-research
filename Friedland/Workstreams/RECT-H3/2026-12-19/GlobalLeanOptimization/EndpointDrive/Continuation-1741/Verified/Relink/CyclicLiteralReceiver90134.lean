import CyclicReceiverData0134
import G29OneTargetLiteralFill9

namespace RectangularH3.G29OneTarget

theorem receiver_bound_9_0134 :
    ∀ v : Fin (ell 9), (((reserved 9).filter fun z => z.coordinate == v.val).map
      Reserved.cost).sum ≤ K 9 := by decide +kernel

theorem receiver_unique_9_0134 :
    ((reserved 9).map (fun z => (z.donor,z.coordinate))).Nodup := by decide +kernel

theorem receiver_codes_9_0134 :
    increasing (nativeCodes (excluded 9)) = true := by decide +kernel

def actualReceiverData90134 : ActualReceiverData0134 9 where
  fill := fillerLiteral9
  checked := filler_literal_ok_9
  bound := receiver_bound_9_0134
  unique := receiver_unique_9_0134
  codes := (increasing_pairwise _ receiver_codes_9_0134).imp Nat.ne_of_lt

#print axioms actualReceiverData90134
end RectangularH3.G29OneTarget
